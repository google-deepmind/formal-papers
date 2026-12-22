module

public import PaperLib.Geometry.Finsler.Cartan
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Trace

/-!
# Finsler Spray Riemann Curvature, Flag and Ricci Curvatures, and Weighted Ricci Tensor

Coordinate-free and Euclidean-coordinate theory of the spray Riemann curvature operator, flag
curvature, Finsler Ricci scalar, arbitrary-density Shen distortion, $S$-curvature, geodesic
derivative $\dot{S}$, Ohta's weighted Finsler Ricci curvatures $\mathrm{Ric}_N$ and
$\mathrm{Ric}_\infty$, reverse-metric curvature transformation laws, Minkowski flatness, and
specialization to quadratic Riemannian metrics via Levi-Civita Christoffel symbols, proved under
standard Lean axioms.

## Main declarations

- **Spray Riemann, flag & Ricci curvatures**: `FinslerGeometry.sprayRiemann`,
  `FinslerGeometry.finslerFlagCurvature`, `FinslerGeometry.finslerRicci`,
  `FinslerGeometry.IsSmoothFinslerMetricOn.sprayRiemann_apply_self`,
  `FinslerGeometry.IsSmoothFinslerMetricOn.finslerRicci_eq_sq_mul_sum_finslerFlagCurvature`,
  `FinslerGeometry.IsSmoothFinslerMetricOn.sprayRiemann_smul_pos`,
  `FinslerGeometry.IsSmoothFinslerMetricOn.finslerRicci_smul_pos`.
- **General distortion, $S$-curvature, $\dot{S}$ & weighted Ricci**:
  `FinslerGeometry.generalDistortion`,
  `FinslerGeometry.generalDistortion_busemannHausdorffSigma_eq_distortion`,
  `FinslerGeometry.generalSCurvature`, `FinslerGeometry.generalDotSCurvature`,
  `FinslerGeometry.euclideanWeightedRicciN`, `FinslerGeometry.euclideanWeightedRicciInfty`,
  velocity homogeneity and constant-density scaling invariance.
- **Reverse Finsler metric invariance**: `FinslerGeometry.reverseEuclideanFinsler`, transformation
  of `sprayCoeff`, `nonlinearConn`, `berwaldConn`, `sprayRiemann`, `finslerRicci`,
  `generalDistortion`, `generalSCurvature`, `generalDotSCurvature`, `euclideanWeightedRicciInfty`,
  and `euclideanWeightedRicciN`.
- **Minkowski vanishing & Riemannian specialization**: vanishing on constant Minkowski metrics,
  `FinslerGeometry.quadFinsler`, `FinslerGeometry.isSmoothFinslerMetricOn_quadFinsler`,
  `FinslerGeometry.fundamentalTensor_quadFinsler`, `FinslerGeometry.sprayCoeff_quadFinsler`,
  `FinslerGeometry.nonlinearConn_quadFinsler`, `FinslerGeometry.sprayRiemann_quadFinsler`, and
  Riemannian volume-density vanishing of `generalSCurvature` and `generalDotSCurvature`.

## Source correspondence

- D. Bao, S.-S. Chern, and Z. Shen, *An Introduction to Riemann--Finsler Geometry*, Graduate Texts
  in Mathematics 200, Springer, 2000, §3.8.
- Z. Shen, *Lectures on Finsler Geometry*, World Scientific, 2001, §6.1, §7.3.
- S. Ohta, *Finsler interpolation inequalities*, Calc. Var. Partial Differential Equations 36
  (2009), 211--249; *Comparison Finsler Geometry*, Springer Monographs in Mathematics, 2021.

## References

* Xinyue Cheng, Yalu Feng, *Concentration and relevant properties of Finsler metric measure
  manifolds*, arXiv:2512.00703 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Matrix ContinuousLinearMap
open PaperLib
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry

/-! ### 1. Joint Regularity Helpers on the Slit Tangent Bundle -/

section SmoothHelpers
variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

private lemma hasFDerivAt_pair_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → G}
    {x y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun z ↦ g (z, y)) ((fderiv ℝ g (x, y)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) x :=
  hg.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma hasFDerivAt_pair_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → G}
    {x y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun w ↦ g (x, w)) ((fderiv ℝ g (x, y)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) y :=
  hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private noncomputable def matrixOfCLM' (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

private lemma contDiffOn_matrix_of' {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {s : Set α} {A : α → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) : ContDiffOn ℝ ∞ A s := by
  have heq : A = matrixOfCLM' n ∘ fun x i j ↦ A x i j := by ext x i j; rfl
  rw [heq]
  exact (matrixOfCLM' n).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr (hA i))

private lemma contDiffOn_matrix_inv' {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {s : Set α} {A : α → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) (hdet : ∀ x ∈ s, (A x).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x)⁻¹) s := by
  have hdet_cd : ContDiffOn ℝ ∞ (fun x ↦ (A x).det) s :=
    (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
      (contDiffOn_matrix_of' hA)
  refine contDiffOn_matrix_of' fun i j ↦ ?_
  have hentry : (fun x ↦ (A x)⁻¹ i j) =
      fun x ↦ (A x).det⁻¹ * ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [hentry]
  refine (hdet_cd.inv hdet).mul ((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞))
    |>.comp_contDiffOn (contDiffOn_matrix_of' fun a b ↦ ?_))
  by_cases ha : a = j
  · subst ha; simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne ha] using hA a b

private lemma contDiffOn_uncurry_velDerivHalfSq' (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      velDerivHalfSq F p.1 p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  let L : E × E → ℝ := fun p ↦ halfSq (F p.1) p.2
  have hL : ContDiffOn ℝ ∞ L S := contDiffOn_const.mul (hF.1.pow 2)
  exact (((compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E)).contDiff.comp_contDiffOn
    (hL.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦ by
      rw [velDerivHalfSq_def]
      exact (hasFDerivAt_pair_right
        ((hL.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv

private lemma contDiffOn_uncurry_fundamentalTensor (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fundamentalTensor (F p.1) p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  have hV := contDiffOn_uncurry_velDerivHalfSq' hU hF
  let T₂ : ((E × E) →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (compL ℝ E (E × E) (E →L[ℝ] ℝ)).flip (ContinuousLinearMap.inr ℝ E E)
  exact (T₂.contDiff.comp_contDiffOn (hV.fderiv_of_isOpen hS (m := ∞) (by simp))).congr
    fun p hp ↦ by
      ext1 u; ext1 v
      rw [fundamentalTensor_apply, ← funext (velDerivHalfSq_def F p.1)]
      exact DFunLike.congr_fun (DFunLike.congr_fun
        (hasFDerivAt_pair_right
          ((hV.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv u) v

private lemma contDiffOn_uncurry_sprayCoeff (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (Function.uncurry (sprayCoeff F))
      (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  let L : E × E → ℝ := fun p ↦ halfSq (F p.1) p.2
  have hL : ContDiffOn ℝ ∞ L S := contDiffOn_const.mul (hF.1.pow 2)
  let inlE : E →L[ℝ] E × E := ContinuousLinearMap.inl ℝ E E
  have hpos : ContDiffOn ℝ ∞ (fun p : E × E ↦ posDerivHalfSq F p.1 p.2) S :=
    (((compL ℝ E (E × E) ℝ).flip inlE).contDiff.comp_contDiffOn
      (hL.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦ by
        rw [posDerivHalfSq_def]
        exact (hasFDerivAt_pair_left
          ((hL.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv
  have hvel := contDiffOn_uncurry_velDerivHalfSq' hU hF
  let T := (compL ℝ E (E × E) (E →L[ℝ] ℝ)).flip inlE
  have hvel_x : ContDiffOn ℝ ∞
      (fun p : E × E ↦ fderiv ℝ (fun z ↦ velDerivHalfSq F z p.2) p.1 p.2) S :=
    ((T.contDiff.comp_contDiffOn (hvel.fderiv_of_isOpen hS (m := ∞) (by simp))).clm_apply
      contDiffOn_snd).congr fun p hp ↦
        DFunLike.congr_fun (hasFDerivAt_pair_left
          ((hvel.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv p.2
  have hrhs : ContDiffOn ℝ ∞ (fun p : E × E ↦ sprayRHS F p.1 p.2) S :=
    (hvel_x.sub hpos).congr fun p _ ↦ (sprayRHS_def F p.1 p.2).symm
  have hginv : ContDiffOn ℝ ∞ (fun p : E × E ↦ (fundamentalMatrix (F p.1) p.2)⁻¹) S := by
    refine contDiffOn_matrix_inv' (fun i j ↦ ?_)
      (fun p hp ↦ ((hF.2 p.1 hp.1).fundamentalMatrix_posDef hp.2).det_pos.ne')
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i 1))
    exact ev.contDiff.comp_contDiffOn (contDiffOn_uncurry_fundamentalTensor hU hF)
  let toLpCLM : (Fin n → ℝ) →L[ℝ] E :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.toContinuousLinearMap
  have hvec : ContDiffOn ℝ ∞ (fun p : E × E ↦ fun i : Fin n ↦
      ∑ j : Fin n, (fundamentalMatrix (F p.1) p.2)⁻¹ i j *
        sprayRHS F p.1 p.2 (EuclideanSpace.single j 1)) S := by
    refine contDiffOn_pi.mpr fun i ↦ ContDiffOn.sum fun j _ ↦ ?_
    let evM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      ((LinearMap.proj j).comp ((LinearMap.proj i).comp
        (Matrix.ofLinearEquiv ℝ).symm.toLinearMap)).toContinuousLinearMap
    let evR : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    exact (evM.contDiff.comp_contDiffOn hginv).mul (evR.contDiff.comp_contDiffOn hrhs)
  refine ((contDiffOn_const (c := (1 / 2 : ℝ))).smul
    (toLpCLM.contDiff.comp_contDiffOn hvec)).congr fun p _ ↦ ?_
  dsimp only [Function.uncurry, toLpCLM]
  rw [sprayCoeff_def]
  rfl

end SmoothHelpers

/-! ### 2. Spray Riemann Curvature Operator, Flag Curvature, and Finsler Ricci Curvature -/

section SprayCurvature
variable {n : ℕ}

/-- The **spray Riemann curvature operator** `R_y : ℝⁿ →L[ℝ] ℝⁿ` at `(x, y)` (Shen, *Lectures on
Finsler Geometry*, eq. (6.7); Bao--Chern--Shen, eq. (3.8.7)), acting on `w` by
`2 D_x G(x, y)(w) - D_y(v ↦ D_x G(x, v)(y))(y)(w) + 2 Γ(x, y)(G(x, y), w) - N(x, y)(N(x, y)(w))`.
-/
noncomputable def sprayRiemann
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F z y) x -
    fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) y +
    (2 : ℝ) • berwaldConn F x y (sprayCoeff F x y) -
    (nonlinearConn F x y).comp (nonlinearConn F x y)

/-- Definitional formula for `FinslerGeometry.sprayRiemann`. -/
theorem sprayRiemann_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sprayRiemann F x y =
      (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F z y) x -
        fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) y +
        (2 : ℝ) • berwaldConn F x y (sprayCoeff F x y) -
        (nonlinearConn F x y).comp (nonlinearConn F x y) := by rfl

@[simp, grind =]
theorem sprayRiemann_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y w : EuclideanSpace ℝ (Fin n)) :
    sprayRiemann F x y w =
      (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F z y) x w -
        fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) y w +
        (2 : ℝ) • berwaldConn F x y (sprayCoeff F x y) w -
        nonlinearConn F x y (nonlinearConn F x y w) := by rfl

/-- The **Finsler flag curvature** `K(x, y, w)` of the two-plane spanned by flagpole `y` and
transverse edge `w` at basepoint `x`:
`g_y(R_y(w), w) / (g_y(y, y) g_y(w, w) - g_y(y, w)^2)`. -/
noncomputable def finslerFlagCurvature
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fundamentalTensor (F x) y (sprayRiemann F x y w) w /
    (fundamentalTensor (F x) y y y * fundamentalTensor (F x) y w w -
      (fundamentalTensor (F x) y y w) ^ 2)

/-- Definitional formula for `FinslerGeometry.finslerFlagCurvature`. -/
theorem finslerFlagCurvature_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y w : EuclideanSpace ℝ (Fin n)) :
    finslerFlagCurvature F x y w =
      fundamentalTensor (F x) y (sprayRiemann F x y w) w /
        (fundamentalTensor (F x) y y y * fundamentalTensor (F x) y w w -
          (fundamentalTensor (F x) y y w) ^ 2) := by rfl

/-- The **Finsler Ricci curvature** `Ric(x, y) = tr(R_y)` at `(x, y)`, defined as the trace of
`sprayRiemann F x y` in the standard basis of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def finslerRicci
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, sprayRiemann F x y (EuclideanSpace.single i 1) i

/-- Definitional formula for `FinslerGeometry.finslerRicci`. -/
theorem finslerRicci_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    finslerRicci F x y = ∑ i : Fin n, sprayRiemann F x y (EuclideanSpace.single i 1) i := by rfl

/-- `finslerRicci F x y` equals the basis-independent linear-map trace of `sprayRiemann F x y`. -/
theorem finslerRicci_eq_trace (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    finslerRicci F x y = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (sprayRiemann F x y).toLinearMap := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, finslerRicci_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [LinearMap.toMatrix_apply, b]

section SprayCurvatureProps
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

private lemma contDiffOn_posFDeriv_sprayCoeff (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ContDiffOn ℝ ∞ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x)
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  let T := (compL ℝ E (E × E) E).flip (ContinuousLinearMap.inl ℝ E E)
  exact ((T.contDiff.comp_contDiffOn
    ((contDiffOn_uncurry_sprayCoeff hU hF).fderiv_of_isOpen hS (m := ∞) (by simp))).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hv ↦ ⟨hx, hv⟩).congr fun v hv ↦ by
      have hd := ((contDiffOn_uncurry_sprayCoeff hU hF).contDiffAt
        (hS.mem_nhds (show (x, v) ∈ S from ⟨hx, hv⟩))).differentiableAt (by simp)
      exact (hasFDerivAt_pair_left hd).fderiv

private lemma isPosHomogeneousOn_posFDeriv_sprayCoeff (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    LorentzFinsler.IsPosHomogeneousOn 2 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x) := by
  intro v hv t ht
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  have heq : (fun z ↦ sprayCoeff F z (t • v)) =ᶠ[𝓝 x] fun z ↦ t ^ 2 • sprayCoeff F z v := by
    filter_upwards [hU.mem_nhds hx] with z hz
    simpa only [Real.rpow_two] using hF.isPosHomogeneousOn_sprayCoeff hU hz hv ht
  have hd : DifferentiableAt ℝ (fun z ↦ sprayCoeff F z v) x :=
    (hasFDerivAt_pair_left (((contDiffOn_uncurry_sprayCoeff hU hF).contDiffAt
      ((hU.prod isOpen_compl_singleton).mem_nhds
        (show (x, v) ∈ U ×ˢ ({(0 : E)}ᶜ : Set E) from ⟨hx, hv⟩))).differentiableAt
      (by simp))).differentiableAt
  rw [heq.fderiv_eq, Real.rpow_two]
  exact (hd.hasFDerivAt.const_smul (t ^ 2)).fderiv

/-- **Radial Vanishing of Spray Riemann Curvature (`R_y(y) = 0`).** For a smooth Finsler metric
`F` on open `U` and `x ∈ U`, `y ≠ 0`, the flagpole `y` lies in the kernel of `sprayRiemann F x y`.
-/
theorem IsSmoothFinslerMetricOn.sprayRiemann_apply_self (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hy : y ≠ 0) : sprayRiemann F x y y = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let evy : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E y
  have hhom : LorentzFinsler.IsPosHomogeneousOn 2 ({(0 : E)}ᶜ : Set E)
      (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) := fun v hv t ht ↦
    DFunLike.congr_fun (isPosHomogeneousOn_posFDeriv_sprayCoeff hU hF hx hv ht) y
  have hdiff : DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) y :=
    evy.differentiableAt.comp y ((contDiffOn_posFDeriv_sprayCoeff hU hF hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy) |>.differentiableAt (by simp))
  have h12 : fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) y y =
      (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F z y) x y :=
    hhom.fderiv_apply_self hy hdiff
  have h3 : (2 : ℝ) • berwaldConn F x y (sprayCoeff F x y) y =
      nonlinearConn F x y ((2 : ℝ) • sprayCoeff F x y) := by
    rw [hF.berwaldConn_symm hU hx hy, hF.berwaldConn_apply_self hU hx hy, map_smul]
  have h4 : nonlinearConn F x y (nonlinearConn F x y y) =
      nonlinearConn F x y ((2 : ℝ) • sprayCoeff F x y) := by
    rw [hF.nonlinearConn_apply_self hU hx hy]
  rw [sprayRiemann_apply, h12, sub_self, zero_add, h3, h4, sub_self]

/-- Trace of any continuous linear operator `L` on `ℝⁿ` equals its `g_y`-inner-product trace in
any `g_y`-orthonormal frame `e : Fin n → ℝⁿ`. -/
theorem IsMinkowskiNorm.trace_eq_sum_fundamentalTensor {F₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {e : Fin n → EuclideanSpace ℝ (Fin n)}
    (he : ∀ i j, fundamentalTensor F₀ y (e i) (e j) = if i = j then 1 else 0) :
    ∑ i : Fin n, L (EuclideanSpace.single i 1) i =
      ∑ i : Fin n, fundamentalTensor F₀ y (L (e i)) (e i) := by
  cases n with
  | zero => simp
  | succ k =>
    have hli : LinearIndependent ℝ e := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : fundamentalTensor F₀ y (∑ j, c j • e j) (e i) = 0 := by simp [hc]
      simpa [map_sum, map_smul, he] using h0
    let b : Module.Basis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1))) :=
      basisOfLinearIndependentOfCardEqFinrank hli
        (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    have hb_apply : ∀ i, b i = e i := fun i ↦ by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hrepr : ∀ (v : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin (k + 1)),
        b.repr v i = fundamentalTensor F₀ y v (e i) := fun v i ↦ by
      conv_rhs => rw [← b.sum_repr v]
      simp [hb_apply, map_sum, map_smul, he]
    have htr : ∑ i : Fin (k + 1), L (EuclideanSpace.single i 1) i =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (k + 1))) L.toLinearMap := by
      let b₀ := (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis
      rw [LinearMap.trace_eq_matrix_trace ℝ b₀, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [LinearMap.toMatrix_apply, b₀]
    rw [htr, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb_apply, hrepr]
    rfl

/-- **Flag-Curvature Decomposition of Finsler Ricci Curvature.** If `F x` is a Minkowski norm,
`y ≠ 0`, `sprayRiemann F x y y = 0`, and `e : Fin n → ℝⁿ` is a `g_y`-orthonormal basis with
`e i₀ = (F x y)⁻¹ • y`, then `finslerRicci F x y` equals `(F x y) ^ 2` times the sum of
`finslerFlagCurvature F x y (e i)` over `i ≠ i₀`. -/
theorem IsMinkowskiNorm.finslerRicci_eq_sq_mul_sum_finslerFlagCurvature
    {x y : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x)) (hy : y ≠ 0)
    (hRy : sprayRiemann F x y y = 0) {e : Fin n → EuclideanSpace ℝ (Fin n)}
    (he : ∀ i j, fundamentalTensor (F x) y (e i) (e j) = if i = j then 1 else 0)
    {i₀ : Fin n} (hei₀ : e i₀ = (F x y)⁻¹ • y) :
    finslerRicci F x y =
      (F x y) ^ 2 * ∑ i ∈ Finset.univ.erase i₀, finslerFlagCurvature F x y (e i) := by
  have hFpos : 0 < F x y := hFx.pos_of_ne_zero hy
  have hFsq_ne : (F x y) ^ 2 ≠ 0 := (sq_pos_of_pos hFpos).ne'
  have hy_eq : y = F x y • e i₀ := by
    rw [hei₀, smul_smul, mul_inv_cancel₀ hFpos.ne', one_smul]
  rw [finslerRicci_def, IsMinkowskiNorm.trace_eq_sum_fundamentalTensor (sprayRiemann F x y) he,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h0 : fundamentalTensor (F x) y (sprayRiemann F x y (e i₀)) (e i₀) = 0 := by
    have hRe0 : sprayRiemann F x y (e i₀) = 0 := by rw [hei₀, map_smul, hRy, smul_zero]
    simp [hRe0]
  rw [h0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
  have hyi : fundamentalTensor (F x) y y (e i) = 0 := by
    have he0i : fundamentalTensor (F x) y (e i₀) (e i) = 0 := by
      rw [he i₀ i, ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim]
    calc fundamentalTensor (F x) y y (e i)
        = F x y * fundamentalTensor (F x) y (e i₀) (e i) := by
            conv_lhs => rw [show fundamentalTensor (F x) y y (e i) =
              (fundamentalTensor (F x) y (F x y • e i₀)) (e i) by rw [← hy_eq]]
            simp [smul_eq_mul]
      _ = 0 := by rw [he0i, mul_zero]
  have heii : fundamentalTensor (F x) y (e i) (e i) = 1 := by simp [he i i]
  rw [finslerFlagCurvature_def, hFx.fundamentalTensor_apply_self_self hy, heii,
    hyi, mul_one, zero_pow two_ne_zero, sub_zero, mul_div_cancel₀ _ hFsq_ne]

/-- **Flag-Curvature Formula for Smooth Finsler Metrics.** For `hF : IsSmoothFinslerMetricOn F U`
(`IsOpen U`, `x ∈ U`, `y ≠ 0`) and any `g_y`-orthonormal basis `e` with `e i₀ = (F x y)⁻¹ • y`,
`finslerRicci F x y = (F x y) ^ 2 * ∑ i ∈ Finset.univ.erase i₀, finslerFlagCurvature F x y (e i)`.
-/
theorem IsSmoothFinslerMetricOn.finslerRicci_eq_sq_mul_sum_finslerFlagCurvature (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    {e : Fin n → EuclideanSpace ℝ (Fin n)}
    (he : ∀ i j, fundamentalTensor (F x) y (e i) (e j) = if i = j then 1 else 0)
    {i₀ : Fin n} (hei₀ : e i₀ = (F x y)⁻¹ • y) :
    finslerRicci F x y =
      (F x y) ^ 2 * ∑ i ∈ Finset.univ.erase i₀, finslerFlagCurvature F x y (e i) :=
  (hF.2 x hx).finslerRicci_eq_sq_mul_sum_finslerFlagCurvature hy
    (hF.sprayRiemann_apply_self hU hx hy) he hei₀

/-- Positive `2`-homogeneity of `sprayRiemann F x` in the velocity `y ≠ 0`. -/
theorem IsSmoothFinslerMetricOn.sprayRiemann_smul_pos (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    sprayRiemann F x (t • y) = t ^ 2 • sprayRiemann F x y := by
  let E := EuclideanSpace ℝ (Fin n)
  have h1 : fderiv ℝ (fun z ↦ sprayCoeff F z (t • y)) x =
      t ^ 2 • fderiv ℝ (fun z ↦ sprayCoeff F z y) x := by
    simpa only [Real.rpow_two] using isPosHomogeneousOn_posFDeriv_sprayCoeff hU hF hx hy ht
  have h2 : fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x (t • y)) (t • y) =
      t ^ 2 • fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) y := by
    let evy : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E y
    have hhom : LorentzFinsler.IsPosHomogeneousOn 2 ({(0 : E)}ᶜ : Set E)
        (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) := fun v hv s hs ↦
      DFunLike.congr_fun (isPosHomogeneousOn_posFDeriv_sprayCoeff hU hF hx hv hs) y
    have hd : DifferentiableOn ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y)
        ({(0 : E)}ᶜ : Set E) :=
      evy.contDiff.comp_contDiffOn (contDiffOn_posFDeriv_sprayCoeff hU hF hx)
        |>.differentiableOn (by simp)
    have hfd_t : fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) (t • y) =
        t • fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) y := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
        hhom.fderiv isOpen_compl_singleton LorentzFinsler.isPosCone_compl_singleton_zero hd hy ht
    have hlin : (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x (t • y)) =
        fun v ↦ t • fderiv ℝ (fun z ↦ sprayCoeff F z v) x y := funext fun v ↦ map_smul _ t y
    have hd_ty : DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) (t • y) :=
      (hd _ (smul_ne_zero ht.ne' hy)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (smul_ne_zero ht.ne' hy))
    have hsm := (hd_ty.hasFDerivAt.const_smul t).fderiv
    change fderiv ℝ (fun v ↦ t • fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) (t • y) = _ at hsm
    rw [hlin, hsm, hfd_t, smul_smul, ← sq]
  have hG : sprayCoeff F x (t • y) = t ^ 2 • sprayCoeff F x y := by
    simpa only [Real.rpow_two] using hF.isPosHomogeneousOn_sprayCoeff hU hx hy ht
  have hB : berwaldConn F x (t • y) = berwaldConn F x y := by
    simpa only [Real.rpow_zero, one_smul] using hF.isPosHomogeneousOn_berwaldConn hU hx hy ht
  have hN : nonlinearConn F x (t • y) = t • nonlinearConn F x y := by
    simpa only [Real.rpow_one] using hF.isPosHomogeneousOn_nonlinearConn hU hx hy ht
  ext1 w
  rw [smul_apply, sprayRiemann_apply, sprayRiemann_apply, h1, h2, hG, hB, hN]
  simp only [smul_apply, map_smul, smul_sub, smul_add, smul_smul]
  module

/-- Positive `2`-homogeneity of `finslerRicci F x` in the velocity `y ≠ 0`. -/
theorem IsSmoothFinslerMetricOn.finslerRicci_smul_pos (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    finslerRicci F x (t • y) = t ^ 2 * finslerRicci F x y := by
  rw [finslerRicci_def, finslerRicci_def, hF.sprayRiemann_smul_pos hU hx hy ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [smul_eq_mul]

end SprayCurvatureProps
end SprayCurvature

/-! ### 3. Arbitrary-Density Distortion, $S$-Curvature, $\dot{S}$, and Weighted Ricci -/

section WeightedCurvatures
variable {n : ℕ}

/-- Arbitrary-density distortion `τ_σ(x, y) = log (√det(g(x, y)) / σ(x))` on `ℝⁿ`. -/
noncomputable def generalDistortion
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (Real.sqrt (fundamentalMatrix (F x) y).det / σ x)

/-- Definitional formula for `FinslerGeometry.generalDistortion`. -/
theorem generalDistortion_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    generalDistortion F σ x y = Real.log (Real.sqrt (fundamentalMatrix (F x) y).det / σ x) := by
  rfl

/-- Specializing `generalDistortion` to the Busemann--Hausdorff density `x ↦ σ_BH(F x)` recovers
`Cartan.distortion`. -/
theorem generalDistortion_busemannHausdorffSigma_eq_distortion
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    generalDistortion F (fun z ↦ busemannHausdorffSigma (F z)) x y = distortion F x y := by
  rw [generalDistortion_def, distortion_def]

/-- Arbitrary-density $S$-curvature `S_σ(x, y) = D(τ_σ)(x, y)(y, -2 • G(x, y))` along the geodesic
spray on `ℝⁿ × ℝⁿ`. -/
noncomputable def generalSCurvature
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (Function.uncurry (generalDistortion F σ)) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y)

/-- Definitional formula for `FinslerGeometry.generalSCurvature`. -/
theorem generalSCurvature_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    generalSCurvature F σ x y =
      fderiv ℝ (Function.uncurry (generalDistortion F σ)) (x, y)
        (y, -(2 : ℝ) • sprayCoeff F x y) := by rfl

/-- Specializing `generalSCurvature` to `x ↦ busemannHausdorffSigma (F x)` recovers
`Cartan.sCurvature`. -/
theorem generalSCurvature_busemannHausdorffSigma_eq_sCurvature
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    generalSCurvature F (fun z ↦ busemannHausdorffSigma (F z)) x y = sCurvature F x y := by
  have heq : Function.uncurry (generalDistortion F (fun z ↦ busemannHausdorffSigma (F z))) =
      Function.uncurry (distortion F) :=
    funext fun p ↦ generalDistortion_busemannHausdorffSigma_eq_distortion F p.1 p.2
  rw [generalSCurvature_def, sCurvature_def, heq]

/-- Geodesic derivative `Ṡ_σ(x, y) = D(S_σ)(x, y)(y, -2 • G(x, y))` of the $S$-curvature along the
geodesic spray. -/
noncomputable def generalDotSCurvature
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (Function.uncurry (generalSCurvature F σ)) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y)

/-- Definitional formula for `FinslerGeometry.generalDotSCurvature`. -/
theorem generalDotSCurvature_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    generalDotSCurvature F σ x y =
      fderiv ℝ (Function.uncurry (generalSCurvature F σ)) (x, y)
        (y, -(2 : ℝ) • sprayCoeff F x y) := by rfl

/-- Ohta's weighted Finsler Ricci curvature `Ric_N(x, y) = Ric(x, y) + Ṡ_σ(x, y) - S_σ(x, y)² /
(N - n)` on `ℝⁿ`. -/
noncomputable def euclideanWeightedRicciN
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  finslerRicci F x y + generalDotSCurvature F σ x y -
    (generalSCurvature F σ x y) ^ 2 / (N - (n : ℝ))

/-- Definitional formula for `FinslerGeometry.euclideanWeightedRicciN`. -/
theorem euclideanWeightedRicciN_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanWeightedRicciN F σ N x y =
      finslerRicci F x y + generalDotSCurvature F σ x y -
        (generalSCurvature F σ x y) ^ 2 / (N - (n : ℝ)) := by rfl

/-- Infinite-dimensional weighted Finsler Ricci curvature `Ric_∞(x, y) = Ric(x, y) + Ṡ_σ(x, y)` on
`ℝⁿ`. -/
noncomputable def euclideanWeightedRicciInfty
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  finslerRicci F x y + generalDotSCurvature F σ x y

/-- Definitional formula for `FinslerGeometry.euclideanWeightedRicciInfty`. -/
theorem euclideanWeightedRicciInfty_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanWeightedRicciInfty F σ x y = finslerRicci F x y + generalDotSCurvature F σ x y := by
  rfl

section WeightedCurvatureProps
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {σ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}

/-- Logarithmic splitting `(1 / 2) * log det(g(x, y)) - log(σ x)` of `generalDistortion` when
`F x` is a Minkowski norm, `y ≠ 0`, and `σ x ≠ 0`. -/
theorem IsMinkowskiNorm.generalDistortion_eq_sub {x y : EuclideanSpace ℝ (Fin n)}
    (hFx : IsMinkowskiNorm (F x)) (hy : y ≠ 0) (hσ : σ x ≠ 0) :
    generalDistortion F σ x y =
      (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F x) y).det - Real.log (σ x) := by
  have hdet_pos := (hFx.fundamentalMatrix_posDef hy).det_pos
  rw [generalDistortion_def, Real.log_div (Real.sqrt_pos.mpr hdet_pos).ne' hσ,
    Real.log_sqrt hdet_pos.le, div_eq_inv_mul, one_div]

private lemma sprayDeriv_scale (hU : IsOpen U)
    {H H' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {G G' : EuclideanSpace ℝ (Fin n)} {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hH : ∀ z ∈ U, ∀ v ≠ 0, H' z (a • v) = c * H z v) (hG : G' = a ^ 2 • G)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    fderiv ℝ (Function.uncurry H') (x, a • y) (a • y, -(2 : ℝ) • G') =
      (a * c) * fderiv ℝ (Function.uncurry H) (x, y) (y, -(2 : ℝ) • G) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Φ : E × E → ℝ := Function.uncurry H
  let Φ' : E × E → ℝ := Function.uncurry H'
  let S : (E × E) ≃L[ℝ] (E × E) :=
    { toFun := fun p ↦ (p.1, a • p.2), invFun := fun p ↦ (p.1, a⁻¹ • p.2)
      map_add' := fun p q ↦ Prod.ext rfl (smul_add a p.2 q.2)
      map_smul' := fun r p ↦ Prod.ext rfl (smul_comm a r p.2)
      left_inv := fun p ↦ Prod.ext rfl (inv_smul_smul₀ ha p.2)
      right_inv := fun p ↦ Prod.ext rfl (smul_inv_smul₀ ha p.2)
      continuous_toFun := continuous_fst.prodMk (continuous_snd.const_smul a)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.const_smul a⁻¹) }
  have hΦ_eq : (Φ' ∘ S) =ᶠ[𝓝 (x, y)] fun p ↦ c * Φ p := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds
      (show (x, y) ∈ U ×ˢ ({(0 : E)}ᶜ : Set E) from ⟨hx, hy⟩)] with p hp
    exact hH p.1 hp.1 p.2 hp.2
  have hΦ_inv : Φ' =ᶠ[𝓝 (x, a • y)] fun p ↦ c * Φ (S.symm p) := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds
      (show (x, a • y) ∈ U ×ˢ ({(0 : E)}ᶜ : Set E) from ⟨hx, smul_ne_zero ha hy⟩)] with p hp
    change H' p.1 p.2 = c * H p.1 (a⁻¹ • p.2)
    conv_lhs => rw [← smul_inv_smul₀ ha p.2]
    exact hH p.1 hp.1 (a⁻¹ • p.2) (smul_ne_zero (inv_ne_zero ha) hp.2)
  have hvec : (a • y, -(2 : ℝ) • G') = a • S (y, -(2 : ℝ) • G) :=
    Prod.ext rfl (by
      rw [hG]
      simp only [S, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.smul_snd, smul_neg, neg_smul, smul_smul]
      rw [show (-2 * a ^ 2 : ℝ) = -(a * (a * 2)) by ring, neg_smul])
  rw [hvec]
  by_cases hd : DifferentiableAt ℝ Φ (x, y)
  · have hd_ay : DifferentiableAt ℝ Φ' (x, a • y) := by
      have hpt : S.symm (x, a • y) = (x, y) := Prod.ext rfl (inv_smul_smul₀ ha y)
      exact (((by rw [hpt]; exact hd : DifferentiableAt ℝ Φ (S.symm (x, a • y))).comp (x, a • y)
        S.symm.differentiableAt).const_mul c).congr_of_eventuallyEq hΦ_inv
    have hfd : (fderiv ℝ Φ' (x, a • y)).comp S.toContinuousLinearMap = c • fderiv ℝ Φ (x, y) :=
      (hd_ay.hasFDerivAt.comp (x, y) S.toContinuousLinearMap.hasFDerivAt).fderiv.symm.trans
        (hΦ_eq.fderiv_eq.trans (hd.hasFDerivAt.const_mul c).fderiv)
    have hval : fderiv ℝ Φ' (x, a • y) (S (y, -(2 : ℝ) • G)) =
        c * fderiv ℝ Φ (x, y) (y, -(2 : ℝ) • G) :=
      DFunLike.congr_fun hfd (y, -(2 : ℝ) • G)
    rw [map_smul, smul_eq_mul, show fderiv ℝ (Function.uncurry H') = fderiv ℝ Φ' from rfl, hval,
      mul_assoc]
  · have hnd_ay : ¬ DifferentiableAt ℝ Φ' (x, a • y) := fun hd_ay ↦ by
      have hd_c : DifferentiableAt ℝ (fun p ↦ c * Φ p) (x, y) :=
        (hd_ay.comp (x, y) S.toContinuousLinearMap.differentiableAt).congr_of_eventuallyEq
          hΦ_eq.symm
      exact hd (by simpa only [inv_mul_cancel_left₀ hc] using hd_c.const_mul c⁻¹)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd_ay]
    simp

/-- Positive `0`-homogeneity of `generalDistortion F σ x` in the velocity `y ≠ 0`. -/
theorem IsMinkowskiNorm.generalDistortion_smul_pos {x y : EuclideanSpace ℝ (Fin n)}
    (hFx : IsMinkowskiNorm (F x)) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    generalDistortion F σ x (t • y) = generalDistortion F σ x y := by
  have hg : fundamentalMatrix (F x) (t • y) = fundamentalMatrix (F x) y := by
    simpa only [Real.rpow_zero, one_smul] using hFx.isPosHomogeneousOn_fundamentalMatrix hy ht
  rw [generalDistortion_def, generalDistortion_def, hg]

/-- Velocity `0`-homogeneity of `generalDistortion` for a smooth Finsler metric on `U`. -/
theorem IsSmoothFinslerMetricOn.generalDistortion_smul_pos (hF : IsSmoothFinslerMetricOn F U)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    generalDistortion F σ x (t • y) = generalDistortion F σ x y :=
  (hF.2 x hx).generalDistortion_smul_pos hy ht

/-- Positive `1`-homogeneity of `generalSCurvature F σ x` in the velocity `y ≠ 0`. -/
theorem IsSmoothFinslerMetricOn.generalSCurvature_smul_pos (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    generalSCurvature F σ x (t • y) = t * generalSCurvature F σ x y := by
  have hG : sprayCoeff F x (t • y) = t ^ 2 • sprayCoeff F x y := by
    simpa only [Real.rpow_two] using hF.isPosHomogeneousOn_sprayCoeff hU hx hy ht
  simpa only [generalSCurvature_def, mul_one] using
    sprayDeriv_scale hU ht.ne' one_ne_zero
      (fun z hz v hv ↦ by simpa only [one_mul] using (hF.2 z hz).generalDistortion_smul_pos hv ht)
      hG hx hy

/-- Positive `2`-homogeneity of `generalDotSCurvature F σ x` in the velocity `y ≠ 0`. -/
theorem IsSmoothFinslerMetricOn.generalDotSCurvature_smul_pos (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    generalDotSCurvature F σ x (t • y) = t ^ 2 * generalDotSCurvature F σ x y := by
  have hG : sprayCoeff F x (t • y) = t ^ 2 • sprayCoeff F x y := by
    simpa only [Real.rpow_two] using hF.isPosHomogeneousOn_sprayCoeff hU hx hy ht
  simpa only [generalDotSCurvature_def, sq] using
    sprayDeriv_scale hU ht.ne' ht.ne'
      (fun z hz v hv ↦ hF.generalSCurvature_smul_pos hU σ hz hv ht) hG hx hy

/-- Positive `2`-homogeneity of `euclideanWeightedRicciInfty F σ x` in the velocity `y ≠ 0`. -/
theorem IsSmoothFinslerMetricOn.euclideanWeightedRicciInfty_smul_pos (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    euclideanWeightedRicciInfty F σ x (t • y) = t ^ 2 * euclideanWeightedRicciInfty F σ x y := by
  rw [euclideanWeightedRicciInfty_def, euclideanWeightedRicciInfty_def,
    hF.finslerRicci_smul_pos hU hx hy ht, hF.generalDotSCurvature_smul_pos hU σ hx hy ht, mul_add]

/-- Positive `2`-homogeneity of `euclideanWeightedRicciN F σ N x` in the velocity `y ≠ 0`. -/
theorem IsSmoothFinslerMetricOn.euclideanWeightedRicciN_smul_pos (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (σ : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    euclideanWeightedRicciN F σ N x (t • y) = t ^ 2 * euclideanWeightedRicciN F σ N x y := by
  rw [euclideanWeightedRicciN_def, euclideanWeightedRicciN_def,
    hF.finslerRicci_smul_pos hU hx hy ht, hF.generalDotSCurvature_smul_pos hU σ hx hy ht,
    hF.generalSCurvature_smul_pos hU σ hx hy ht]
  ring

/-- Multiplying the density `σ` by a constant `c > 0` shifts `generalDistortion` by `-log c`. -/
theorem generalDistortion_const_mul {x y : EuclideanSpace ℝ (Fin n)}
    (hFx : IsMinkowskiNorm (F x)) (hy : y ≠ 0) (hσ : 0 < σ x) {c : ℝ} (hc : 0 < c) :
    generalDistortion F (fun z ↦ c * σ z) x y = generalDistortion F σ x y - Real.log c := by
  have hdet : 0 < Real.sqrt (fundamentalMatrix (F x) y).det :=
    Real.sqrt_pos.mpr (hFx.fundamentalMatrix_posDef hy).det_pos
  rw [generalDistortion_def, generalDistortion_def, mul_comm c (σ x), ← div_div,
    Real.log_div (div_pos hdet hσ).ne' hc.ne']

/-- Constant positive rescaling of the density `σ` leaves `generalSCurvature` invariant. -/
theorem generalSCurvature_const_mul (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) (hσ_pos : 0 < σ x)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) {c : ℝ} (hc : 0 < c) :
    generalSCurvature F (fun z ↦ c * σ z) x y = generalSCurvature F σ x y := by
  have hσ_cont : ContinuousAt σ x :=
    (hσ_cd.contDiffAt (hU.mem_nhds hx)).continuousAt
  have hσ_ev : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in 𝓝 (x, y),
      0 < σ p.1 :=
    (continuous_fst.continuousAt (x := (x, y))).eventually
      (hσ_cont.eventually (isOpen_Ioi.mem_nhds hσ_pos))
  have heq : Function.uncurry (generalDistortion F (fun z ↦ c * σ z)) =ᶠ[𝓝 (x, y)]
      fun p ↦ Function.uncurry (generalDistortion F σ) p - Real.log c := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds
      (show (x, y) ∈ U ×ˢ ({(0 : _)}ᶜ : Set _) from ⟨hx, hy⟩), hσ_ev] with p hp hpos
    exact generalDistortion_const_mul (hF.2 p.1 hp.1) hp.2 hpos hc
  rw [generalSCurvature_def, generalSCurvature_def, heq.fderiv_eq, fderiv_sub_const]

/-- Constant positive rescaling of the density `σ` leaves `generalDotSCurvature` invariant. -/
theorem generalDotSCurvature_const_mul (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) (hσ_pos : 0 < σ x)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) {c : ℝ} (hc : 0 < c) :
    generalDotSCurvature F (fun z ↦ c * σ z) x y = generalDotSCurvature F σ x y := by
  have hσ_cont : ContinuousAt σ x :=
    (hσ_cd.contDiffAt (hU.mem_nhds hx)).continuousAt
  have hσ_ev : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in 𝓝 (x, y),
      0 < σ p.1 :=
    (continuous_fst.continuousAt (x := (x, y))).eventually
      (hσ_cont.eventually (isOpen_Ioi.mem_nhds hσ_pos))
  have heq : Function.uncurry (generalSCurvature F (fun z ↦ c * σ z)) =ᶠ[𝓝 (x, y)]
      Function.uncurry (generalSCurvature F σ) := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds
      (show (x, y) ∈ U ×ˢ ({(0 : _)}ᶜ : Set _) from ⟨hx, hy⟩), hσ_ev] with p hp hpos
    exact generalSCurvature_const_mul hU hF hp.1 hp.2 hpos hσ_cd hc
  rw [generalDotSCurvature_def, generalDotSCurvature_def, heq.fderiv_eq]

end WeightedCurvatureProps
end WeightedCurvatures

/-! ### 4. Reverse Finsler Metric Invariance -/

section ReverseMetric
variable {n : ℕ}

/-- The **reverse Euclidean Finsler metric** `F⃖(x, y) = F(x, -y)`. -/
def reverseEuclideanFinsler (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  F x (-y)

/-- Definitional formula for `FinslerGeometry.reverseEuclideanFinsler`. -/
theorem reverseEuclideanFinsler_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    reverseEuclideanFinsler F = fun x y ↦ F x (-y) := by rfl

@[simp, grind =]
theorem reverseEuclideanFinsler_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    reverseEuclideanFinsler F x y = F x (-y) := by rfl

section ReverseProps
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

/-- If `F₀` is a Minkowski norm on a normed space, so is `y ↦ F₀ (-y)`. -/
theorem IsMinkowskiNorm.comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₀ : E → ℝ} (hF₀ : IsMinkowskiNorm F₀) : IsMinkowskiNorm (fun y ↦ F₀ (-y)) :=
  hF₀.comp_continuousLinearMap (L := -ContinuousLinearMap.id ℝ E) neg_injective

/-- If `F` is a smooth Finsler metric on `U`, so is `fun z v ↦ F z (-v)`. -/
theorem IsSmoothFinslerMetricOn.reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → ℝ} {U : Set E} (hF : IsSmoothFinslerMetricOn F U) :
    IsSmoothFinslerMetricOn (fun z v ↦ F z (-v)) U :=
  ⟨hF.1.comp (contDiffOn_fst.prodMk contDiffOn_snd.neg)
    fun _ hp ↦ ⟨hp.1, neg_ne_zero.mpr hp.2⟩, fun x hx ↦ (hF.2 x hx).comp_neg⟩

/-- `reverseEuclideanFinsler F` is a smooth Finsler metric on `U` whenever `F` is. -/
theorem IsSmoothFinslerMetricOn.reverseEuclideanFinsler (hF : IsSmoothFinslerMetricOn F U) :
    IsSmoothFinslerMetricOn (FinslerGeometry.reverseEuclideanFinsler F) U := by
  rw [reverseEuclideanFinsler_def]
  exact hF.reverse

private lemma fundamentalMatrix_reverse {F₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF₀ : IsMinkowskiNorm F₀) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    fundamentalMatrix (fun v ↦ F₀ (-v)) (-y) = fundamentalMatrix F₀ y := by
  let negCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -ContinuousLinearMap.id ℝ _
  ext i j
  have h := fundamentalTensor_comp_continuousLinearMap negCLM
    (y := -y) (by simpa [negCLM] using (hF₀.contDiffAt_halfSq hy).of_le (by simp))
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hfn : (fun v ↦ F₀ (-v)) = F₀ ∘ negCLM := rfl
  rw [fundamentalMatrix_apply, fundamentalMatrix_apply, hfn]
  simpa only [negCLM, neg_apply, id_apply, neg_neg, map_neg, neg_inj] using h

/-- Spray coefficients of the reverse metric: `G_{F⃖}(x, -y) = G_F(x, y)`. -/
theorem sprayCoeff_reverse (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    sprayCoeff (fun z v ↦ F z (-v)) x (-y) = sprayCoeff F x y := by
  let negCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -ContinuousLinearMap.id ℝ _
  have hpos : posDerivHalfSq (fun z v ↦ F z (-v)) x (-y) = posDerivHalfSq F x y := by
    have heq : (fun z ↦ halfSq (fun v ↦ F z (-v)) (-y)) = fun z ↦ halfSq (F z) y := by
      ext z; simp [halfSq_apply]
    rw [posDerivHalfSq_def, posDerivHalfSq_def, heq]
  have hvel : (fun z ↦ velDerivHalfSq (fun z v ↦ F z (-v)) z (-y)) =ᶠ[𝓝 x]
      fun z ↦ -velDerivHalfSq F z y := by
    filter_upwards [hU.mem_nhds hx] with z hz
    have hd := ((hF.2 z hz).contDiffAt_halfSq hy).differentiableAt (by simp)
    have hcomp : halfSq (fun v ↦ F z (-v)) = halfSq (F z) ∘ negCLM := by
      ext v; simp [negCLM, halfSq_apply]
    rw [velDerivHalfSq_def, velDerivHalfSq_def, hcomp,
      ((by simpa [negCLM] using hd : DifferentiableAt ℝ (halfSq (F z)) (negCLM (-y))).hasFDerivAt
        |>.comp (-y) negCLM.hasFDerivAt).fderiv]
    ext1 w
    simp [negCLM]
  have hd_vel : DifferentiableAt ℝ (fun z ↦ velDerivHalfSq F z y) x :=
    (hasFDerivAt_pair_left (((contDiffOn_uncurry_velDerivHalfSq' hU hF).contDiffAt
      ((hU.prod isOpen_compl_singleton).mem_nhds
        (show (x, y) ∈ U ×ˢ ({(0 : _)}ᶜ : Set _) from ⟨hx, hy⟩))).differentiableAt
      (by simp))).differentiableAt
  have hrhs : sprayRHS (fun z v ↦ F z (-v)) x (-y) = sprayRHS F x y := by
    have hneg := hd_vel.hasFDerivAt.neg.fderiv
    change fderiv ℝ (fun z ↦ -velDerivHalfSq F z y) x = _ at hneg
    rw [sprayRHS_def, sprayRHS_def, hpos, hvel.fderiv_eq, hneg]
    simp
  rw [sprayCoeff_def, sprayCoeff_def, fundamentalMatrix_reverse (hF.2 x hx) hy, hrhs]

/-- Nonlinear connection of the reverse metric: `N_{F⃖}(x, -y) = -N_F(x, y)`. -/
theorem nonlinearConn_reverse (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    nonlinearConn (fun z v ↦ F z (-v)) x (-y) = -nonlinearConn F x y := by
  let negCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -ContinuousLinearMap.id ℝ _
  have heq : sprayCoeff (fun z v ↦ F z (-v)) x =ᶠ[𝓝 (-y)] sprayCoeff F x ∘ negCLM := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hy)] with u hu
    simpa [negCLM] using sprayCoeff_reverse hU hF hx (neg_ne_zero.mpr hu)
  have hd : DifferentiableAt ℝ (sprayCoeff F x) y :=
    ((hF.contDiffOn_sprayCoeff hU hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  rw [nonlinearConn_def, nonlinearConn_def, heq.fderiv_eq,
    ((by simpa [negCLM] using hd : DifferentiableAt ℝ (sprayCoeff F x) (negCLM (-y))).hasFDerivAt
      |>.comp (-y) negCLM.hasFDerivAt).fderiv]
  ext1 w
  simp [negCLM]

/-- Berwald connection of the reverse metric: `Γ_{F⃖}(x, -y) = Γ_F(x, y)`. -/
theorem berwaldConn_reverse (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    berwaldConn (fun z v ↦ F z (-v)) x (-y) = berwaldConn F x y := by
  let negCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -ContinuousLinearMap.id ℝ _
  have heq : nonlinearConn (fun z v ↦ F z (-v)) x =ᶠ[𝓝 (-y)]
      fun u ↦ -nonlinearConn F x (negCLM u) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hy)] with u hu
    simpa [negCLM] using nonlinearConn_reverse hU hF hx (neg_ne_zero.mpr hu)
  have hd : DifferentiableAt ℝ (nonlinearConn F x) y :=
    ((hF.contDiffOn_nonlinearConn hU hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hcomp := (((by simpa [negCLM] using hd : DifferentiableAt ℝ (nonlinearConn F x)
    (negCLM (-y))).hasFDerivAt.comp (-y) negCLM.hasFDerivAt).neg).fderiv
  change fderiv ℝ (fun u ↦ -nonlinearConn F x (negCLM u)) (-y) = _ at hcomp
  rw [berwaldConn_def, berwaldConn_def, heq.fderiv_eq, hcomp]
  ext1 u
  ext1 v
  simp [negCLM]

/-- Spray Riemann curvature of the reverse metric: `R_{F⃖}(x, -y) = R_F(x, y)`. -/
theorem sprayRiemann_reverse (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    sprayRiemann (fun z v ↦ F z (-v)) x (-y) = sprayRiemann F x y := by
  let negCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -ContinuousLinearMap.id ℝ _
  have h1 : fderiv ℝ (fun z ↦ sprayCoeff (fun z' v ↦ F z' (-v)) z (-y)) x =
      fderiv ℝ (fun z ↦ sprayCoeff F z y) x := by
    have heq : (fun z ↦ sprayCoeff (fun z' v ↦ F z' (-v)) z (-y)) =ᶠ[𝓝 x]
        fun z ↦ sprayCoeff F z y := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact sprayCoeff_reverse hU hF hz hy
    exact heq.fderiv_eq
  have h2 : fderiv ℝ (fun u ↦ fderiv ℝ (fun z ↦ sprayCoeff (fun z' v ↦ F z' (-v)) z u) x (-y))
      (-y) = fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y) y := by
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x y
    have heq :
        (fun u ↦ fderiv ℝ (fun z ↦ sprayCoeff (fun z' v ↦ F z' (-v)) z u) x (-y)) =ᶠ[𝓝 (-y)]
          fun u ↦ -g (negCLM u) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hy)] with u hu
      have hz_eq : (fun z ↦ sprayCoeff (fun z' v ↦ F z' (-v)) z u) =ᶠ[𝓝 x]
          fun z ↦ sprayCoeff F z (-u) := by
        filter_upwards [hU.mem_nhds hx] with z hz
        simpa using sprayCoeff_reverse hU hF hz (neg_ne_zero.mpr hu)
      simp [g, negCLM, hz_eq.fderiv_eq]
    let evy : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.apply ℝ _ y
    have hdg : DifferentiableAt ℝ g y :=
      evy.differentiableAt.comp y (((contDiffOn_posFDeriv_sprayCoeff hU hF hx).contDiffAt
        (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp))
    have hcomp := (((by simpa [negCLM] using hdg : DifferentiableAt ℝ g (negCLM (-y))).hasFDerivAt
      |>.comp (-y) negCLM.hasFDerivAt).neg).fderiv
    change fderiv ℝ (fun u ↦ -g (negCLM u)) (-y) = _ at hcomp
    rw [heq.fderiv_eq, hcomp]; ext1 w; simp [negCLM, g]
  ext1 w
  rw [sprayRiemann_apply, sprayRiemann_apply, h1, h2, berwaldConn_reverse hU hF hx hy,
    sprayCoeff_reverse hU hF hx hy, nonlinearConn_reverse hU hF hx hy]
  simp

/-- Finsler Ricci curvature of the reverse metric: `Ric_{F⃖}(x, -y) = Ric_F(x, y)`. -/
theorem finslerRicci_reverse (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    finslerRicci (fun z v ↦ F z (-v)) x (-y) = finslerRicci F x y := by
  rw [finslerRicci_def, finslerRicci_def, sprayRiemann_reverse hU hF hx hy]

/-- Arbitrary-density distortion of the reverse metric: `τ_{F⃖, σ}(x, -y) = τ_{F, σ}(x, y)`. -/
theorem generalDistortion_reverse (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x)) (hy : y ≠ 0) :
    generalDistortion (fun z v ↦ F z (-v)) σ x (-y) = generalDistortion F σ x y := by
  rw [generalDistortion_def, generalDistortion_def, fundamentalMatrix_reverse hFx hy]

/-- Arbitrary-density $S$-curvature of the reverse metric:
`S_{F⃖, σ}(x, -y) = -S_{F, σ}(x, y)`. -/
theorem generalSCurvature_reverse (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (hy : y ≠ 0) :
    generalSCurvature (fun z v ↦ F z (-v)) σ x (-y) = -generalSCurvature F σ x y := by
  have hG : sprayCoeff (fun z v ↦ F z (-v)) x ((-1 : ℝ) • y) =
      (-1 : ℝ) ^ 2 • sprayCoeff F x y := by
    simpa only [neg_one_smul, neg_one_sq, one_smul] using sprayCoeff_reverse hU hF hx hy
  simpa only [generalSCurvature_def, neg_one_smul, mul_one, neg_one_mul] using
    sprayDeriv_scale hU (neg_ne_zero.mpr one_ne_zero) one_ne_zero
      (fun z hz v hv ↦ by
        simpa only [neg_one_smul, one_mul] using generalDistortion_reverse σ (hF.2 z hz) hv)
      hG hx hy

/-- Geodesic derivative `Ṡ_σ` of the reverse metric: `Ṡ_{F⃖, σ}(x, -y) = Ṡ_{F, σ}(x, y)`. -/
theorem generalDotSCurvature_reverse (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (hy : y ≠ 0) :
    generalDotSCurvature (fun z v ↦ F z (-v)) σ x (-y) = generalDotSCurvature F σ x y := by
  have hG : sprayCoeff (fun z v ↦ F z (-v)) x ((-1 : ℝ) • y) =
      (-1 : ℝ) ^ 2 • sprayCoeff F x y := by
    simpa only [neg_one_smul, neg_one_sq, one_smul] using sprayCoeff_reverse hU hF hx hy
  simpa only [generalDotSCurvature_def, neg_one_smul, mul_neg, mul_one, neg_neg, one_mul] using
    sprayDeriv_scale hU (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
      (fun z hz v hv ↦ by
        simpa only [neg_one_smul, neg_one_mul] using generalSCurvature_reverse hU hF σ hz hv)
      hG hx hy

/-- `euclideanWeightedRicciInfty` of the reverse metric:
`Ric_{∞, F⃖, σ}(x, -y) = Ric_{∞, F, σ}(x, y)`. -/
theorem euclideanWeightedRicciInfty_reverse (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (hy : y ≠ 0) :
    euclideanWeightedRicciInfty (fun z v ↦ F z (-v)) σ x (-y) =
      euclideanWeightedRicciInfty F σ x y := by
  rw [euclideanWeightedRicciInfty_def, euclideanWeightedRicciInfty_def,
    finslerRicci_reverse hU hF hx hy, generalDotSCurvature_reverse hU hF σ hx hy]

/-- `euclideanWeightedRicciN` of the reverse metric:
`Ric_{N, F⃖, σ}(x, -y) = Ric_{N, F, σ}(x, y)`. -/
theorem euclideanWeightedRicciN_reverse (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (hy : y ≠ 0) :
    euclideanWeightedRicciN (fun z v ↦ F z (-v)) σ N x (-y) =
      euclideanWeightedRicciN F σ N x y := by
  rw [euclideanWeightedRicciN_def, euclideanWeightedRicciN_def,
    finslerRicci_reverse hU hF hx hy, generalDotSCurvature_reverse hU hF σ hx hy,
    generalSCurvature_reverse hU hF σ hx hy, neg_sq]

end ReverseProps
end ReverseMetric

/-! ### 5. Minkowski Space Vanishing and Quadratic Riemannian Metric Specialization -/

section MinkowskiFlatness
variable {n : ℕ} (F₀ : EuclideanSpace ℝ (Fin n) → ℝ) (σ₀ : ℝ) (x y : EuclideanSpace ℝ (Fin n))

/-- On a spatially constant Minkowski space `fun _ y ↦ F₀ y`, the spray coefficients vanish. -/
theorem sprayCoeff_const : sprayCoeff (fun _ v ↦ F₀ v) x y = 0 := by
  have hpos : posDerivHalfSq (fun _ v ↦ F₀ v) x y = 0 := fderiv_const_apply _
  have hvel : fderiv ℝ (fun z ↦ velDerivHalfSq (fun _ v ↦ F₀ v) z y) x = 0 := fderiv_const_apply _
  ext i; simp [sprayCoeff_apply, sprayRHS_apply, hpos, hvel]

/-- On a spatially constant Minkowski space `fun _ y ↦ F₀ y`, `nonlinearConn` vanishes. -/
theorem nonlinearConn_const : nonlinearConn (fun _ v ↦ F₀ v) x y = 0 := by
  rw [nonlinearConn_def, show sprayCoeff (fun _ v ↦ F₀ v) x = fun _ ↦ 0 from
    funext (sprayCoeff_const F₀ x), fderiv_const_apply]

/-- On a spatially constant Minkowski space `fun _ y ↦ F₀ y`, `berwaldConn` vanishes. -/
theorem berwaldConn_const : berwaldConn (fun _ v ↦ F₀ v) x y = 0 := by
  rw [berwaldConn_def, show nonlinearConn (fun _ v ↦ F₀ v) x = fun _ ↦ 0 from
    funext (nonlinearConn_const F₀ x), fderiv_const_apply]

/-- On a spatially constant Minkowski space `fun _ y ↦ F₀ y`, `sprayRiemann` vanishes. -/
theorem sprayRiemann_const : sprayRiemann (fun _ v ↦ F₀ v) x y = 0 := by
  have h1 : (fun z ↦ sprayCoeff (fun _ v ↦ F₀ v) z y) = fun _ ↦ 0 :=
    funext fun z ↦ sprayCoeff_const F₀ z y
  have h2 : (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff (fun _ w ↦ F₀ w) z v) x y) = fun _ ↦ 0 := by
    ext1 v
    have hz : (fun z ↦ sprayCoeff (fun _ w ↦ F₀ w) z v) = fun _ ↦ 0 :=
      funext fun z ↦ sprayCoeff_const F₀ z v
    simp [hz]
  ext1 w; rw [sprayRiemann_apply, h1, h2]
  simp [berwaldConn_const, sprayCoeff_const, nonlinearConn_const]

/-- On a spatially constant Minkowski space `fun _ y ↦ F₀ y`, `finslerRicci` vanishes. -/
theorem finslerRicci_const : finslerRicci (fun _ v ↦ F₀ v) x y = 0 := by
  simp [finslerRicci_def, sprayRiemann_const]

/-- On a spatially constant Minkowski space with constant density `σ₀`, `generalSCurvature`
vanishes everywhere. -/
theorem generalSCurvature_const :
    generalSCurvature (fun _ v ↦ F₀ v) (fun _ ↦ σ₀) x y = 0 := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun v ↦ Real.log (Real.sqrt (fundamentalMatrix F₀ v).det / σ₀)
  have hunc : Function.uncurry (generalDistortion (fun _ v ↦ F₀ v) (fun _ ↦ σ₀)) =
      g ∘ ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := rfl
  rw [generalSCurvature_def, sprayCoeff_const]; simp only [smul_zero, hunc]
  by_cases hd : DifferentiableAt ℝ g y
  · rw [(hd.hasFDerivAt.comp (x, y) (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt).fderiv]; simp
  · have hnd : ¬ DifferentiableAt ℝ
        (g ∘ ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))) (x, y) := fun h ↦
      hd (h.comp y ((differentiableAt_const x).prodMk differentiableAt_id))
    rw [fderiv_zero_of_not_differentiableAt hnd, zero_apply]

/-- On a spatially constant Minkowski space with constant density `σ₀`, `generalDotSCurvature`
vanishes everywhere. -/
theorem generalDotSCurvature_const :
    generalDotSCurvature (fun _ v ↦ F₀ v) (fun _ ↦ σ₀) x y = 0 := by
  have heq : Function.uncurry (generalSCurvature (fun _ v ↦ F₀ v) (fun _ ↦ σ₀)) = fun _ ↦ 0 :=
    funext fun p ↦ generalSCurvature_const F₀ σ₀ p.1 p.2
  rw [generalDotSCurvature_def, heq, fderiv_const_apply, zero_apply]

end MinkowskiFlatness

section QuadraticRiemannian

/-- The **quadratic Finsler functional** `F_g(x, y) = √(g(x)(y, y))` induced by a field of
continuous bilinear forms `g : E → E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable def quadFinsler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x y : E) : ℝ :=
  Real.sqrt (g x y y)

/-- Definitional formula for `FinslerGeometry.quadFinsler`. -/
theorem quadFinsler_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) : quadFinsler g = fun x y ↦ Real.sqrt (g x y y) := by rfl

@[simp, grind =]
theorem quadFinsler_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x y : E) : quadFinsler g x y = Real.sqrt (g x y y) := by rfl

private lemma hasFDerivAt_half_symm_bilin {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] E →L[ℝ] G) (hA : ∀ u v, A u v = A v u) (y : E) :
    HasFDerivAt (fun v ↦ (1 / 2 : ℝ) • A v v) (A y) y := by
  refine ((A.hasFDerivAt.clm_apply (hasFDerivAt_id y)).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
  ext1 w
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    flip_apply, id_eq]
  rw [hA w y, ← two_smul ℝ (A y w), smul_smul]
  norm_num

section QuadGeneral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma halfSq_quad_eq {B : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v ≠ 0, 0 < B v v) (v : E) :
    halfSq (fun w ↦ Real.sqrt (B w w)) v = (1 / 2 : ℝ) • B v v := by
  have hnn : 0 ≤ B v v := by
    by_cases hv : v = 0
    · subst hv; simp
    · exact (hpos v hv).le
  rw [halfSq_apply, Real.sq_sqrt hnn, smul_eq_mul, one_div]

/-- For a symmetric positive-definite bilinear form `B`, `fundamentalTensor (v ↦ √(B v v)) y = B`.
-/
theorem fundamentalTensor_sqrt_bilin {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hsym : B.toBilinForm.IsSymm) (hpos : ∀ v ≠ 0, 0 < B v v) (y : E) :
    fundamentalTensor (fun v ↦ Real.sqrt (B v v)) y = B := by
  have hf1 : fderiv ℝ (halfSq (fun v ↦ Real.sqrt (B v v))) = B := by
    ext1 v; rw [funext (halfSq_quad_eq hpos)]
    exact (hasFDerivAt_half_symm_bilin B hsym.eq v).fderiv
  ext1 u; ext1 v; rw [fundamentalTensor_apply, hf1, B.fderiv]

/-- For a smooth symmetric positive-definite bilinear metric `g` on `U` and `x ∈ U`,
`fundamentalTensor (quadFinsler g x) y = g x`. -/
theorem fundamentalTensor_quadFinsler {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    (hg_pos : ∀ z ∈ U, (g z).toBilinForm.IsSymm ∧ ∀ v ≠ 0, 0 < g z v v)
    {x : E} (hx : x ∈ U) (y : E) :
    fundamentalTensor (quadFinsler g x) y = g x :=
  fundamentalTensor_sqrt_bilin (hg_pos x hx).1 (hg_pos x hx).2 y

/-- Every symmetric positive-definite continuous bilinear form induces a Minkowski norm
`y ↦ √(B y y)`. -/
theorem isMinkowskiNorm_sqrt_bilin {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hsym : B.toBilinForm.IsSymm) (hpos : ∀ v ≠ 0, 0 < B v v) :
    IsMinkowskiNorm (fun y ↦ Real.sqrt (B y y)) := by
  refine ⟨fun y ↦ Real.sqrt_nonneg _, by simp, fun y hy ↦ Real.sqrt_pos.mpr (hpos y hy),
    fun y _ t ht ↦ ?_, ?_, fun y _ w hw ↦ ?_⟩
  · dsimp only
    have hquad : B (t • y) (t • y) = (t * t) * B y y := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [hquad, Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self ht.le, Real.rpow_one,
      smul_eq_mul]
  · exact (((contDiffOn_const (c := B)).clm_apply contDiffOn_id).clm_apply contDiffOn_id).sqrt
      fun v hv ↦ (hpos v hv).ne'
  · rw [fundamentalTensor_sqrt_bilin hsym hpos y]; exact hpos w hw

/-- Smooth symmetric positive-definite bilinear metrics `g` on `U` induce smooth Finsler metrics
`quadFinsler g` on `U`. -/
theorem isSmoothFinslerMetricOn_quadFinsler {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    (hg : ContDiffOn ℝ ∞ g U)
    (hg_pos : ∀ z ∈ U, (g z).toBilinForm.IsSymm ∧ ∀ v ≠ 0, 0 < g z v v) :
    IsSmoothFinslerMetricOn (quadFinsler g) U := by
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hfst : Set.MapsTo Prod.fst S U := fun _ hp ↦ hp.1
  have hq : ContDiffOn ℝ ∞ (fun p : E × E ↦ g p.1 p.2 p.2) S :=
    ((hg.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd).clm_apply contDiffOn_snd
  exact ⟨hq.sqrt fun p hp ↦ ((hg_pos p.1 hp.1).2 p.2 hp.2).ne',
    fun x hx ↦ isMinkowskiNorm_sqrt_bilin (hg_pos x hx).1 (hg_pos x hx).2⟩

end QuadGeneral

section QuadEuclidean
variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))}

private lemma nondegenerate_of_posDef {B : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hpos : ∀ v ≠ 0, 0 < B v v) : B.toBilinForm.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]; ext v
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  refine ⟨fun hv ↦ by_contra fun hne ↦ (hpos v hne).ne' (DFunLike.congr_fun hv v),
    fun hv ↦ by subst hv; simp⟩

/-- **Geodesic Spray of a Quadratic Metric via Levi-Civita Christoffel Symbols.**
For a smooth symmetric positive-definite metric `g` on open `U ⊆ ℝⁿ` and `x ∈ U`,
`sprayCoeff (quadFinsler g) x y = (1 / 2) • Γ(x)(y, y)`. -/
theorem sprayCoeff_quadFinsler (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hg_pos : ∀ z ∈ U, (g z).toBilinForm.IsSymm ∧ ∀ v ≠ 0, 0 < g z v v)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y : EuclideanSpace ℝ (Fin n)) :
    sprayCoeff (quadFinsler g) x y =
      (1 / 2 : ℝ) • TauCeti.Manifold.christoffelSecondKind g x y y := by
  by_cases hy : y = 0
  · subst hy
    have hpos0 : posDerivHalfSq (quadFinsler g) x 0 = 0 := by
      have h0 : (fun z ↦ halfSq (quadFinsler g z) 0) = fun _ ↦ 0 := by ext z; simp [halfSq_apply]
      rw [posDerivHalfSq_def, h0, fderiv_const_apply]
    ext i; simp [sprayCoeff_apply, sprayRHS_apply, hpos0]
  · have hnd : (g x).toBilinForm.Nondegenerate := nondegenerate_of_posDef (hg_pos x hx).2
    have hFx : IsMinkowskiNorm (quadFinsler g x) :=
      isMinkowskiNorm_sqrt_bilin (hg_pos x hx).1 (hg_pos x hx).2
    have hgd : DifferentiableAt ℝ g x :=
      (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have htwo : (2 : ℝ) • sprayCoeff (quadFinsler g) x y =
        TauCeti.Manifold.christoffelSecondKind g x y y := by
      suffices hdiff : (2 : ℝ) • sprayCoeff (quadFinsler g) x y -
          TauCeti.Manifold.christoffelSecondKind g x y y = 0 from sub_eq_zero.mp hdiff
      by_contra hne
      have hpos_d := (hg_pos x hx).2 _ hne
      have hpair : ∀ w : EuclideanSpace ℝ (Fin n),
          g x ((2 : ℝ) • sprayCoeff (quadFinsler g) x y) w =
            g x (TauCeti.Manifold.christoffelSecondKind g x y y) w := fun w ↦ by
        have hlhs := fundamentalTensor_two_smul_sprayCoeff (F := quadFinsler g) hFx hy w
        rw [fundamentalTensor_quadFinsler hg_pos hx y] at hlhs
        have hvel_eq : (fun z ↦ velDerivHalfSq (quadFinsler g) z y) =ᶠ[𝓝 x] fun z ↦ g z y := by
          filter_upwards [hU.mem_nhds hx] with z hz
          rw [velDerivHalfSq_def, show quadFinsler g z = fun v ↦ Real.sqrt (g z v v) from rfl,
            funext (halfSq_quad_eq (hg_pos z hz).2),
            (hasFDerivAt_half_symm_bilin (g z) (hg_pos z hz).1.eq y).fderiv]
        have hpos_eq : (fun z ↦ halfSq (quadFinsler g z) y) =ᶠ[𝓝 x]
            fun z ↦ (1 / 2 : ℝ) * g z y y := by
          filter_upwards [hU.mem_nhds hx] with z hz
          rw [show quadFinsler g z = fun v ↦ Real.sqrt (g z v v) from rfl]
          simpa only [smul_eq_mul] using halfSq_quad_eq (hg_pos z hz).2 y
        have hfd_vel : fderiv ℝ (fun z ↦ g z y) x y w = fderiv ℝ g x y y w := by
          have h1 := (hgd.hasFDerivAt.clm_apply (hasFDerivAt_const y x)).fderiv
          change fderiv ℝ (fun z ↦ g z y) x = _ at h1; rw [h1]; simp
        have hfd_pos : fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * g z y y) x w =
            (1 / 2 : ℝ) * fderiv ℝ g x w y y := by
          have h2 := (((hgd.hasFDerivAt.clm_apply (hasFDerivAt_const y x)).clm_apply
            (hasFDerivAt_const y x)).const_mul (1 / 2 : ℝ)).fderiv
          change fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * g z y y) x = _ at h2; rw [h2]; simp
        rw [hlhs, sprayRHS_apply, hvel_eq.fderiv_eq, posDerivHalfSq_apply, hpos_eq.fderiv_eq,
          hfd_vel, hfd_pos, TauCeti.Manifold.apply_christoffelSecondKind hnd,
          TauCeti.Manifold.christoffelFirstKind_apply]
        ring
      set d := (2 : ℝ) • sprayCoeff (quadFinsler g) x y -
        TauCeti.Manifold.christoffelSecondKind g x y y
      have hd0 : g x d d = 0 := by simp only [d, map_sub, sub_apply, hpair]; ring
      exact hpos_d.ne' hd0
    calc sprayCoeff (quadFinsler g) x y
        = (1 / 2 : ℝ) • ((2 : ℝ) • sprayCoeff (quadFinsler g) x y) := by rw [smul_smul]; norm_num
      _ = (1 / 2 : ℝ) • TauCeti.Manifold.christoffelSecondKind g x y y := by rw [htwo]

/-- **Nonlinear Connection of a Quadratic Metric Equals the Levi-Civita Christoffel Map.** -/
theorem nonlinearConn_quadFinsler (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hg_pos : ∀ z ∈ U, (g z).toBilinForm.IsSymm ∧ ∀ v ≠ 0, 0 < g z v v)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y w : EuclideanSpace ℝ (Fin n)) :
    nonlinearConn (quadFinsler g) x y w = TauCeti.Manifold.christoffelSecondKind g x y w := by
  have hsym : ∀ᶠ z in 𝓝 x, (g z).toBilinForm.IsSymm := by
    filter_upwards [hU.mem_nhds hx] with z hz using (hg_pos z hz).1
  have hcomm := TauCeti.Manifold.christoffelSecondKind_comm hsym
  rw [nonlinearConn_apply, funext (sprayCoeff_quadFinsler hU hg hg_pos hx),
    (hasFDerivAt_half_symm_bilin (TauCeti.Manifold.christoffelSecondKind g x) hcomm y).fderiv]

/-- **Berwald Connection of a Quadratic Metric Equals the Levi-Civita Christoffel Map.** -/
theorem berwaldConn_quadFinsler (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hg_pos : ∀ z ∈ U, (g z).toBilinForm.IsSymm ∧ ∀ v ≠ 0, 0 < g z v v)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y u v : EuclideanSpace ℝ (Fin n)) :
    berwaldConn (quadFinsler g) x y u v = TauCeti.Manifold.christoffelSecondKind g x u v := by
  have hN : nonlinearConn (quadFinsler g) x = TauCeti.Manifold.christoffelSecondKind g x := by
    ext1 a; ext1 b; exact nonlinearConn_quadFinsler hU hg hg_pos hx a b
  rw [berwaldConn_apply, hN, (TauCeti.Manifold.christoffelSecondKind g x).fderiv]

/-- **Spray Riemann Curvature of a Quadratic Metric Matches the Levi-Civita Curvature Tensor.**
For a smooth symmetric positive-definite metric `g` on open `U ⊆ ℝⁿ` and `x ∈ U`, `sprayRiemann`
reproduces `dΓ(w)(y, y) - dΓ(y)(y, w) + Γ(Γ(y, y), w) - Γ(Γ(y, w), y)`. -/
theorem sprayRiemann_quadFinsler (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hg_pos : ∀ z ∈ U, (g z).toBilinForm.IsSymm ∧ ∀ v ≠ 0, 0 < g z v v)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y w : EuclideanSpace ℝ (Fin n)) :
    sprayRiemann (quadFinsler g) x y w =
      fderiv ℝ (TauCeti.Manifold.christoffelSecondKind g) x w y y -
        fderiv ℝ (TauCeti.Manifold.christoffelSecondKind g) x y y w +
        TauCeti.Manifold.christoffelSecondKind g x
          (TauCeti.Manifold.christoffelSecondKind g x y y) w -
        TauCeti.Manifold.christoffelSecondKind g x
          (TauCeti.Manifold.christoffelSecondKind g x y w) y := by
  let Γ := TauCeti.Manifold.christoffelSecondKind g
  have hnd : ∀ z ∈ U, (g z).toBilinForm.Nondegenerate := fun z hz ↦
    nondegenerate_of_posDef (hg_pos z hz).2
  have hΓ_cd : ContDiffOn ℝ ∞ Γ U :=
    TauCeti.Manifold.contDiffOn_christoffelSecondKind hU hg (by simp) hnd
  have hΓ_diff : DifferentiableAt ℝ Γ x :=
    (hΓ_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hΓ_symm : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a := fun z hz a b ↦
    TauCeti.Manifold.christoffelSecondKind_comm
      (by filter_upwards [hU.mem_nhds hz] with z' hz' using (hg_pos z' hz').1) a b
  have hfd_Γ_apply : ∀ u a b,
      fderiv ℝ (fun z ↦ (1 / 2 : ℝ) • Γ z a b) x u = (1 / 2 : ℝ) • fderiv ℝ Γ x u a b := by
    intro u a b
    have h1 := (((hΓ_diff.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply
      (hasFDerivAt_const b x)).const_smul (1 / 2 : ℝ)).fderiv
    change fderiv ℝ (fun z ↦ (1 / 2 : ℝ) • Γ z a b) x = _ at h1; rw [h1]; simp
  have h1 : (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff (quadFinsler g) z y) x w =
      fderiv ℝ Γ x w y y := by
    have heq : (fun z ↦ sprayCoeff (quadFinsler g) z y) =ᶠ[𝓝 x]
        fun z ↦ (1 / 2 : ℝ) • Γ z y y := by
      filter_upwards [hU.mem_nhds hx] with z hz using sprayCoeff_quadFinsler hU hg hg_pos hz y
    rw [heq.fderiv_eq, hfd_Γ_apply, smul_smul]; norm_num
  have h2 : fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff (quadFinsler g) z v) x y) y w =
      fderiv ℝ Γ x y y w := by
    have hfun : (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff (quadFinsler g) z v) x y) =
        fun v ↦ (1 / 2 : ℝ) • (fderiv ℝ Γ x y) v v := by
      ext1 v
      have heq : (fun z ↦ sprayCoeff (quadFinsler g) z v) =ᶠ[𝓝 x]
          fun z ↦ (1 / 2 : ℝ) • Γ z v v := by
        filter_upwards [hU.mem_nhds hx] with z hz using sprayCoeff_quadFinsler hU hg hg_pos hz v
      rw [heq.fderiv_eq, hfd_Γ_apply]
    have hdΓ_sym : ∀ a b, fderiv ℝ Γ x y a b = fderiv ℝ Γ x y b a := fun a b ↦ by
      have ha : fderiv ℝ (fun z ↦ Γ z a b) x y = fderiv ℝ Γ x y a b := by
        have h := ((hΓ_diff.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply
          (hasFDerivAt_const b x)).fderiv
        change fderiv ℝ (fun z ↦ Γ z a b) x = _ at h; rw [h]; simp
      have hb : fderiv ℝ (fun z ↦ Γ z b a) x y = fderiv ℝ Γ x y b a := by
        have h := ((hΓ_diff.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
          (hasFDerivAt_const a x)).fderiv
        change fderiv ℝ (fun z ↦ Γ z b a) x = _ at h; rw [h]; simp
      have hab : (fun z ↦ Γ z a b) =ᶠ[𝓝 x] fun z ↦ Γ z b a := by
        filter_upwards [hU.mem_nhds hx] with z hz using hΓ_symm z hz a b
      rw [← ha, ← hb, hab.fderiv_eq]
    rw [hfun, (hasFDerivAt_half_symm_bilin (fderiv ℝ Γ x y) hdΓ_sym y).fderiv]
  have h3 : (2 : ℝ) • berwaldConn (quadFinsler g) x y (sprayCoeff (quadFinsler g) x y) w =
      Γ x (Γ x y y) w := by
    rw [berwaldConn_quadFinsler hU hg hg_pos hx, sprayCoeff_quadFinsler hU hg hg_pos hx,
      map_smul, smul_apply, smul_smul]; norm_num; rfl
  have h4 : nonlinearConn (quadFinsler g) x y (nonlinearConn (quadFinsler g) x y w) =
      Γ x (Γ x y w) y := by
    rw [nonlinearConn_quadFinsler hU hg hg_pos hx, nonlinearConn_quadFinsler hU hg hg_pos hx,
      hΓ_symm x hx y (Γ x y w)]
  rw [sprayRiemann_apply, h1, h2, h3, h4]

/-- With respect to a constant multiple `c > 0` of the Riemannian volume density `√det(g_{ij})`,
`generalDistortion` of `quadFinsler g` equals `-log c`. -/
theorem generalDistortion_quadFinsler
    (hg_pos : ∀ z ∈ U, (g z).toBilinForm.IsSymm ∧ ∀ v ≠ 0, 0 < g z v v)
    {c : ℝ} (hc : 0 < c) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    generalDistortion (quadFinsler g)
      (fun z ↦ c * Real.sqrt
        (Matrix.of fun i j ↦ g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det)
      x y = -Real.log c := by
  have hFx : IsMinkowskiNorm (quadFinsler g x) :=
    isMinkowskiNorm_sqrt_bilin (hg_pos x hx).1 (hg_pos x hx).2
  have hmat : fundamentalMatrix (quadFinsler g x) y =
      Matrix.of fun i j ↦ g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    ext i j
    rw [fundamentalMatrix_apply, fundamentalTensor_quadFinsler hg_pos hx y, Matrix.of_apply]
  have hdet_pos : 0 < Real.sqrt (fundamentalMatrix (quadFinsler g x) y).det :=
    Real.sqrt_pos.mpr (hFx.fundamentalMatrix_posDef hy).det_pos
  rw [generalDistortion_def, ← hmat, mul_comm c _, ← div_div, div_self hdet_pos.ne',
    Real.log_div one_ne_zero hc.ne', Real.log_one, zero_sub]

/-- With respect to `c * √det(g_{ij})` (`c > 0`), `generalSCurvature` of `quadFinsler g` vanishes
on `U × {0}ᶜ`. -/
theorem generalSCurvature_quadFinsler (hU : IsOpen U)
    (hg_pos : ∀ z ∈ U, (g z).toBilinForm.IsSymm ∧ ∀ v ≠ 0, 0 < g z v v)
    {c : ℝ} (hc : 0 < c) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    generalSCurvature (quadFinsler g)
      (fun z ↦ c * Real.sqrt
        (Matrix.of fun i j ↦ g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det)
      x y = 0 := by
  let σ := fun z ↦ c * Real.sqrt
    (Matrix.of fun i j ↦ g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det
  have heq : Function.uncurry (generalDistortion (quadFinsler g) σ) =ᶠ[𝓝 (x, y)]
      fun _ ↦ -Real.log c := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds
      (show (x, y) ∈ U ×ˢ ({(0 : _)}ᶜ : Set _) from ⟨hx, hy⟩)] with p hp
    exact generalDistortion_quadFinsler hg_pos hc hp.1 hp.2
  rw [generalSCurvature_def, heq.fderiv_eq, fderiv_const_apply, zero_apply]

/-- With respect to `c * √det(g_{ij})` (`c > 0`), `generalDotSCurvature` of `quadFinsler g`
vanishes on `U × {0}ᶜ`. -/
theorem generalDotSCurvature_quadFinsler (hU : IsOpen U)
    (hg_pos : ∀ z ∈ U, (g z).toBilinForm.IsSymm ∧ ∀ v ≠ 0, 0 < g z v v)
    {c : ℝ} (hc : 0 < c) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    generalDotSCurvature (quadFinsler g)
      (fun z ↦ c * Real.sqrt
        (Matrix.of fun i j ↦ g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det)
      x y = 0 := by
  let σ := fun z ↦ c * Real.sqrt
    (Matrix.of fun i j ↦ g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det
  have heq : Function.uncurry (generalSCurvature (quadFinsler g) σ) =ᶠ[𝓝 (x, y)] fun _ ↦ 0 := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds
      (show (x, y) ∈ U ×ˢ ({(0 : _)}ᶜ : Set _) from ⟨hx, hy⟩)] with p hp
    exact generalSCurvature_quadFinsler hU hg_pos hc hp.1 hp.2
  rw [generalDotSCurvature_def, heq.fderiv_eq, fderiv_const_apply, zero_apply]

end QuadEuclidean
end QuadraticRiemannian

end FinslerGeometry
