module

public import PaperLib.Geometry.Finsler.SCurvature

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Finsler Riemann, Ricci, and Flag Curvature

Finsler Riemann curvature endomorphism (`riemannCurvature`), Ricci and flag curvatures
(`ricciCurvature`, `flagCurvature`), scalar and constant flag curvature (`IsScalarFlagCurvatureOn`,
`IsConstantFlagCurvatureOn`), constant sectional curvature for Riemannian metrics
(`IsConstantSectionalCurvatureRiemannianOn`), joint smoothness of the spray and nonlinear
connection, smooth curvature symmetries including dimension-two scalar reduction, and Euclidean
witnesses.

## Main declarations

- **Joint spray calculus**: `IsSmoothFinslerMetricOn.contDiffOn_uncurry_sprayCoeff`,
  `IsSmoothFinslerMetricOn.contDiffOn_uncurry_nonlinearConn`.
- **Riemann, Ricci, and flag curvature**: `riemannCurvature`, `riemannCurvature_coord`,
  `IsSmoothFinslerMetricOn.isPosHomogeneousOn_riemannCurvature`, `ricciCurvature`,
  `ricciCurvature_eq_sum`, `flagCurvature`, `flagCurvature_denom_eq_angularTensor`,
  `flagCurvature_denom_pos`, `IsScalarFlagCurvatureOn`, `IsConstantFlagCurvatureOn`,
  `IsConstantSectionalCurvatureRiemannianOn`, `IsScalarFlagCurvatureOn.flagCurvature_eq`,
  `IsScalarFlagCurvatureOn.ricciCurvature_eq`, `IsScalarFlagCurvatureOn.coord_eq`.
- **Smooth identities & dimension two**: `riemannCurvature_apply_self`,
  `fundamentalTensor_riemannCurvature_self`, `isScalarFlagCurvatureOn_of_dim_two`,
  `flagCurvature_eq_ricciCurvature_div_sq`.
- **Witnesses**: `riemannCurvature_euclidean`, `ricciCurvature_euclidean`,
  `flagCurvature_euclidean`, `isConstantFlagCurvatureOn_euclidean`,
  `isConstantSectionalCurvatureRiemannianOn_one`.

## References

* Ashok Kumar, Hemangi Madhusudan Shah, Bankteshwar Tiwari, *The Funk-Finsler Structure in the
  Constant Curvature Spaces*, arXiv:2502.16149 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter Set Matrix
open PaperLib
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry

/-! ### 1. Smoothness of the Joint Spray Calculus -/

section SmoothSprayCalculus

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev basisVec (i : Fin n) : Euc n := EuclideanSpace.single i (1 : ℝ)

private noncomputable def matrixOfCLM (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

private noncomputable abbrev toLpCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] Euc n :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.toContinuousLinearMap

private lemma basisVec_apply (i j : Fin n) : basisVec i j = if j = i then (1 : ℝ) else 0 := by
  simp [basisVec, EuclideanSpace.single]

private lemma eq_sum_basisVec (v : Euc n) : v = ∑ i : Fin n, v i • basisVec i := by
  ext k; simp [basisVec, EuclideanSpace.single, Pi.single_apply]

private lemma fderiv_congr_nhds {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : E → G} {f' : E →L[ℝ] G} {s : Set E} {x : E}
    (hs : s ∈ 𝓝 x) (hg : HasFDerivAt g f' x) (heq : ∀ z ∈ s, f z = g z) : fderiv ℝ f x = f' :=
  (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hs heq)).trans hg.fderiv

private lemma fderiv_eval {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → G →L[ℝ] H} {x : E} (hf : DifferentiableAt ℝ f x) (u : G) (v : E) :
    fderiv ℝ (fun z ↦ f z u) x v = fderiv ℝ f x v u :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ H u).hasFDerivAt.comp x hf.hasFDerivAt).fderiv v

private lemma fderiv_clm_apply_val {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → G →L[ℝ] H} {g : E → G} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun z ↦ f z (g z)) x v = f x (fderiv ℝ g x v) + fderiv ℝ f x v (g x) := by
  simpa [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using
    DFunLike.congr_fun (hf.hasFDerivAt.clm_apply hg.hasFDerivAt).fderiv v

private lemma fderiv_eq_sum_partialDeriv {g : Euc n → ℝ} {x v : Euc n} :
    fderiv ℝ g x v = ∑ j : Fin n, v j * partialDeriv g x j := by
  conv_lhs => arg 2; rw [eq_sum_basisVec v]
  simp only [map_sum, map_smul, smul_eq_mul, partialDeriv_apply, basisVec]

private lemma fderiv_clm_coord {T : Euc n → Euc n →L[ℝ] Euc n} {x : Euc n}
    (hT : DifferentiableAt ℝ T x) (v u : Euc n) (i : Fin n) :
    fderiv ℝ T x u v i = fderiv ℝ (fun z ↦ T z v i) x u :=
  (DFunLike.congr_fun (((EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ (Euc n) v)).hasFDerivAt.comp x hT.hasFDerivAt).fderiv u).symm

private lemma hasFDerivAt_pair_left {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun z ↦ g (z, y)) ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
  hg.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma hasFDerivAt_pair_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun w ↦ g (x, w)) ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inr ℝ E E)) y :=
  hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma fderiv_mixed_pair {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : ContDiffAt ℝ 2 g (x, y)) (u v : E) :
    fderiv ℝ (fun y' ↦ fderiv ℝ g (x, y') (u, 0)) y v =
      fderiv ℝ (fun z ↦ fderiv ℝ g (z, y) (0, v)) x u := by
  have hd := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let e₁ := ContinuousLinearMap.apply ℝ G (u, (0 : E))
  let e₂ := ContinuousLinearMap.apply ℝ G ((0 : E), v)
  have h1 :=
    DFunLike.congr_fun (hasFDerivAt_pair_right (e₁.differentiableAt.comp (x, y) hd)).fderiv v
  have h2 :=
    DFunLike.congr_fun (hasFDerivAt_pair_left (e₂.differentiableAt.comp (x, y) hd)).fderiv u
  rw [(e₁.hasFDerivAt.comp (x, y) hd.hasFDerivAt).fderiv] at h1
  rw [(e₂.hasFDerivAt.comp (x, y) hd.hasFDerivAt).fderiv] at h2
  exact h1.trans (((hg.isSymmSndFDerivAt (by simp)).eq (0, v) (u, 0)).trans h2.symm)

private lemma contDiffOn_pair_deriv_left {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set (E × E)} (hS : IsOpen S) {g : E × E → G}
    (hg : ContDiffOn ℝ ∞ g S) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ fderiv ℝ (fun z ↦ g (z, p.2)) p.1) S :=
  (((ContinuousLinearMap.compL ℝ E (E × E) G).flip (ContinuousLinearMap.inl ℝ E E)).contDiff
    |>.comp_contDiffOn (hg.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦
    (hasFDerivAt_pair_left ((hg.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv

private lemma contDiffOn_pair_deriv_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set (E × E)} (hS : IsOpen S) {g : E × E → G}
    (hg : ContDiffOn ℝ ∞ g S) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ fderiv ℝ (fun w ↦ g (p.1, w)) p.2) S :=
  (((ContinuousLinearMap.compL ℝ E (E × E) G).flip (ContinuousLinearMap.inr ℝ E E)).contDiff
    |>.comp_contDiffOn (hg.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦
    (hasFDerivAt_pair_right ((hg.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv

private lemma diffAt_pair_left {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} (hU : IsOpen U) {g : E → E → G}
    (hg : ContDiffOn ℝ ∞ (fun p : E × E ↦ g p.1 p.2) (U ×ˢ ({(0 : E)}ᶜ : Set E)))
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) : DifferentiableAt ℝ (fun z ↦ g z y) x :=
  ((hg.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ ⟨hz, hy⟩).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)

private lemma diffAt_pair_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} {g : E → E → G}
    (hg : ContDiffOn ℝ ∞ (fun p : E × E ↦ g p.1 p.2) (U ×ˢ ({(0 : E)}ᶜ : Set E)))
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) : DifferentiableAt ℝ (g x) y :=
  ((hg.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hw ↦ ⟨hx, hw⟩).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)

private lemma contDiffOn_matrix_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) : ContDiffOn ℝ ∞ A s := by
  rw [show A = matrixOfCLM n ∘ fun x i j ↦ A x i j from by ext x i j; rfl]
  exact (matrixOfCLM n).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr (hA i))

private lemma contDiffOn_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) (hdet : ∀ x ∈ s, (A x).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x)⁻¹) s := by
  have hd := (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
    (contDiffOn_matrix_of hA)
  refine contDiffOn_matrix_of fun i j ↦ ?_
  rw [show (fun x ↦ (A x)⁻¹ i j) = fun x ↦
      (A x).det⁻¹ * ((A x).updateRow j (Pi.single i (1 : ℝ))).det from funext fun x ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]]
  refine (hd.inv hdet).mul ((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
    (contDiffOn_matrix_of fun a b ↦ ?_))
  by_cases ha : a = j
  · subst ha; simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne ha] using hA a b

private lemma contDiffOn_uncurry_halfSq {F : Euc n → Euc n → ℝ} {U : Set (Euc n)}
    (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ halfSq (F p.1) p.2) (U ×ˢ ({0}ᶜ : Set _)) :=
  contDiffOn_const.mul (hF.1.pow 2)

private lemma contDiffOn_uncurry_velDerivHalfSq {F : Euc n → Euc n → ℝ} {U : Set (Euc n)}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ velDerivHalfSq F p.1 p.2) (U ×ˢ ({0}ᶜ : Set _)) :=
  contDiffOn_pair_deriv_right (hU.prod isOpen_compl_singleton) (contDiffOn_uncurry_halfSq hF)

private lemma contDiffOn_uncurry_posDerivHalfSq {F : Euc n → Euc n → ℝ} {U : Set (Euc n)}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ posDerivHalfSq F p.1 p.2) (U ×ˢ ({0}ᶜ : Set _)) :=
  contDiffOn_pair_deriv_left (hU.prod isOpen_compl_singleton) (contDiffOn_uncurry_halfSq hF)

/-- Joint `C^∞` smoothness of `Function.uncurry (sprayCoeff F)` on `U ×ˢ {0}ᶜ` for any smooth
Finsler metric `F` on an open set `U`. -/
theorem IsSmoothFinslerMetricOn.contDiffOn_uncurry_sprayCoeff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (Function.uncurry (sprayCoeff F))
      (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  have hS := hU.prod (isOpen_compl_singleton (x := (0 : Euc n)))
  have hV := contDiffOn_uncurry_velDerivHalfSq hU hF
  have hginv := contDiffOn_matrix_inv (A := fun p : Euc n × Euc n ↦ fundamentalMatrix (F p.1) p.2)
    (fun i j ↦ (((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).comp
      (ContinuousLinearMap.apply ℝ (Euc n →L[ℝ] ℝ) (basisVec i))).contDiff.comp_contDiffOn
      (contDiffOn_pair_deriv_right hS hV)).congr fun p _ ↦ rfl)
    fun p hp ↦ ((hF.2 p.1 hp.1).fundamentalMatrix_posDef hp.2).det_pos.ne'
  have hrhs : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ sprayRHS F p.1 p.2) (U ×ˢ ({0}ᶜ : Set _)) :=
    ((contDiffOn_pair_deriv_left hS hV).clm_apply contDiffOn_snd).sub
      (contDiffOn_uncurry_posDerivHalfSq hU hF)
  have hvec : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ fun i : Fin n ↦
      ∑ j : Fin n, (fundamentalMatrix (F p.1) p.2)⁻¹ i j * sprayRHS F p.1 p.2 (basisVec j))
      (U ×ˢ ({0}ᶜ : Set _)) := by
    refine contDiffOn_pi.mpr fun i ↦ ContDiffOn.sum fun j _ ↦ ?_
    let evM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (evM.contDiff.comp_contDiffOn hginv).mul
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).contDiff.comp_contDiffOn hrhs)
  refine ((contDiffOn_const (c := (1 / 2 : ℝ))).smul
    ((toLpCLM n).contDiff.comp_contDiffOn hvec)).congr fun p _ ↦ ?_
  ext i; change sprayCoeff F p.1 p.2 i = _; simp [sprayCoeff_apply, toLpCLM, basisVec]

/-- Joint `C^∞` smoothness of `Function.uncurry (nonlinearConn F)` on `U ×ˢ {0}ᶜ` for any
smooth Finsler metric `F` on an open set `U`. -/
theorem IsSmoothFinslerMetricOn.contDiffOn_uncurry_nonlinearConn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (Function.uncurry (nonlinearConn F))
      (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) :=
  contDiffOn_pair_deriv_right (hU.prod isOpen_compl_singleton)
    (hF.contDiffOn_uncurry_sprayCoeff hU)

end SmoothSprayCalculus

/-! ### 2. Riemann Curvature, Ricci Curvature, and Flag Curvature -/

section CurvatureDefs

variable {n : ℕ}

/-- The coordinate-free Finsler Riemann curvature endomorphism `R_ξ(u)` of `F` at `(x, ξ)`:
`R_ξ = 2 D_x(G(·, ξ)) - D_x(N(·, ξ))(ξ) + 2 Γ(x, ξ)(G(x, ξ)) - N(x, ξ) ∘ N(x, ξ)`. -/
@[expose] noncomputable def riemannCurvature
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F z ξ) x - fderiv ℝ (fun z ↦ nonlinearConn F z ξ) x ξ +
    (2 : ℝ) • berwaldConn F x ξ (sprayCoeff F x ξ) -
    (nonlinearConn F x ξ).comp (nonlinearConn F x ξ)

/-- Definitional formula for `FinslerGeometry.riemannCurvature`. -/
theorem riemannCurvature_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) : riemannCurvature F x ξ =
      (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F z ξ) x - fderiv ℝ (fun z ↦ nonlinearConn F z ξ) x ξ +
        (2 : ℝ) • berwaldConn F x ξ (sprayCoeff F x ξ) -
        (nonlinearConn F x ξ).comp (nonlinearConn F x ξ) := rfl

/-- Evaluation of `FinslerGeometry.riemannCurvature` on a direction vector `u`. -/
@[simp, grind =] theorem riemannCurvature_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ u : EuclideanSpace ℝ (Fin n)) : riemannCurvature F x ξ u =
      (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F z ξ) x u -
        fderiv ℝ (fun z ↦ nonlinearConn F z ξ) x ξ u +
        (2 : ℝ) • berwaldConn F x ξ (sprayCoeff F x ξ) u -
        nonlinearConn F x ξ (nonlinearConn F x ξ u) := rfl

/-- Coordinate expansion of `riemannCurvature F x ξ`:
`R^i_k = 2 ∂G^i/∂x^k - ξ^j ∂²G^i/(∂x^j ∂ξ^k) + 2 G^j ∂²G^i/(∂ξ^j ∂ξ^k) - (∂G^i/∂ξ^j)(∂G^j/∂ξ^k)`. -/
theorem riemannCurvature_coord {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hξ : ξ ≠ 0) (i k : Fin n) :
    riemannCurvature F x ξ (EuclideanSpace.single k 1) i =
      2 * partialDeriv (fun z ↦ sprayCoeff F z ξ i) x k -
        ∑ j : Fin n, ξ j *
          partialDeriv (fun z ↦ partialDeriv (fun w ↦ sprayCoeff F z w i) ξ k) x j +
        2 * ∑ j : Fin n, sprayCoeff F x ξ j *
          partialDeriv (fun w ↦ partialDeriv (fun v ↦ sprayCoeff F x v i) w k) ξ j -
        ∑ j : Fin n, partialDeriv (fun w ↦ sprayCoeff F x w i) ξ j *
          partialDeriv (fun w ↦ sprayCoeff F x w j) ξ k := by
  have hG_d := diffAt_pair_left hU (hF.contDiffOn_uncurry_sprayCoeff hU) hx hξ
  have hN_d := diffAt_pair_left hU (hF.contDiffOn_uncurry_nonlinearConn hU) hx hξ
  have hB_d := ((hF.contDiffOn_nonlinearConn hU hx).contDiffAt
    (isOpen_compl_singleton.mem_nhds hξ)).differentiableAt (by simp)
  have hpN : ∀ {z}, z ∈ U → ∀ {w}, w ≠ 0 → ∀ a b : Fin n,
      nonlinearConn F z w (basisVec b) a = partialDeriv (fun v ↦ sprayCoeff F z v a) w b :=
    fun {z} hz {w} hw a b ↦ by
      have hzd := ((hF.contDiffOn_sprayCoeff hU hz).contDiffAt
        (isOpen_compl_singleton.mem_nhds hw)).differentiableAt (by simp)
      rw [partialDeriv_apply]; exact (DFunLike.congr_fun
        ((EuclideanSpace.proj a).hasFDerivAt.comp w hzd.hasFDerivAt).fderiv (basisVec b)).symm
  have ht1 : fderiv ℝ (fun z ↦ sprayCoeff F z ξ) x (basisVec k) i =
      partialDeriv (fun z ↦ sprayCoeff F z ξ i) x k := by
    rw [partialDeriv_apply]; exact (DFunLike.congr_fun
      ((EuclideanSpace.proj i).hasFDerivAt.comp x hG_d.hasFDerivAt).fderiv (basisVec k)).symm
  have ht2 : fderiv ℝ (fun z ↦ nonlinearConn F z ξ) x ξ (basisVec k) i = ∑ j : Fin n,
      ξ j * partialDeriv (fun z ↦ partialDeriv (fun w ↦ sprayCoeff F z w i) ξ k) x j := by
    have hev : (fun z ↦ nonlinearConn F z ξ (basisVec k) i) =ᶠ[𝓝 x]
        fun z ↦ partialDeriv (fun v ↦ sprayCoeff F z v i) ξ k :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ hpN hz hξ i k
    rw [fderiv_clm_coord hN_d (basisVec k) ξ i, hev.fderiv_eq, fderiv_eq_sum_partialDeriv]
  have ht3 : berwaldConn F x ξ (sprayCoeff F x ξ) (basisVec k) i = ∑ j : Fin n,
      sprayCoeff F x ξ j *
        partialDeriv (fun w ↦ partialDeriv (fun v ↦ sprayCoeff F x v i) w k) ξ j := by
    have hev : (fun w ↦ nonlinearConn F x w (basisVec k) i) =ᶠ[𝓝 ξ]
        fun w ↦ partialDeriv (fun v ↦ sprayCoeff F x v i) w k :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ) fun w hw ↦ hpN hx hw i k
    rw [berwaldConn_apply, fderiv_clm_coord hB_d (basisVec k) (sprayCoeff F x ξ) i,
      hev.fderiv_eq, fderiv_eq_sum_partialDeriv]
  have ht4 : nonlinearConn F x ξ (nonlinearConn F x ξ (basisVec k)) i = ∑ j : Fin n,
      partialDeriv (fun w ↦ sprayCoeff F x w i) ξ j *
        partialDeriv (fun w ↦ sprayCoeff F x w j) ξ k := by
    conv_lhs => rw [eq_sum_basisVec (nonlinearConn F x ξ (basisVec k))]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hpN hx hξ i j, hpN hx hξ j k, mul_comm]
  rw [riemannCurvature_apply]
  change (2 : ℝ) * fderiv ℝ (fun z ↦ sprayCoeff F z ξ) x (basisVec k) i -
    fderiv ℝ (fun z ↦ nonlinearConn F z ξ) x ξ (basisVec k) i +
    (2 : ℝ) * berwaldConn F x ξ (sprayCoeff F x ξ) (basisVec k) i -
    nonlinearConn F x ξ (nonlinearConn F x ξ (basisVec k)) i = _
  rw [ht1, ht2, ht3, ht4]

/-- Positive `2`-homogeneity of `riemannCurvature F x` in the velocity argument on `{0}ᶜ`. -/
theorem IsSmoothFinslerMetricOn.isPosHomogeneousOn_riemannCurvature
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    LorentzFinsler.IsPosHomogeneousOn 2 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (riemannCurvature F x) := by
  intro ξ hξ t ht
  have hG : sprayCoeff F x (t • ξ) = t ^ 2 • sprayCoeff F x ξ := by
    simpa only [Real.rpow_two] using hF.isPosHomogeneousOn_sprayCoeff hU hx hξ ht
  have hN : nonlinearConn F x (t • ξ) = t • nonlinearConn F x ξ := by
    simpa only [Real.rpow_one] using hF.isPosHomogeneousOn_nonlinearConn hU hx hξ ht
  have hB : berwaldConn F x (t • ξ) = berwaldConn F x ξ := by
    simpa only [Real.rpow_zero, one_smul] using hF.isPosHomogeneousOn_berwaldConn hU hx hξ ht
  have ht1 : fderiv ℝ (fun z ↦ sprayCoeff F z (t • ξ)) x =
      t ^ 2 • fderiv ℝ (fun z ↦ sprayCoeff F z ξ) x :=
    fderiv_congr_nhds (g := fun z ↦ t ^ 2 • sprayCoeff F z ξ) (hU.mem_nhds hx)
      ((diffAt_pair_left hU (hF.contDiffOn_uncurry_sprayCoeff hU) hx hξ).hasFDerivAt.const_smul
        (t ^ 2))
      fun z hz ↦ by simpa only [Real.rpow_two] using hF.isPosHomogeneousOn_sprayCoeff hU hz hξ ht
  have ht2 : fderiv ℝ (fun z ↦ nonlinearConn F z (t • ξ)) x (t • ξ) =
      t ^ 2 • fderiv ℝ (fun z ↦ nonlinearConn F z ξ) x ξ := by
    rw [fderiv_congr_nhds (g := fun z ↦ t • nonlinearConn F z ξ) (hU.mem_nhds hx)
      ((diffAt_pair_left hU (hF.contDiffOn_uncurry_nonlinearConn hU) hx hξ).hasFDerivAt.const_smul
        t) fun z hz ↦ by
        simpa only [Real.rpow_one] using hF.isPosHomogeneousOn_nonlinearConn hU hz hξ ht,
      smul_apply, map_smul, smul_smul, sq]
  ext u i
  rw [Real.rpow_two, smul_apply, riemannCurvature_apply, riemannCurvature_apply, ht1, ht2, hB, hG,
    hN]
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_apply, map_smul, smul_eq_mul]
  ring

/-- The Finsler Ricci curvature `Ric(x, ξ) = tr(R_ξ)` as the trace of `riemannCurvature F x ξ`. -/
@[expose] noncomputable def ricciCurvature
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (riemannCurvature F x ξ).toLinearMap

/-- Definitional formula for `FinslerGeometry.ricciCurvature`. -/
theorem ricciCurvature_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) : ricciCurvature F x ξ =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (riemannCurvature F x ξ).toLinearMap := rfl

/-- Evaluation formula for `FinslerGeometry.ricciCurvature`. -/
@[simp, grind =] theorem ricciCurvature_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) : ricciCurvature F x ξ =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (riemannCurvature F x ξ).toLinearMap := rfl

/-- Coordinate trace expansion `Ric(x, ξ) = ∑ i, R_ξ(e_i)^i` of `ricciCurvature`. -/
theorem ricciCurvature_eq_sum (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) :
    ricciCurvature F x ξ = ∑ i : Fin n, riemannCurvature F x ξ (EuclideanSpace.single i 1) i := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  rw [ricciCurvature_def, LinearMap.trace_eq_matrix_trace ℝ B.toBasis
    (riemannCurvature F x ξ).toLinearMap]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [LinearMap.toMatrix_apply, B.coe_toBasis, B.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]; rfl

/-- The Finsler flag curvature `K(x, ξ, u) = g_ξ(R_ξ(u), u) / (g_ξ(ξ, ξ) g_ξ(u, u) - g_ξ(ξ, u)²)`
for flagpole `ξ` and transverse vector `u`. -/
@[expose] noncomputable def flagCurvature
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fundamentalTensor (F x) ξ (riemannCurvature F x ξ u) u /
    (fundamentalTensor (F x) ξ ξ ξ * fundamentalTensor (F x) ξ u u -
      fundamentalTensor (F x) ξ ξ u ^ 2)

/-- Definitional formula for `FinslerGeometry.flagCurvature`. -/
theorem flagCurvature_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ u : EuclideanSpace ℝ (Fin n)) : flagCurvature F x ξ u =
      fundamentalTensor (F x) ξ (riemannCurvature F x ξ u) u /
        (fundamentalTensor (F x) ξ ξ ξ * fundamentalTensor (F x) ξ u u -
          fundamentalTensor (F x) ξ ξ u ^ 2) := rfl

/-- Evaluation formula for `FinslerGeometry.flagCurvature`. -/
@[simp, grind =] theorem flagCurvature_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x ξ u : EuclideanSpace ℝ (Fin n)) : flagCurvature F x ξ u =
      fundamentalTensor (F x) ξ (riemannCurvature F x ξ u) u /
        (fundamentalTensor (F x) ξ ξ ξ * fundamentalTensor (F x) ξ u u -
          fundamentalTensor (F x) ξ ξ u ^ 2) := rfl

/-- The denominator of `flagCurvature` factors as `F x ξ ^ 2 * angularTensor (F x) ξ u u`. -/
theorem flagCurvature_denom_eq_angularTensor
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x)) (hξ : ξ ≠ 0)
    (u : EuclideanSpace ℝ (Fin n)) :
    fundamentalTensor (F x) ξ ξ ξ * fundamentalTensor (F x) ξ u u -
        fundamentalTensor (F x) ξ ξ u ^ 2 = F x ξ ^ 2 * angularTensor (F x) ξ u u := by
  rw [hFx.fundamentalTensor_apply_self_self hξ, angularTensor_apply, mul_sub]
  field_simp [(hFx.pos_of_ne_zero hξ).ne']

/-- Strict positivity of the flag curvature denominator for a Minkowski norm `F x` whenever
`ξ ≠ 0` and `u` is not a scalar multiple of `ξ`. -/
theorem flagCurvature_denom_pos {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x ξ u : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x)) (hξ : ξ ≠ 0)
    (hu : ∀ c : ℝ, u ≠ c • ξ) :
    0 < fundamentalTensor (F x) ξ ξ ξ * fundamentalTensor (F x) ξ u u -
      fundamentalTensor (F x) ξ ξ u ^ 2 := by
  let t := fundamentalTensor (F x) ξ ξ u / F x ξ ^ 2; have hF_pos := hFx.pos_of_ne_zero hξ
  have hval : fundamentalTensor (F x) ξ (u - t • ξ) (u - t • ξ) = angularTensor (F x) ξ u u := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      hFx.fundamentalTensor_symm hξ u ξ, hFx.fundamentalTensor_apply_self_self hξ,
      angularTensor_apply, t]
    field_simp [hF_pos.ne']; ring
  rw [flagCurvature_denom_eq_angularTensor hFx hξ u, ← hval]
  exact mul_pos (sq_pos_of_pos hF_pos) (hFx.fundamentalTensor_pos hξ (sub_ne_zero.mpr (hu t)))

/-- A Finsler metric `F` has *scalar flag curvature `K`* on `U` if
`R_ξ(u) = K x ξ • (F x ξ ^ 2 • u - g_ξ(ξ, u) • ξ)` for all `x ∈ U`, `ξ ≠ 0`, and `u`. -/
@[expose] def IsScalarFlagCurvatureOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ ξ ≠ 0, ∀ u,
    riemannCurvature F x ξ u = K x ξ • (F x ξ ^ 2 • u - fundamentalTensor (F x) ξ ξ u • ξ)

/-- Definitional formula for `FinslerGeometry.IsScalarFlagCurvatureOn`. -/
theorem isScalarFlagCurvatureOn_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsScalarFlagCurvatureOn F U K = (∀ x ∈ U, ∀ ξ ≠ 0, ∀ u, riemannCurvature F x ξ u =
      K x ξ • (F x ξ ^ 2 • u - fundamentalTensor (F x) ξ ξ u • ξ)) := rfl

/-- Characterization of `FinslerGeometry.IsScalarFlagCurvatureOn`. -/
@[simp, grind =] theorem isScalarFlagCurvatureOn_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsScalarFlagCurvatureOn F U K ↔ ∀ x ∈ U, ∀ ξ ≠ 0, ∀ u, riemannCurvature F x ξ u =
      K x ξ • (F x ξ ^ 2 • u - fundamentalTensor (F x) ξ ξ u • ξ) := Iff.rfl

/-- For scalar flag curvature `K`, `flagCurvature F x ξ u = K x ξ` on non-degenerate flags. -/
theorem IsScalarFlagCurvatureOn.flagCurvature_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsScalarFlagCurvatureOn F U K) {x ξ u : EuclideanSpace ℝ (Fin n)}
    (hFx : IsMinkowskiNorm (F x)) (hx : x ∈ U) (hξ : ξ ≠ 0) (hu : ∀ c : ℝ, u ≠ c • ξ) :
    flagCurvature F x ξ u = K x ξ := by
  have hden := flagCurvature_denom_pos hFx hξ hu
  rw [hFx.fundamentalTensor_apply_self_self hξ] at hden
  rw [flagCurvature_apply, hK x hx ξ hξ u, hFx.fundamentalTensor_apply_self_self hξ]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, ← sq]
  exact mul_div_cancel_right₀ _ hden.ne'

/-- For scalar flag curvature `K`, `ricciCurvature F x ξ = ((n : ℝ) - 1) * K x ξ * F x ξ ^ 2`. -/
theorem IsScalarFlagCurvatureOn.ricciCurvature_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsScalarFlagCurvatureOn F U K) {x ξ : EuclideanSpace ℝ (Fin n)}
    (hFx : IsMinkowskiNorm (F x)) (hx : x ∈ U) (hξ : ξ ≠ 0) :
    ricciCurvature F x ξ = ((n : ℝ) - 1) * K x ξ * F x ξ ^ 2 := by
  rw [ricciCurvature_eq_sum]; simp_rw [hK x hx ξ hξ]
  have hterm : ∀ i : Fin n,
      (K x ξ • (F x ξ ^ 2 • basisVec i - fundamentalTensor (F x) ξ ξ (basisVec i) • ξ)) i =
      K x ξ * (F x ξ ^ 2 - ξ i * fundamentalTensor (F x) ξ ξ (basisVec i)) := fun i ↦ by
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, basisVec_apply, ↓reduceIte]; ring
  have hsum : ∑ i : Fin n, ξ i * fundamentalTensor (F x) ξ ξ (basisVec i) = F x ξ ^ 2 := by
    rw [show ∑ i : Fin n, ξ i * fundamentalTensor (F x) ξ ξ (basisVec i) =
      fundamentalTensor (F x) ξ ξ (∑ i : Fin n, ξ i • basisVec i) by simp [smul_eq_mul],
      ← eq_sum_basisVec ξ, hFx.fundamentalTensor_apply_self_self hξ]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, hsum]; ring

/-- Coordinate formula `R^i_j = K * (F² δ^i_j - F F_{ξ^j} ξ^i)` for scalar flag curvature. -/
theorem IsScalarFlagCurvatureOn.coord_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsScalarFlagCurvatureOn F U K) {x ξ : EuclideanSpace ℝ (Fin n)}
    (hFx : IsMinkowskiNorm (F x)) (hx : x ∈ U) (hξ : ξ ≠ 0) (i j : Fin n) :
    riemannCurvature F x ξ (EuclideanSpace.single j 1) i =
      K x ξ * (F x ξ ^ 2 * (if i = j then (1 : ℝ) else 0) -
        F x ξ * partialDeriv (F x) ξ j * ξ i) := by
  have hdz := (hFx.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)).differentiableAt
    (by simp)
  have hhalf_fd : fderiv ℝ (halfSq (F x)) ξ = F x ξ • fderiv ℝ (F x) ξ := by
    have hfd := ((hdz.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv
    change fderiv ℝ (halfSq (F x)) ξ = _ at hfd
    ext v; rw [hfd]; simp only [smul_apply, smul_eq_mul]; ring
  have hrad : fundamentalTensor (F x) ξ ξ (EuclideanSpace.single j 1) =
      F x ξ * partialDeriv (F x) ξ j := by
    rw [hFx.fundamentalTensor_apply_self_left hξ, hhalf_fd]; rfl
  rw [hK x hx ξ hξ (EuclideanSpace.single j 1)]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hrad,
    show (EuclideanSpace.single j (1 : ℝ) : Euc n) i = if i = j then 1 else 0 from
      basisVec_apply j i]

/-- A Finsler metric `F` has *constant flag curvature `k`* on `U` if it has scalar flag curvature
equal to `k` on `U`. -/
@[expose] def IsConstantFlagCurvatureOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ) : Prop :=
  IsScalarFlagCurvatureOn F U (fun _ _ ↦ k)

/-- Definitional formula for `FinslerGeometry.IsConstantFlagCurvatureOn`. -/
theorem isConstantFlagCurvatureOn_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ) :
    IsConstantFlagCurvatureOn F U k = IsScalarFlagCurvatureOn F U (fun _ _ ↦ k) := rfl

/-- Characterization of `FinslerGeometry.IsConstantFlagCurvatureOn`. -/
@[simp, grind =] theorem isConstantFlagCurvatureOn_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℝ} :
    IsConstantFlagCurvatureOn F U k ↔ ∀ x ∈ U, ∀ ξ ≠ 0, ∀ u, riemannCurvature F x ξ u =
      k • (F x ξ ^ 2 • u - fundamentalTensor (F x) ξ ξ u • ξ) := Iff.rfl

/-- A smooth Riemannian metric induced by `A : ℝⁿ → PosDef(n)` has *constant sectional curvature
`κ`* on `U` if `fun x y ↦ riemannianNorm (A x) y` has constant flag curvature `κ` on `U`. -/
@[expose] def IsConstantSectionalCurvatureRiemannianOn
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (κ : ℝ) : Prop :=
  IsConstantFlagCurvatureOn (fun x y ↦ riemannianNorm (A x) y) U κ

/-- Definitional formula for `FinslerGeometry.IsConstantSectionalCurvatureRiemannianOn`. -/
theorem isConstantSectionalCurvatureRiemannianOn_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (κ : ℝ) :
    IsConstantSectionalCurvatureRiemannianOn A U κ =
      IsConstantFlagCurvatureOn (fun x y ↦ riemannianNorm (A x) y) U κ := rfl

/-- Characterization of `FinslerGeometry.IsConstantSectionalCurvatureRiemannianOn`. -/
@[simp, grind =] theorem isConstantSectionalCurvatureRiemannianOn_iff
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {κ : ℝ} :
    IsConstantSectionalCurvatureRiemannianOn A U κ ↔ ∀ x ∈ U, ∀ ξ ≠ 0, ∀ u,
      riemannCurvature (fun z w ↦ riemannianNorm (A z) w) x ξ u = κ •
        (riemannianNorm (A x) ξ ^ 2 • u - fundamentalTensor (riemannianNorm (A x)) ξ ξ u • ξ) :=
  Iff.rfl

end CurvatureDefs

/-! ### 3. General Smooth Finsler Curvature Identities and Dimension Two -/

section SmoothIdentitiesAndDimTwo

variable {n : ℕ}

/-- Radial annihilation of the Riemann curvature: `R_ξ(ξ) = 0` for any smooth Finsler metric. -/
theorem riemannCurvature_apply_self {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hξ : ξ ≠ 0) :
    riemannCurvature F x ξ ξ = 0 := by
  have hG_d := diffAt_pair_left hU (hF.contDiffOn_uncurry_sprayCoeff hU) hx hξ
  have hN_d := diffAt_pair_left hU (hF.contDiffOn_uncurry_nonlinearConn hU) hx hξ
  have ht12 : (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F z ξ) x ξ -
      fderiv ℝ (fun z ↦ nonlinearConn F z ξ) x ξ ξ = 0 := by
    rw [← fderiv_eval hN_d ξ ξ, fderiv_congr_nhds (g := fun z ↦ (2 : ℝ) • sprayCoeff F z ξ)
      (hU.mem_nhds hx) (hG_d.hasFDerivAt.const_smul (2 : ℝ))
      fun z hz ↦ hF.nonlinearConn_apply_self hU hz hξ, smul_apply, sub_self]
  have ht34 : (2 : ℝ) • berwaldConn F x ξ (sprayCoeff F x ξ) ξ -
      nonlinearConn F x ξ (nonlinearConn F x ξ ξ) = 0 := by
    rw [hF.berwaldConn_symm hU hx hξ, hF.berwaldConn_apply_self hU hx hξ,
      hF.nonlinearConn_apply_self hU hx hξ, map_smul, sub_self]
  rw [riemannCurvature_apply, add_sub_assoc, ht12, zero_add, ht34]

/-- Flagpole orthogonality of the Riemann curvature: `g_ξ(R_ξ(u), ξ) = 0` for any smooth
Finsler metric. -/
theorem fundamentalTensor_riemannCurvature_self
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hξ : ξ ≠ 0) (u : EuclideanSpace ℝ (Fin n)) :
    fundamentalTensor (F x) ξ (riemannCurvature F x ξ u) ξ = 0 := by
  let S : Set (Euc n × Euc n) := U ×ˢ ({0}ᶜ : Set _)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton; have hFx := hF.2 x hx
  let L : Euc n × Euc n → ℝ := fun p ↦ halfSq (F p.1) p.2
  have hL_cd := contDiffOn_uncurry_halfSq hF
  have hL2 : ContDiffAt ℝ 2 L (x, ξ) :=
    (hL_cd.contDiffAt (hS.mem_nhds (show (x, ξ) ∈ S from ⟨hx, hξ⟩))).of_le (by simp)
  have hLd : ∀ {z w}, z ∈ U → w ≠ 0 → DifferentiableAt ℝ L (z, w) := fun {z w} hz hw ↦
    (hL_cd.contDiffAt (hS.mem_nhds (show (z, w) ∈ S from ⟨hz, hw⟩))).differentiableAt (by simp)
  have hV_cd := contDiffOn_uncurry_velDerivHalfSq hU hF
  have hP_cd := contDiffOn_uncurry_posDerivHalfSq hU hF
  let Ly := velDerivHalfSq F x ξ; let v₀ := nonlinearConn F x ξ u; let G₀ := sprayCoeff F x ξ
  have hLy_eq : fundamentalTensor (F x) ξ (riemannCurvature F x ξ u) ξ =
      Ly (riemannCurvature F x ξ u) := by
    rw [hFx.fundamentalTensor_symm hξ, hFx.fundamentalTensor_apply_self_left hξ]; rfl
  have hd_Vx := diffAt_pair_left hU hV_cd hx hξ; have hd_Px := diffAt_pair_left hU hP_cd hx hξ
  have hd_Gx := diffAt_pair_left hU (hF.contDiffOn_uncurry_sprayCoeff hU) hx hξ
  have hd_Nx := diffAt_pair_left hU (hF.contDiffOn_uncurry_nonlinearConn hU) hx hξ
  have hd_Vy := diffAt_pair_right hV_cd hx hξ; have hd_Py := diffAt_pair_right hP_cd hx hξ
  have hd_Ny := ((hF.contDiffOn_nonlinearConn hU hx).contDiffAt
    (isOpen_compl_singleton.mem_nhds hξ)).differentiableAt (by simp)
  have h_hd : ∀ {z w}, z ∈ U → w ≠ 0 → ∀ v,
      velDerivHalfSq F z w (nonlinearConn F z w v) = posDerivHalfSq F z w v := fun hz hw v ↦
    (sub_eq_zero.mp (horizDeriv_halfSq_eq_zero hU hF hz hw v)).symm
  have hT1 : (2 : ℝ) * Ly (fderiv ℝ (fun z ↦ sprayCoeff F z ξ) x u) =
      fderiv ℝ (fun z ↦ posDerivHalfSq F z ξ) x u ξ -
        2 * fderiv ℝ (fun z ↦ velDerivHalfSq F z ξ) x u G₀ := by
    have hL1 : (fun z ↦ velDerivHalfSq F z ξ ((2 : ℝ) • sprayCoeff F z ξ)) =ᶠ[𝓝 x]
        fun z ↦ posDerivHalfSq F z ξ ξ :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ by
        dsimp only; rw [← hF.nonlinearConn_apply_self hU hz hξ, h_hd hz hξ ξ]
    have h1 := DFunLike.congr_fun (hL1.fderiv_eq (𝕜 := ℝ)) u
    have hd_2G : DifferentiableAt ℝ (fun z ↦ (2 : ℝ) • sprayCoeff F z ξ) x :=
      hd_Gx.const_smul (2 : ℝ)
    have h2G : fderiv ℝ (fun z ↦ (2 : ℝ) • sprayCoeff F z ξ) x =
        (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F z ξ) x :=
      (hd_Gx.hasFDerivAt.const_smul (2 : ℝ)).fderiv
    rw [fderiv_clm_apply_val hd_Vx hd_2G u, h2G, fderiv_eval hd_Px ξ u] at h1
    change Ly ((2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F z ξ) x u) +
      fderiv ℝ (fun z ↦ velDerivHalfSq F z ξ) x u ((2 : ℝ) • G₀) = _ at h1
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1; linarith
  have hT2 : Ly (fderiv ℝ (fun z ↦ nonlinearConn F z ξ) x ξ u) =
      fderiv ℝ (fun z ↦ posDerivHalfSq F z ξ) x ξ u -
        fderiv ℝ (fun z ↦ velDerivHalfSq F z ξ) x ξ v₀ := by
    have hev : (fun z ↦ velDerivHalfSq F z ξ (nonlinearConn F z ξ u)) =ᶠ[𝓝 x]
        fun z ↦ posDerivHalfSq F z ξ u :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ h_hd hz hξ u
    have h1 := DFunLike.congr_fun (hev.fderiv_eq (𝕜 := ℝ)) ξ
    rw [fderiv_clm_apply_val hd_Vx (hd_Nx.clm_apply (differentiableAt_const u)) ξ,
      fderiv_eval hd_Nx u ξ, fderiv_eval hd_Px u ξ] at h1
    change Ly (fderiv ℝ (fun z ↦ nonlinearConn F z ξ) x ξ u) +
      fderiv ℝ (fun z ↦ velDerivHalfSq F z ξ) x ξ v₀ = _ at h1; linarith
  have hT3 : (2 : ℝ) * Ly (berwaldConn F x ξ G₀ u) =
      2 * fderiv ℝ (posDerivHalfSq F x) ξ G₀ u - 2 * fundamentalTensor (F x) ξ G₀ v₀ := by
    have hev : (fun w ↦ velDerivHalfSq F x w (nonlinearConn F x w u)) =ᶠ[𝓝 ξ]
        fun w ↦ posDerivHalfSq F x w u :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ) fun w hw ↦ h_hd hx hw u
    have h1 := DFunLike.congr_fun (hev.fderiv_eq (𝕜 := ℝ)) G₀
    rw [fderiv_clm_apply_val hd_Vy (hd_Ny.clm_apply (differentiableAt_const u)) G₀,
      fderiv_eval hd_Ny u G₀, fderiv_eval hd_Py u G₀] at h1
    change Ly (berwaldConn F x ξ G₀ u) + fundamentalTensor (F x) ξ G₀ v₀ = _ at h1; linarith
  have hS1 : fderiv ℝ (fun z ↦ posDerivHalfSq F z ξ) x u ξ =
      fderiv ℝ (fun z ↦ posDerivHalfSq F z ξ) x ξ u :=
    ((hL2.comp x (contDiffAt_id.prodMk contDiffAt_const)).isSymmSndFDerivAt (by simp)).eq u ξ
  have hS2 : fderiv ℝ (fun z ↦ velDerivHalfSq F z ξ) x u G₀ =
      fderiv ℝ (posDerivHalfSq F x) ξ G₀ u := by
    have hA' : (fun z ↦ velDerivHalfSq F z ξ G₀) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ L (z, ξ) (0, G₀) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦
        DFunLike.congr_fun (hasFDerivAt_pair_right (hLd hz hξ)).fderiv G₀
    have hB : (fun w ↦ posDerivHalfSq F x w u) =ᶠ[𝓝 ξ] fun w ↦ fderiv ℝ L (x, w) (u, 0) :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ) fun w hw ↦
        DFunLike.congr_fun (hasFDerivAt_pair_left (hLd hx hw)).fderiv u
    rw [← fderiv_eval hd_Vx G₀ u, hA'.fderiv_eq, ← fderiv_eval hd_Py u G₀, hB.fderiv_eq]
    exact (fderiv_mixed_pair hL2 u G₀).symm
  have hS3 : fderiv ℝ (fun z ↦ velDerivHalfSq F z ξ) x ξ v₀ - posDerivHalfSq F x ξ v₀ =
      2 * fundamentalTensor (F x) ξ G₀ v₀ := by
    have hsp := fundamentalTensor_two_smul_sprayCoeff hFx hξ v₀
    rw [map_smul, smul_apply, smul_eq_mul] at hsp; rw [← sprayRHS_apply, ← hsp]
  rw [hLy_eq, riemannCurvature_apply]; simp only [map_sub, map_add, map_smul, smul_eq_mul]
  rw [hT1, hT2, hT3, h_hd hx hξ v₀, hS1, hS2]; linarith [hS3]

/-- Every smooth Finsler metric on an open subset of `ℝ²` has scalar flag curvature with
scalar function `fun x ξ ↦ ricciCurvature F x ξ / F x ξ ^ 2`. -/
theorem isScalarFlagCurvatureOn_of_dim_two
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    IsScalarFlagCurvatureOn F U (fun x ξ ↦ ricciCurvature F x ξ / F x ξ ^ 2) := by
  intro x hx ξ hξ u
  have hFx := hF.2 x hx; let g := fundamentalTensor (F x) ξ; let R := riemannCurvature F x ξ
  have hF_ne := (hFx.pos_of_ne_zero hξ).ne'; have hF_pos := sq_pos_of_pos (hFx.pos_of_ne_zero hξ)
  have hgξξ : g ξ ξ = F x ξ ^ 2 := hFx.fundamentalTensor_apply_self_self hξ
  let ξrot : Euc 2 := !₂[-ξ 1, ξ 0]
  have hrot_ne_smul : ∀ c : ℝ, ξrot ≠ c • ξ := fun c hc ↦ by
    have h0 : ⟪ξrot, ξ⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [ξrot]; ring
    have h1 : ⟪ξrot, ξrot⟫ = 0 :=
      (congrArg (⟪ξrot, ·⟫) hc).trans (by rw [real_inner_smul_right, h0, mul_zero])
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h1
    apply hξ; ext i; fin_cases i
    · simpa [ξrot] using congrFun (congrArg WithLp.ofLp h1) 1
    · simpa [ξrot] using congrFun (congrArg WithLp.ofLp h1) 0
  let w₀ := ξrot - (g ξ ξrot / F x ξ ^ 2) • ξ
  have hw₀_ne : w₀ ≠ 0 := sub_ne_zero.mpr (hrot_ne_smul _)
  have hgw₀ : g ξ w₀ = 0 := by
    simp only [w₀, g, map_sub, map_smul, smul_eq_mul, hgξξ]; field_simp [hF_ne]; ring
  have hlin : LinearIndependent ℝ ![ξ, w₀] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hgc := congrArg (g ξ) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, smul_eq_mul, hgξξ, hgw₀, mul_zero, add_zero, mul_eq_zero] at hgc
    have hc0 : c 0 = 0 := hgc.resolve_right hF_pos.ne'
    have hc1 : c 1 = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc0, zero_smul,
        zero_add, smul_eq_zero] at hc; exact hc.resolve_right hw₀_ne
    fin_cases i <;> assumption
  let B := basisOfLinearIndependentOfCardEqFinrank hlin (by rw [finrank_euclideanSpace_fin]; rfl)
  have hB0 : B 0 = ξ := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have hB1 : B 1 = w₀ := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have hRξ : R ξ = 0 := riemannCurvature_apply_self hU hF hx hξ
  have hgR : ∀ v, g ξ (R v) = 0 := fun v ↦ by
    rw [hFx.fundamentalTensor_symm hξ]; exact fundamentalTensor_riemannCurvature_self hU hF hx hξ v
  have hRw₀ : R w₀ = B.repr (R w₀) 1 • w₀ := by
    have hsum := B.sum_repr (R w₀); rw [Fin.sum_univ_two, hB0, hB1] at hsum
    have ha0 : B.repr (R w₀) 0 = 0 := by
      have hg0 := congrArg (g ξ) hsum
      simp only [hgR w₀, map_add, map_smul, smul_eq_mul, hgξξ, hgw₀, mul_zero, add_zero] at hg0
      exact (mul_eq_zero.mp hg0).resolve_right hF_pos.ne'
    conv_lhs => rw [← hsum, ha0, zero_smul, zero_add]
  have hric : ricciCurvature F x ξ = B.repr (R w₀) 1 := by
    rw [ricciCurvature_apply, LinearMap.trace_eq_matrix_trace ℝ B R.toLinearMap]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply]
    change (B.repr (R (B 0))) 0 + (B.repr (R (B 1))) 1 = _
    rw [hB0, hB1, hRξ, hRw₀, ← hB1]; simp
  have hu_rep := B.sum_repr u; rw [Fin.sum_univ_two, hB0, hB1] at hu_rep
  have hua : B.repr u 0 = g ξ u / F x ξ ^ 2 := by
    have hgu := congrArg (g ξ) hu_rep
    simp only [map_add, map_smul, smul_eq_mul, hgξξ, hgw₀, mul_zero, add_zero] at hgu
    rw [← hgu]; field_simp [hF_ne]
  have hub : B.repr u 1 • w₀ = u - (g ξ u / F x ξ ^ 2) • ξ := by
    rw [← hua]; exact eq_sub_of_add_eq' hu_rep
  calc R u = ricciCurvature F x ξ • (u - (g ξ u / F x ξ ^ 2) • ξ) := by
        conv_lhs => rw [← hu_rep]
        rw [map_add, map_smul, map_smul, hRξ, smul_zero, zero_add, hRw₀, ← hric, smul_comm, hub]
    _ = (ricciCurvature F x ξ / F x ξ ^ 2) • (F x ξ ^ 2 • u - g ξ u • ξ) := by
        ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [hF_ne]

/-- In dimension `2`, `flagCurvature F x ξ u = ricciCurvature F x ξ / F x ξ ^ 2` for every smooth
Finsler metric and every non-collinear pair `(ξ, u)`. -/
theorem flagCurvature_eq_ricciCurvature_div_sq
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x ξ u : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (hξ : ξ ≠ 0) (hu : ∀ c : ℝ, u ≠ c • ξ) :
    flagCurvature F x ξ u = ricciCurvature F x ξ / F x ξ ^ 2 :=
  (isScalarFlagCurvatureOn_of_dim_two hU hF).flagCurvature_eq (hF.2 x hx) hx hξ hu

end SmoothIdentitiesAndDimTwo

/-! ### 4. Euclidean Curvature Witnesses -/

section Witnesses

/-- On `EuclideanSpace ℝ (Fin n)`, `riemannCurvature` of the Euclidean metric vanishes. -/
theorem riemannCurvature_euclidean {n : ℕ} (x ξ : EuclideanSpace ℝ (Fin n)) :
    riemannCurvature (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x ξ = 0 := by
  rw [riemannCurvature_def, show (fun z ↦ sprayCoeff (fun (_ y : Euc n) ↦ ‖y‖) z ξ) =
      fun _ ↦ 0 from funext fun z ↦ sprayCoeff_euclidean z ξ,
    show (fun z ↦ nonlinearConn (fun (_ y : Euc n) ↦ ‖y‖) z ξ) =
      fun _ ↦ 0 from funext fun z ↦ nonlinearConn_euclidean z ξ,
    sprayCoeff_euclidean, nonlinearConn_euclidean, berwaldConn_euclidean]
  simp

/-- On `EuclideanSpace ℝ (Fin n)`, `ricciCurvature` of the Euclidean metric vanishes. -/
theorem ricciCurvature_euclidean {n : ℕ} (x ξ : EuclideanSpace ℝ (Fin n)) :
    ricciCurvature (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x ξ = 0 := by
  rw [ricciCurvature_apply, riemannCurvature_euclidean]; simp

/-- On `EuclideanSpace ℝ (Fin n)`, `flagCurvature` of the Euclidean metric vanishes. -/
theorem flagCurvature_euclidean {n : ℕ} (x ξ u : EuclideanSpace ℝ (Fin n)) :
    flagCurvature (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) x ξ u = 0 := by
  rw [flagCurvature_apply, riemannCurvature_euclidean]; simp

/-- The Euclidean metric has constant flag curvature `0` on any domain `U`. -/
theorem isConstantFlagCurvatureOn_euclidean {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsConstantFlagCurvatureOn (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) U 0 :=
  fun x _ ξ _ u ↦ by rw [riemannCurvature_euclidean, zero_apply, zero_smul]

/-- The constant identity Riemannian metric `A ≡ 1` has constant sectional curvature `0`. -/
theorem isConstantSectionalCurvatureRiemannianOn_one {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsConstantSectionalCurvatureRiemannianOn
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) U 0 := by
  have heq : (fun (_ y : Euc n) ↦ riemannianNorm (1 : Matrix (Fin n) (Fin n) ℝ) y) =
      fun _ y ↦ ‖y‖ := by ext x y; exact riemannianNorm_one y
  rw [isConstantSectionalCurvatureRiemannianOn_def, heq]
  exact isConstantFlagCurvatureOn_euclidean U

end Witnesses

end FinslerGeometry
