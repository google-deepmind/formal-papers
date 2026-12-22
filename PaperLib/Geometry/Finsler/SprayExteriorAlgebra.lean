module

public import PaperLib.Geometry.Finsler.HilbertForms
public import PaperLib.LinearAlgebra.Matrix.NewtonHessenberg
public import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Exact
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Analysis.Normed.Module.Alternating.Wedge

/-!
# Spray Exterior Algebra, Frölicher--Nijenhuis Forms, and Invariant First Integrals

Frölicher--Nijenhuis one-form `α = d_J S_σ - dτ_σ` associated to a smooth Finsler metric `F` and
volume density `σ` on `U ⊆ E = EuclideanSpace ℝ (Fin n)`, its interior products with the Liouville
and geodesic spray vector fields (`i_C α = 0`, `i_G α = 0`), its exterior derivative
`dα = d_h d_J S_σ + 2 • adaptedTwoForm F E x y`, its Lie derivative `L_G α = δ_G S_σ`, the
four-way equivalence characterizing vanishing Euler--Lagrange `S`-curvature (`δ_G S_σ = 0`), and
the Reeb-invariant `(2n - 1)`-forms `Ω_a` satisfying `Ω_a = g_{n - a} • Ω_F`, the bordered
determinant identity for `g_{n - 1}`, and the first-integral conservation theorem `G(g_a) = 0`.

All results are proved from standard Lean axioms.

## References

* Ioan Bucataru, Oana Constantinescu, Georgeta Cretu, *First integrals for Finsler metrics with
  vanishing $\chi$-curvature*, arXiv:2204.05678 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Matrix Polynomial
open scoped Topology ContDiff RealInnerProductSpace

namespace FinslerGeometry

open ContinuousAlternatingMap (pairedWedge wedgePow wedge curryLeft constOfIsEmpty wedge_def
  wedge_comm wedge_assoc wedge_smul_left wedge_smul_right wedge_add_left wedge_add_right
  wedgePow_smul wedgePow_succ wedgePow_zero_apply pairedWedge_zero_left pairedWedge_zero_right
  pairedWedge_apply_zero_left pairedWedge_apply_zero_right curryLeft_smul curryLeft_zero
  curryLeft_apply_apply curryLeft_pairedWedge alternatizeUncurryFinCLM)
open ContinuousLinearMap (fst snd inl inr compL)

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "T𝔼" n:max => EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Frölicher--Nijenhuis One-Form and Euler--Lagrange $S$-Curvature -/

section FrolicherNijenhuisAlpha

variable {n : ℕ}

private noncomputable abbrev stdVec (i : Fin n) : 𝔼 n := EuclideanSpace.single i (1 : ℝ)

private lemma fin1_eq {α : Type*} (v : Fin 1 → α) : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl

private lemma fin2_eq {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma vecCons_fin0 {α : Type*} (a : α) (w : Fin 0 → α) : vecCons a w = ![a] :=
  funext fun i ↦ by fin_cases i; rfl

private lemma vecCons_fin1 {α : Type*} (a : α) (w : Fin 1 → α) : vecCons a w = ![a, w 0] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma oneFormOfCLM_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) (v : Fin 1 → V) : oneFormOfCLM L v = L (v 0) := rfl

private noncomputable def oneFormOfCLML (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V →L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := oneFormOfCLM, map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun L ↦ by
      rw [one_mul, ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg L)]
      intro v; simp only [Fin.prod_univ_one]; exact L.le_opNorm (v 0)

private lemma neg_one_pow_tri_succ (m : ℕ) :
    (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) = -((-1 : ℝ) ^ (m * (m - 1) / 2)) := by
  have h : (m + 1) * (m + 2) / 2 = m * (m - 1) / 2 + (2 * m + 1) := by
    rw [show (m + 1) * (m + 2) = m * (m - 1) + 2 * (2 * m + 1) by
        cases m with | zero => norm_num | succ _ => simp; ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
  rw [h, pow_add, pow_succ, pow_mul]; norm_num

private lemma mat_mulVec_self_eq_zero {B : 𝔼 n →L[ℝ] 𝔼 n →L[ℝ] ℝ} {y : 𝔼 n}
    (hBy : ∀ u, B u y = 0) :
    (of fun i j : Fin n ↦ B (stdVec i) (stdVec j)) *ᵥ (fun i ↦ y i) = 0 :=
  funext fun i ↦ by
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    have hs : ∑ j : Fin n, B (stdVec i) (stdVec j) * y j =
        B (stdVec i) (∑ j : Fin n, y j • stdVec j) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hs, show (∑ j : Fin n, y j • stdVec j) = y by
      ext k; simp [stdVec, EuclideanSpace.single, Pi.single_apply], hBy]

private lemma euler_homog_one {f : 𝔼 n → ℝ} {y : 𝔼 n} (hd : DifferentiableAt ℝ f y)
    (hhom : ∀ t : ℝ, 0 < t → f (t • y) = t * f y) : fderiv ℝ f y y = f y := by
  have hd' : HasFDerivAt f (fderiv ℝ f y) ((1 : ℝ) • y) := by simpa using hd.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ f (t • y)) (fderiv ℝ f y y) 1 := by
    have := hd'.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).smul_const y)
    rwa [one_smul] at this
  have h2 : HasDerivAt (fun t : ℝ ↦ t * f y) (f y) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (f y)
  exact (h1.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact (hhom t ht).symm)).unique h2

private lemma extDeriv_constOfIsEmpty_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (x v : V) :
    extDeriv (fun p ↦ constOfIsEmpty ℝ V (Fin 0) (f p)) x ![v] = fderiv ℝ f x v := by
  rw [← TauCeti.differentialOneForm_eq_extDeriv,
    show ![v] = fun _ ↦ v from funext fun i ↦ by fin_cases i; rfl,
      TauCeti.differentialOneForm_apply]

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := map_sum (lcoeff ℝ k) f s

private lemma hasFDerivAt_prod_left (x y : 𝔼 n) :
    HasFDerivAt (fun z : 𝔼 n ↦ (z, y)) (inl ℝ (𝔼 n) (𝔼 n)) x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)

private lemma hasFDerivAt_prod_right (x y : 𝔼 n) :
    HasFDerivAt (fun w : 𝔼 n ↦ (x, w)) (inr ℝ (𝔼 n) (𝔼 n)) y :=
  (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)

private noncomputable abbrev dFormF (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) : T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ :=
  extDeriv (fun p ↦ constOfIsEmpty ℝ (T𝔼 n) (Fin 0) (F p.1 p.2)) (x, y)

/-- The Frölicher--Nijenhuis `1`-form `α = d_J S_σ - dτ_σ` on `E × E`. -/
noncomputable def frolicherNijenhuisAlphaWith (σ : 𝔼 n → ℝ) (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ :=
  semiBasicOneForm (fderiv ℝ (sCurvatureWith σ F x) y) -
    TauCeti.differentialOneForm ℝ (Function.uncurry (distortionWith σ F)) (x, y)

@[simp] theorem frolicherNijenhuisAlphaWith_apply (σ : 𝔼 n → ℝ) (F : 𝔼 n → 𝔼 n → ℝ)
    (x y : 𝔼 n) (v : T𝔼 n) :
    frolicherNijenhuisAlphaWith σ F x y ![v] =
      fderiv ℝ (sCurvatureWith σ F x) y v.1 -
        fderiv ℝ (Function.uncurry (distortionWith σ F)) (x, y) v := by
  rw [frolicherNijenhuisAlphaWith, sub_apply,
    show ![v] = fun _ ↦ v from funext fun i ↦ by fin_cases i; rfl,
    TauCeti.differentialOneForm_apply]; rfl

/-- The Euler--Lagrange `1`-form `δ_G S_σ = (G(∂S_σ/∂y^i) - ∂S_σ/∂x^i) dx^i` on `E × E`. -/
noncomputable def eulerLagrangeSCurvatureWith (σ : 𝔼 n → ℝ) (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ :=
  semiBasicOneForm
    (fderiv ℝ (fun p : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F p.1) p.2) (x, y) (sprayVector F x y) -
      fderiv ℝ (fun z ↦ sCurvatureWith σ F z y) x)

/-- Horizontal exterior derivative `d_h d_J S_σ` on `E × E`. -/
noncomputable def horizExtDerivVertS (σ : 𝔼 n → ℝ) (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    T𝔼 n [⋀^Fin 2]→L[ℝ] ℝ :=
  TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ _ ℝ
    ((((fderiv ℝ (fun p : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F p.1) p.2) (x, y)).comp
      (horizLift F x y)).comp (horizProj n)).flip.comp (horizProj n)).flip

@[simp] theorem horizExtDerivVertS_apply (σ : 𝔼 n → ℝ) (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n)
    (p q : T𝔼 n) :
    horizExtDerivVertS σ F x y ![p, q] =
      fderiv ℝ (fun r : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F r.1) r.2) (x, y)
          (horizLift F x y p.1) q.1 -
        fderiv ℝ (fun r : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F r.1) r.2) (x, y)
          (horizLift F x y q.1) p.1 := by
  rw [horizExtDerivVertS, TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply]; rfl

variable {σ : 𝔼 n → ℝ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)} {x y : 𝔼 n}

private lemma contDiffAt_uncurry_F (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (Function.uncurry F) (x, y) :=
  hF.1.contDiffAt ((hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩)

private lemma contDiffAt_uncurry_halfSq (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ halfSq (F p.1) p.2) (x, y) :=
  (contDiffAt_const (c := (1 / 2 : ℝ))).mul ((contDiffAt_uncurry_F hU hF hx hy).pow 2)

private lemma dFormF_liouville (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : dFormF F x y ![liouvilleVector x y] = F x y := by
  rw [dFormF, extDeriv_constOfIsEmpty_apply (fun p : T𝔼 n ↦ F p.1 p.2)]
  change fderiv ℝ (Function.uncurry F) (x, y) (liouvilleVector x y) = F x y
  have h1 := (((contDiffAt_uncurry_F hU hF hx hy).differentiableAt (by simp)).hasFDerivAt.comp y
    (hasFDerivAt_prod_right x y)).fderiv
  simpa [liouvilleVector_def] using
    (DFunLike.congr_fun h1 y).symm.trans (fderiv_F_apply_self (hF.2 x hx) hy)

private lemma contDiffAt_fundamentalMatrix_entry (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ fundamentalMatrix (F p.1) p.2 i j) (x, y) := by
  have hL := contDiffAt_uncurry_halfSq hU hF hx hy
  refine ((((hL.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0 : 𝔼 n), stdVec i)))).clm_apply
    (contDiffAt_const (c := ((0 : 𝔼 n), stdVec j)))).congr_of_eventuallyEq ?_
  filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
  simpa [fundamentalMatrix_def, stdVec] using
    (fderiv2_halfSq_vert hU hF hp.1 hp.2 (stdVec i) (stdVec j)).symm

private lemma contDiffAt_matrix_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} {A : V → Matrix (Fin m) (Fin m) ℝ} {p : V}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun q ↦ A q i j) p) : ContDiffAt ℝ ∞ (fun q ↦ (A q).det) p := by
  simp_rw [det_apply, Units.smul_def, zsmul_eq_mul]
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul ?_
  have hp : ∀ s : Finset (Fin m), ContDiffAt ℝ ∞ (fun q ↦ ∏ i ∈ s, A q (σ i) i) p := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using contDiffAt_const (c := (1 : ℝ))
    | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hA (σ a) a).mul ih
  exact hp Finset.univ

private lemma contDiffAt_fundamentalMatrix_inv_entry (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ (fundamentalMatrix (F p.1) p.2)⁻¹ i j) (x, y) := by
  have hdet := contDiffAt_matrix_det (fun a b ↦ contDiffAt_fundamentalMatrix_entry hU hF hx hy a b)
  have hadj : ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ (fundamentalMatrix (F p.1) p.2).adjugate i j) (x,
    y) := by
    simp_rw [adjugate_apply]; refine contDiffAt_matrix_det fun a b ↦ ?_
    by_cases h : a = j
    · subst h; simp only [updateRow_self]; exact contDiffAt_const
    · simp only [updateRow_ne h]; exact contDiffAt_fundamentalMatrix_entry hU hF hx hy a b
  have heq : (fun p : T𝔼 n ↦ (fundamentalMatrix (F p.1) p.2)⁻¹ i j) = fun p ↦
      ((fundamentalMatrix (F p.1) p.2).det)⁻¹ * (fundamentalMatrix (F p.1) p.2).adjugate i j :=
    funext fun p ↦ by rw [inv_def]; by_cases h0 : (fundamentalMatrix (F p.1) p.2).det = 0 <;>
      simp [smul_eq_mul, Ring.inverse, h0]
  rw [heq]; exact (hdet.inv ((hF.2 x hx).fundamentalMatrix_posDef hy).det_pos.ne').mul hadj

private lemma contDiffAt_sprayCoeff (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ sprayCoeff F p.1 p.2) (x, y) := by
  let L : T𝔼 n → ℝ := fun p ↦ halfSq (F p.1) p.2; have hL := contDiffAt_uncurry_halfSq hU hF hx hy
  have hrhs : ∀ j : Fin n,
      ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ sprayRHS F p.1 p.2 (stdVec j)) (x, y) := fun j ↦ by
    refine (((((hL.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_snd.prodMk (contDiffAt_const (c := (0 : 𝔼 n))))).clm_apply
      (contDiffAt_const (c := ((0 : 𝔼 n), stdVec j)))).sub
      ((hL.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := (stdVec j, (0 : 𝔼 n)))))).congr_of_eventuallyEq ?_
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
    have hLp := contDiffAt_uncurry_halfSq hU hF hp.1 hp.2
    have hpos : posDerivHalfSq F p.1 p.2 (stdVec j) = fderiv ℝ L p (stdVec j, 0) := by
      rw [posDerivHalfSq_apply]
      exact DFunLike.congr_fun ((hLp.differentiableAt (by simp)).hasFDerivAt.comp p.1
        (hasFDerivAt_prod_left p.1 p.2)).fderiv (stdVec j)
    have hvel : fderiv ℝ (fun z ↦ velDerivHalfSq F z p.2) p.1 p.2 (stdVec j) =
        fderiv ℝ (fderiv ℝ L) p (p.2, 0) (0, stdVec j) := by
      have hcomp := (((compL ℝ _ _ ℝ).flip (inr ℝ _ _)).hasFDerivAt.comp p
        ((hLp.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt).comp p.1
          (hasFDerivAt_prod_left p.1 p.2)
      have heq : (fun z ↦ velDerivHalfSq F z p.2) =ᶠ[𝓝 p.1]
          fun z ↦ (fderiv ℝ L (z, p.2)).comp (inr ℝ _ _) := by
        filter_upwards [hU.mem_nhds hp.1] with z hz
        rw [velDerivHalfSq_def]
        exact (((contDiffAt_uncurry_halfSq hU hF hz hp.2).differentiableAt
          (by simp)).hasFDerivAt.comp p.2 (hasFDerivAt_prod_right z p.2)).fderiv
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.inl_apply] using DFunLike.congr_fun
        (DFunLike.congr_fun (heq.fderiv_eq.trans hcomp.fderiv) p.2) (stdVec j)
    rw [sprayRHS_apply, hpos, hvel]
  refine ((EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp (x, y)
    (contDiffAt_pi.mpr fun i ↦ (contDiffAt_const (c := (1 / 2 : ℝ))).mul
      (ContDiffAt.sum (s := Finset.univ) fun j _ ↦
        (contDiffAt_fundamentalMatrix_inv_entry hU hF hx hy i j).mul
          (hrhs j)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by ext i; exact sprayCoeff_apply F p.1 p.2 i)

private lemma contDiffAt_sprayVector (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ sprayVector F p.1 p.2) (x, y) :=
  contDiffAt_snd.prodMk ((contDiffAt_const (c :=
    -(2 : ℝ))).smul (contDiffAt_sprayCoeff hU hF hx hy))

private lemma contDiffAt_reebVector (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ reebVector F p.1 p.2) (x, y) :=
  ((contDiffAt_uncurry_F hU hF hx hy).inv ((hF.2 x hx).2.2.1 y hy).ne').smul
    (contDiffAt_sprayVector hU hF hx hy)

private lemma contDiffAt_uncurry_distortionWith (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (distortionWith σ F)) (x, y) := by
  have hdet := contDiffAt_matrix_det (fun i j ↦ contDiffAt_fundamentalMatrix_entry hU hF hx hy i j)
  have hσ1 := (hσ_cd.contDiffAt (hU.mem_nhds hx)).comp (x, y) contDiffAt_fst
  refine (((contDiffAt_const (c := (1 / 2 : ℝ))).mul
    (hdet.log ((hF.2 x hx).fundamentalMatrix_posDef hy).det_pos.ne')).sub
    (hσ1.log (hσ_pos x hx).ne')).congr_of_eventuallyEq ?_
  filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
  exact (hF.2 p.1 hp.1).distortionWith_eq_sub (hσ_pos p.1 hp.1) hp.2

private lemma contDiffAt_uncurry_sCurvatureWith (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (sCurvatureWith σ F)) (x, y) :=
  ((contDiffAt_uncurry_distortionWith hU hF hσ_cd hσ_pos hx hy).fderiv_right (m := ∞)
    (by simp)).clm_apply (contDiffAt_sprayVector hU hF hx hy)

private lemma fderiv_sCurvatureWith_eq_comp_inr (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    fderiv ℝ (sCurvatureWith σ F x) y =
      (fderiv ℝ (Function.uncurry (sCurvatureWith σ F)) (x, y)).comp (inr ℝ (𝔼 n) (𝔼 n)) :=
  (((contDiffAt_uncurry_sCurvatureWith hU hF hσ_cd hσ_pos hx hy).differentiableAt
    (by simp)).hasFDerivAt.comp y (hasFDerivAt_prod_right x y)).fderiv

private lemma fderiv2_sCurvature_vert (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0)
    (V : T𝔼 n) (u : 𝔼 n) :
    fderiv ℝ (fun q : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F q.1) q.2) (x, y) V u =
      fderiv ℝ (fderiv ℝ (Function.uncurry (sCurvatureWith σ F))) (x, y) V (0, u) := by
  let L : (T𝔼 n →L[ℝ] ℝ) →L[ℝ] (𝔼 n →L[ℝ] ℝ) := (compL ℝ _ _ ℝ).flip (inr ℝ (𝔼 n) (𝔼 n))
  have hev : (fun q : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F q.1) q.2) =ᶠ[𝓝 (x, y)]
      L ∘ fderiv ℝ (Function.uncurry (sCurvatureWith σ F)) := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with q hq
    exact fderiv_sCurvatureWith_eq_comp_inr hU hF hσ_cd hσ_pos hq.1 hq.2
  have hfd := L.hasFDerivAt.comp (x, y)
    (((contDiffAt_uncurry_sCurvatureWith hU hF hσ_cd hσ_pos hx hy).fderiv_right
      (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (DFunLike.congr_fun (hev.fderiv_eq.trans hfd.fderiv) V) u

private lemma differentiableAt_fderiv_sCurvatureWith (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hx : x ∈ U) (hy : y ≠ 0) :
    DifferentiableAt ℝ (fun p : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F p.1) p.2) (x, y) := by
  let L : (T𝔼 n →L[ℝ] ℝ) →L[ℝ] (𝔼 n →L[ℝ] ℝ) := (compL ℝ _ _ ℝ).flip (inr ℝ _ _)
  refine (L.differentiableAt.comp (x, y)
    (((contDiffAt_uncurry_sCurvatureWith hU hF hσ_cd hσ_pos hx hy).fderiv_right
      (m := 1) (by simp)).differentiableAt (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
  exact fderiv_sCurvatureWith_eq_comp_inr hU hF hσ_cd hσ_pos hp.1 hp.2

private lemma contDiffAt_frolicherNijenhuisAlphaWith (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hx : x ∈ U) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) := by
  let L₁ : (T𝔼 n →L[ℝ] ℝ) →L[ℝ] (T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ) :=
    (oneFormOfCLML _).comp ((compL ℝ _ _ ℝ).flip ((inr ℝ (𝔼 n) _).comp (horizProj n)))
  have h1 : ContDiffAt ℝ ∞
      (fun p : T𝔼 n ↦ semiBasicOneForm (fderiv ℝ (sCurvatureWith σ F p.1) p.2)) (x, y) := by
    refine (L₁.contDiff.contDiffAt.comp (x, y)
      ((contDiffAt_uncurry_sCurvatureWith hU hF hσ_cd hσ_pos hx hy).fderiv_right
        (m := ∞) (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
    ext v; rw [fin1_eq v, fderiv_sCurvatureWith_eq_comp_inr hU hF hσ_cd hσ_pos hp.1 hp.2]
    simp [L₁, oneFormOfCLML, semiBasicOneForm_apply, oneFormOfCLM_apply, horizProj_apply]
  have h2 : ContDiffAt ℝ ∞
      (TauCeti.differentialOneForm ℝ (Function.uncurry (distortionWith σ F))) (x, y) :=
    ((oneFormOfCLML _).contDiff.contDiffAt.comp (x, y)
      ((contDiffAt_uncurry_distortionWith hU hF hσ_cd hσ_pos hx hy).fderiv_right
        (m := ∞) (by simp))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by
        ext v; rw [show v = fun _ ↦ v 0 from funext fun i ↦ by fin_cases i; rfl,
          TauCeti.differentialOneForm_apply]; simp [oneFormOfCLML, oneFormOfCLM_apply])
  exact h1.sub h2

/-- Interior product with the Liouville vector vanishes: `i_C α = 0`. -/
theorem frolicherNijenhuisAlphaWith_interior_liouville (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hx : x ∈ U) (hy : y ≠ 0) :
    frolicherNijenhuisAlphaWith σ F x y ![liouvilleVector x y] = 0 := by
  rw [frolicherNijenhuisAlphaWith_apply]
  have hval := DFunLike.congr_fun
    (((contDiffAt_uncurry_distortionWith hU hF hσ_cd hσ_pos hx hy).differentiableAt
      (by simp)).hasFDerivAt.comp y (hasFDerivAt_prod_right x y)).fderiv y
  change fderiv ℝ (distortionWith σ F x) y y =
    fderiv ℝ (Function.uncurry (distortionWith σ F)) (x, y) (0, y) at hval
  rw [liouvilleVector_def, map_zero, zero_sub, ← hval,
    (hF.2 x hx).fderiv_distortionWith_eq_cartanOneForm (hσ_pos x hx) hy,
    (hF.2 x hx).cartanOneForm_apply_self hy, neg_zero]

/-- Interior product with the geodesic spray vanishes: `i_G α = 0`. -/
theorem frolicherNijenhuisAlphaWith_interior_spray (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hx : x ∈ U) (hy : y ≠ 0) :
    frolicherNijenhuisAlphaWith σ F x y ![sprayVector F x y] = 0 := by
  rw [frolicherNijenhuisAlphaWith_apply]
  have heuler : fderiv ℝ (sCurvatureWith σ F x) y y = sCurvatureWith σ F x y :=
    euler_homog_one
      ((((contDiffAt_uncurry_sCurvatureWith hU hF hσ_cd hσ_pos hx hy).differentiableAt
        (by simp)).hasFDerivAt.comp y (hasFDerivAt_prod_right x y)).differentiableAt)
      fun t ht ↦ hF.sCurvatureWith_smul_pos hU hx hy ht
  rw [sprayVector_def]; dsimp only; rw [heuler, ← sCurvatureWith_apply, sub_self]

/-- Exterior derivative formula: `dα = d_h d_J S_σ + 2 • adaptedTwoForm F E x y`. -/
theorem extDeriv_frolicherNijenhuisAlphaWith_eq (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) =
      horizExtDerivVertS σ F x y + (2 : ℝ) • adaptedTwoForm F (meanBerwaldCurvature F x y) x y := by
  have hτ_cd := contDiffAt_uncurry_distortionWith hU hF hσ_cd hσ_pos hx hy
  have h2_diff : DifferentiableAt ℝ
      (TauCeti.differentialOneForm ℝ (Function.uncurry (distortionWith σ F))) (x, y) := by
    rw [TauCeti.differentiableAt_differentialOneForm_iff]
    exact (hτ_cd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1_diff : DifferentiableAt ℝ
      (fun p : T𝔼 n ↦ semiBasicOneForm (fderiv ℝ (sCurvatureWith σ F p.1) p.2)) (x, y) :=
    (((contDiffAt_frolicherNijenhuisAlphaWith hU hF hσ_cd hσ_pos hx hy).differentiableAt
      (by simp)).add h2_diff).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ (sub_add_cancel _ _).symm)
  rw [show (fun p : T𝔼 n ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) =
      (fun p ↦ semiBasicOneForm (fderiv ℝ (sCurvatureWith σ F p.1) p.2)) -
      TauCeti.differentialOneForm ℝ (Function.uncurry (distortionWith σ F)) from rfl,
    TauCeti.extDeriv_sub h1_diff h2_diff,
    TauCeti.extDeriv_differentialOneForm_apply_eq_zero (hτ_cd.isSymmSndFDerivAt (by simp)),
    sub_zero]
  have hfd_S := differentiableAt_fderiv_sCurvatureWith hU hF hσ_cd hσ_pos hx hy
  have hvert : ∀ v u : 𝔼 n,
      fderiv ℝ (fun p : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F p.1) p.2) (x, y) (0, v) u =
        2 * meanBerwaldCurvature F x y v u := fun v u ↦ by
    have hc := DFunLike.congr_fun
      (DFunLike.congr_fun (hfd_S.hasFDerivAt.comp y (hasFDerivAt_prod_right x y)).fderiv v) u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hc
    change fderiv ℝ (fderiv ℝ (sCurvatureWith σ F x)) y v u = _ at hc
    rw [meanBerwaldCurvature_eq_half_fderiv2_sCurvatureWith hU hF
      (hσ_cd.of_le (by simp)) hσ_pos hx hy v u, hc]; ring
  ext v; rw [fin2_eq v, TauCeti.extDeriv_apply_pair_of_differentiableAt h1_diff,
    add_apply, horizExtDerivVertS_apply,
    smul_apply, adaptedTwoForm_apply, smul_eq_mul]
  have heval : ∀ p q : T𝔼 n,
      fderiv ℝ (fun r : T𝔼 n ↦ semiBasicOneForm (fderiv ℝ (sCurvatureWith σ F r.1) r.2) fun _ ↦ q)
          (x, y) p =
        fderiv ℝ (fun r : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F r.1) r.2) (x, y)
            (horizLift F x y p.1) q.1 +
          2 * meanBerwaldCurvature F x y (vertCovector F x y p) q.1 := fun p q ↦ by
    have h1 := DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ q.1).hasFDerivAt.comp (x, y) hfd_S.hasFDerivAt).fderiv p
    change fderiv ℝ (fun r : T𝔼 n ↦
      semiBasicOneForm (fderiv ℝ (sCurvatureWith σ F r.1) r.2) fun _ ↦ q) (x, y) p = _ at h1
    rw [h1]; conv_lhs => rw [show p = horizLift F x y p.1 + (0, vertCovector F x y p) by
      ext i <;> simp [horizLift_apply, vertCovector_apply]]
    rw [map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hvert]
  rw [heval (v 0) (v 1), heval (v 1) (v 0)]; ring

private lemma meanBerwaldCurvature_apply_self_right (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0) (v : 𝔼 n) :
    meanBerwaldCurvature F x y v y = 0 := by
  rw [meanBerwaldCurvature_apply, Finset.sum_eq_zero fun i _ ↦ by
    rw [hF.berwaldCurvature_symm_13 hU hx hy, hF.berwaldCurvature_apply_self hU hx hy]; rfl,
    mul_zero]

private lemma meanBerwaldCurvature_apply_self_left (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0) (v : 𝔼 n) :
    meanBerwaldCurvature F x y y v = 0 := by
  rw [meanBerwaldCurvature_apply, Finset.sum_eq_zero fun i _ ↦ by
    rw [hF.berwaldCurvature_symm_12 hU hx hy, hF.berwaldCurvature_apply_self hU hx hy]; rfl,
    mul_zero]

private lemma extDeriv_zero_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (p : V) : extDeriv (0 : V → V [⋀^Fin k]→L[ℝ] ℝ) p = 0 := by
  rw [extDeriv, fderiv_zero]; exact map_zero (alternatizeUncurryFinCLM ℝ V ℝ)

private lemma curryLeft_alpha_spray_eventuallyEq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hx : x ∈ U) (hy : y ≠ 0) :
    (fun p : T𝔼 n ↦ (frolicherNijenhuisAlphaWith σ F p.1 p.2).curryLeft
      (sprayVector F p.1 p.2)) =ᶠ[𝓝 (x, y)] 0 := by
  filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
  ext w; rw [curryLeft_apply_apply, vecCons_fin0,
    frolicherNijenhuisAlphaWith_interior_spray hU hF hσ_cd hσ_pos hp.1 hp.2]; rfl

/-- Lie derivative of `α` along the geodesic spray equals `δ_G S_σ`: `L_G α = δ_G S_σ`. -/
theorem lieDerivForm_sprayVector_frolicherNijenhuisAlphaWith (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hx : x ∈ U) (hy : y ≠ 0) :
    TauCeti.lieDerivForm (fun p ↦ sprayVector F p.1 p.2)
        (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) =
      eulerLagrangeSCurvatureWith σ F x y := by
  rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add
      ((contDiffAt_frolicherNijenhuisAlphaWith hU hF hσ_cd hσ_pos hx hy).differentiableAt (by simp))
      ((contDiffAt_sprayVector hU hF hx hy).differentiableAt (by simp)),
    (curryLeft_alpha_spray_eventuallyEq_zero hU hF hσ_cd hσ_pos hx hy).extDeriv_eq,
    extDeriv_zero_apply, add_zero, extDeriv_frolicherNijenhuisAlphaWith_eq hU hF hσ_cd hσ_pos hx hy]
  have hG_hor : sprayVector F x y = horizLift F x y y := by
    ext i <;> simp [sprayVector_def, horizLift_apply, hF.nonlinearConn_apply_self hU hx hy]
  have hG_vert : vertCovector F x y (sprayVector F x y) = 0 := by
    simp [vertCovector_apply, sprayVector_def, hF.nonlinearConn_apply_self hU hx hy]
  have hS_cd := contDiffAt_uncurry_sCurvatureWith hU hF hσ_cd hσ_pos hx hy
  have hfd_S := differentiableAt_fderiv_sCurvatureWith hU hF hσ_cd hσ_pos hx hy
  have heuler_diff : ∀ u : 𝔼 n,
      fderiv ℝ (fun p : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F p.1) p.2) (x, y)
          (horizLift F x y u) y =
        fderiv ℝ (fun z ↦ sCurvatureWith σ F z y) x u := fun u ↦ by
    have heq : (fun p : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F p.1) p.2 p.2) =ᶠ[𝓝 (x, y)]
        Function.uncurry (sCurvatureWith σ F) := by
      filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
      have hαp := frolicherNijenhuisAlphaWith_interior_spray hU hF hσ_cd hσ_pos hp.1 hp.2
      rw [frolicherNijenhuisAlphaWith_apply, sprayVector_def, ← sCurvatureWith_apply] at hαp
      exact sub_eq_zero.mp hαp
    have h1 := DFunLike.congr_fun
      (heq.fderiv_eq.symm.trans (hfd_S.hasFDerivAt.clm_apply hasFDerivAt_snd).fderiv)
      (horizLift F x y u)
    have hx' := DFunLike.congr_fun ((hS_cd.differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prod_left x y)).fderiv u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hx'
    have hS_l : fderiv ℝ (Function.uncurry (sCurvatureWith σ F)) (x, y) (horizLift F x y u) =
        fderiv ℝ (fun z ↦ sCurvatureWith σ F z y) x u +
          fderiv ℝ (sCurvatureWith σ F x) y (-(nonlinearConn F x y u)) := by
      rw [show horizLift F x y u = (u, 0) + (0, -(nonlinearConn F x y u)) by
        ext i <;> simp [horizLift_apply], map_add]
      exact congrArg₂ (· + ·) hx'.symm
        (by rw [fderiv_sCurvatureWith_eq_comp_inr hU hF hσ_cd hσ_pos hx hy]; rfl)
    rw [hS_l] at h1; simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply, horizLift_apply] at h1
    rw [horizLift_apply]; linarith
  ext w; rw [fin1_eq w, curryLeft_apply_apply]
  change (horizExtDerivVertS σ F x y +
      (2 : ℝ) • adaptedTwoForm F (meanBerwaldCurvature F x y) x y) ![sprayVector F x y, w 0] = _
  rw [add_apply, horizExtDerivVertS_apply,
    smul_apply, adaptedTwoForm_apply, hG_vert, map_zero, zero_apply,
    show (sprayVector F x y).1 = y from rfl, meanBerwaldCurvature_apply_self_right hU hF hx hy,
    sub_zero, smul_zero, add_zero, ← hG_hor, heuler_diff (w 0).1]
  simp [eulerLagrangeSCurvatureWith, semiBasicOneForm_apply]

/-- **Characterization of Vanishing Euler--Lagrange $S$-Curvature (`χ = 0`).** -/
theorem eulerLagrangeSCurvatureWith_eq_zero_tfae (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) :
    List.TFAE
      [ ∀ x ∈ U, ∀ y ≠ 0, eulerLagrangeSCurvatureWith σ F x y = 0,
        ∀ x ∈ U, ∀ y ≠ 0, TauCeti.lieDerivForm (fun p ↦ sprayVector F p.1 p.2)
          (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) = 0,
        ∀ x ∈ U, ∀ y ≠ 0, horizExtDerivVertS σ F x y = 0,
        ∀ x ∈ U, ∀ y ≠ 0, extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) =
          (2 : ℝ) • adaptedTwoForm F (meanBerwaldCurvature F x y) x y ] := by
  tfae_have 1 ↔ 2 := forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ by
    rw [lieDerivForm_sprayVector_frolicherNijenhuisAlphaWith hU hF hσ_cd hσ_pos hx hy]
  tfae_have 3 ↔ 4 := forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ by
    rw [extDeriv_frolicherNijenhuisAlphaWith_eq hU hF hσ_cd hσ_pos hx hy, add_eq_right]
  tfae_have 3 → 2 := fun h3 x hx y hy ↦ by
    rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add
        ((contDiffAt_frolicherNijenhuisAlphaWith hU hF hσ_cd hσ_pos hx hy).differentiableAt
          (by simp))
        ((contDiffAt_sprayVector hU hF hx hy).differentiableAt (by simp)),
      (curryLeft_alpha_spray_eventuallyEq_zero hU hF hσ_cd hσ_pos hx hy).extDeriv_eq,
      extDeriv_zero_apply, add_zero,
        extDeriv_frolicherNijenhuisAlphaWith_eq hU hF hσ_cd hσ_pos hx hy]
    ext w; rw [fin1_eq w, curryLeft_apply_apply]
    change (horizExtDerivVertS σ F x y +
        (2 : ℝ) • adaptedTwoForm F (meanBerwaldCurvature F x y) x y) ![sprayVector F x y, w 0] = 0
    rw [h3 x hx y hy, zero_add, smul_apply, adaptedTwoForm_apply,
      show vertCovector F x y (sprayVector F x y) = 0 by
        simp [vertCovector_apply, sprayVector_def, hF.nonlinearConn_apply_self hU hx hy],
      map_zero, zero_apply, show (sprayVector F x y).1 = y from rfl,
      meanBerwaldCurvature_apply_self_right hU hF hx hy, sub_zero, smul_zero]
  tfae_have 1 → 3 := fun h1 x hx y hy ↦ by
    let S : T𝔼 n → ℝ := Function.uncurry (sCurvatureWith σ F)
    let dS := fderiv ℝ S; let d2S := fderiv ℝ dS
    have hS_cd : ∀ p ∈ U ×ˢ ({0}ᶜ : Set (𝔼 n)), ContDiffAt ℝ ∞ S p := fun p hp ↦
      contDiffAt_uncurry_sCurvatureWith hU hF hσ_cd hσ_pos hp.1 hp.2
    have hdS_xy := (hS_cd (x, y) ⟨hx, hy⟩).fderiv_right (m := ∞) (by simp)
    have hd2S_xy := hdS_xy.fderiv_right (m := ∞) (by simp)
    have hd2S_symm : ∀ p ∈ U ×ˢ ({0}ᶜ : Set (𝔼 n)), ∀ a b, d2S p a b = d2S p b a :=
      fun p hp ↦ (hS_cd p hp).isSymmSndFDerivAt (by simp) |>.eq
    have hG_fd : HasFDerivAt (fun w ↦ sprayVector F x w)
        ((ContinuousLinearMap.id ℝ (𝔼 n)).prod ((-2 : ℝ) • nonlinearConn F x y)) y := by
      have hG : HasFDerivAt (sprayCoeff F x) (nonlinearConn F x y) y := by
        rw [nonlinearConn_def]
        exact ((contDiffAt_sprayCoeff hU hF hx hy).comp y
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.hasFDerivAt
      exact (hasFDerivAt_id y).prodMk (hG.const_smul (-2 : ℝ))
    have hdiff : ∀ u v : 𝔼 n, fderiv ℝ d2S (x, y) (0, v) (sprayVector F x y) (0, u) +
        d2S (x, y) (horizLift F x y v) (0, u) - d2S (x, y) (0, nonlinearConn F x y v) (0, u) -
        d2S (x, y) (horizLift F x y u) (0, v) - d2S (x, y) (0, nonlinearConn F x y u) (0, v) =
          0 := by
      intro u v; let g : 𝔼 n → ℝ := fun w ↦ d2S (x, w) (sprayVector F x w) (0, u) - dS (x, w) (u, 0)
      have hg0 : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hy] with w hw
        have h0 := congrArg (fun φ ↦ φ ![(u, 0)]) (h1 x hx w hw)
        simp only [eulerLagrangeSCurvatureWith, semiBasicOneForm_apply, cons_val_zero,
          sub_apply, FunLike.coe_zero, Pi.zero_apply] at h0
        have hx' := DFunLike.congr_fun
          (((hS_cd (x, w) ⟨hx, hw⟩).differentiableAt (by simp)).hasFDerivAt.comp x
            (hasFDerivAt_prod_left x w)).fderiv u
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hx'
        change g w = 0
        rw [show g w = d2S (x, w) (sprayVector F x w) (0, u) - dS (x, w) (u, 0) from rfl,
          ← fderiv2_sCurvature_vert hU hF hσ_cd hσ_pos hx hw, ← hx']; exact h0
      have hd1 := ((hd2S_xy.differentiableAt (by simp)).hasFDerivAt.comp y
        (hasFDerivAt_prod_right x y)).clm_apply hG_fd
      have hd2 := (ContinuousLinearMap.apply ℝ ℝ (u, (0 : 𝔼 n))).hasFDerivAt.comp y
        ((hdS_xy.differentiableAt (by simp)).hasFDerivAt.comp y (hasFDerivAt_prod_right x y))
      have hg_fd : HasFDerivAt g _ y :=
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : 𝔼 n), u)).hasFDerivAt.comp y hd1).sub hd2
      have hgv : fderiv ℝ g y v = 0 := by rw [hg0.fderiv_eq, fderiv_zero]; rfl
      rw [hg_fd.fderiv] at hgv
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply,
        Function.comp_apply] at hgv
      have hv_split : (v, (-2 : ℝ) • nonlinearConn F x y v) =
          horizLift F x y v - (0, nonlinearConn F x y v) := by
            ext i <;> simp [horizLift_apply]; ring
      have hu_split : (u, (0 : 𝔼 n)) = horizLift F x y u + (0, nonlinearConn F x y u) := by
        ext i <;> simp [horizLift_apply]
      rw [hv_split, map_sub, sub_apply, hd2S_symm (x, y) ⟨hx, hy⟩ (0, v) (u, 0),
        hu_split, map_add, add_apply] at hgv; linarith
    have hd3S_symm : ∀ u v : 𝔼 n, fderiv ℝ d2S (x, y) (0, v) (sprayVector F x y) (0, u) =
        fderiv ℝ d2S (x, y) (0, u) (sprayVector F x y) (0, v) := by
      intro u v; let V₀ := sprayVector F x y; let ψ : T𝔼 n → ℝ := fun p ↦ dS p V₀
      have hψ_cd : ContDiffAt ℝ ∞ ψ (x, y) :=
        (ContinuousLinearMap.apply ℝ ℝ V₀).contDiff.contDiffAt.comp (x, y) hdS_xy
      have hdψ : fderiv ℝ ψ =ᶠ[𝓝 (x, y)] fun p ↦ d2S p V₀ := by
        filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
        have hfd : HasFDerivAt ψ _ p := (ContinuousLinearMap.apply ℝ ℝ V₀).hasFDerivAt.comp p
          (((hS_cd p hp).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
        exact ContinuousLinearMap.ext fun a ↦
          (DFunLike.congr_fun hfd.fderiv a).trans (hd2S_symm p hp a V₀)
      have hsymm := (hψ_cd.isSymmSndFDerivAt (by simp)).eq (0, v) (0,
        u); rw [hdψ.fderiv_eq] at hsymm
      let evalV₀ : (T𝔼 n →L[ℝ] T𝔼 n →L[ℝ] ℝ) →L[ℝ] (T𝔼 n →L[ℝ] ℝ) :=
        ContinuousLinearMap.apply ℝ (T𝔼 n →L[ℝ] ℝ) V₀
      have hfd := evalV₀.hasFDerivAt.comp (x, y) (hd2S_xy.differentiableAt (by simp)).hasFDerivAt
      rw [show (fun p ↦ d2S p V₀) = evalV₀ ∘ d2S from rfl, hfd.fderiv] at hsymm; exact hsymm
    ext w; rw [fin2_eq w, horizExtDerivVertS_apply,
      fderiv2_sCurvature_vert hU hF hσ_cd hσ_pos hx hy,
      fderiv2_sCurvature_vert hU hF hσ_cd hσ_pos hx hy]; change _ = 0
    have h12 := hdiff (w 1).1 (w 0).1; have h21 := hdiff (w 0).1 (w 1).1
    have h3s := hd3S_symm (w 1).1 (w 0).1; linarith
  tfae_finish

end FrolicherNijenhuisAlpha

/-! ### 2. Invariant Top Forms, Characteristic Polynomials, and Reeb Invariance -/

section InvariantFormsAndFirstIntegrals

variable {n : ℕ}

/-- Coordinate matrix `E_{ij}` of the mean Berwald curvature in the standard basis of `E`. -/
noncomputable def meanBerwaldMatrix (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j ↦ meanBerwaldCurvature F x y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

@[simp] theorem meanBerwaldMatrix_apply (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (i j : Fin n) :
    meanBerwaldMatrix F x y i j =
      meanBerwaldCurvature F x y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [meanBerwaldMatrix]; rfl

/-- Scaled mean Berwald endomorphism matrix `A = 2 F • (g⁻¹ * E)`. -/
noncomputable def scaledMeanBerwaldEndoMatrix (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (2 * F x y) • ((fundamentalMatrix (F x) y)⁻¹ * meanBerwaldMatrix F x y)

theorem scaledMeanBerwaldEndoMatrix_def (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    scaledMeanBerwaldEndoMatrix F x y =
      (2 * F x y) • ((fundamentalMatrix (F x) y)⁻¹ * meanBerwaldMatrix F x y) := by
  rw [scaledMeanBerwaldEndoMatrix]

/-- Characteristic polynomial coefficient `g_a(x, y)` of `A = 2 F • (g⁻¹ * E)`. -/
noncomputable def firstIntegralCharpolyCoeff (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (a : ℕ) : ℝ :=
  charpolyShiftCoeff (scaledMeanBerwaldEndoMatrix F x y) a

theorem firstIntegralCharpolyCoeff_def (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (a : ℕ) :
    firstIntegralCharpolyCoeff F x y a =
      charpolyShiftCoeff (scaledMeanBerwaldEndoMatrix F x y) a := by
  rw [firstIntegralCharpolyCoeff]

/-- Invariant `(2n - 1)`-form
`Ω_a = ((-1)^((n-1)(n-2)/2) / ((a-1)!(n-a)!)) d_J F ∧ (dd_J F)^(a-1) ∧ (dα)^(n-a)`. -/
noncomputable def invariantTopSphereForm (σ : 𝔼 n → ℝ) (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (a : ℕ) :
    T𝔼 n [⋀^Fin (2 * n - 1)]→L[ℝ] ℝ :=
  if _ : 1 ≤ a ∧ a ≤ n then
    (((-1 : ℝ) ^ ((n - 1) * (n - 2) / 2)) / (((a - 1).factorial : ℝ) * ((n - a).factorial : ℝ))) •
      castDeg (by omega : 1 + (2 * (a - 1) + 2 * (n - a)) = 2 * n - 1)
        ((hilbertOneForm F x y).wedge (((hilbertTwoForm F x y).wedgePow (a - 1)).wedge
          ((extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y)).wedgePow (n - a))))
  else 0

/-- Associated top bundle `2n`-form `Ω'_a = - F^(n-1) • (dF ∧ Ω_a)`. -/
noncomputable def invariantTopBundleForm (σ : 𝔼 n → ℝ) (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (a : ℕ) :
    T𝔼 n [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
  if _ : 1 ≤ n then
    -(F x y ^ (n - 1)) • castDeg (by omega : 1 + (2 * n - 1) = 2 * n)
      ((extDeriv (fun p ↦ constOfIsEmpty ℝ (T𝔼 n) (Fin 0) (F p.1 p.2))
        (x, y)).wedge (invariantTopSphereForm σ F x y a))
  else 0

/-- At `a = n ≥ 1`, `Ω_n` coincides with the contact volume form `Ω_F`. -/
theorem invariantTopSphereForm_self (σ : 𝔼 n → ℝ) (F : 𝔼 n → 𝔼 n → ℝ) (hn : 1 ≤ n) (x y : 𝔼 n) :
    invariantTopSphereForm σ F x y n = contactVolumeForm F x y := by
  rw [invariantTopSphereForm, contactVolumeForm_def hn]
  simp only [hn, le_rfl, and_self, ↓reduceDIte, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    mul_one]
  have hr : ∀ {k : ℕ} (hk : k = 0), ((hilbertTwoForm F x y).wedgePow (n - 1)).wedge
      ((extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y)).wedgePow k) =
      castDeg (by omega) ((hilbertTwoForm F x y).wedgePow (n - 1)) := by
    intro k hk; subst hk; ext w
    rw [wedge_def, pairedWedge_apply_zero_right, castDeg_apply]; simp [wedgePow_zero_apply]
  congr 1; ext v; rw [castDeg_apply, castDeg_apply, hr (Nat.sub_self n), wedge_castDeg_right]; rfl

variable {σ : 𝔼 n → ℝ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)} {x y : 𝔼 n}

private lemma scaledMeanBerwaldEndoMatrix_mulVec_self (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0) :
    scaledMeanBerwaldEndoMatrix F x y *ᵥ (fun i ↦ y i) = 0 := by
  have hE : meanBerwaldMatrix F x y *ᵥ (fun i ↦ y i) = 0 :=
    mat_mulVec_self_eq_zero (meanBerwaldCurvature_apply_self_right hU hF hx hy)
  rw [scaledMeanBerwaldEndoMatrix_def, smul_mulVec, ← mulVec_mulVec, hE, mulVec_zero, smul_zero]

/-- **Exterior Characteristic Polynomial Identity.** When `d_h d_J S_σ = 0`,
`P(Λ) • Ω'_F = ∑_{a=1}^n Λ^a • Ω'_a` for every `Λ : ℝ`. -/
theorem symplecticVolumeForm_charpoly_eq_wedge_sum (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hn : 1 ≤ n)
    (hx : x ∈ U) (hy : y ≠ 0) (hχ : horizExtDerivVertS σ F x y = 0) (Λ : ℝ) :
    (∑ a ∈ Finset.range (n + 1), firstIntegralCharpolyCoeff F x y a * Λ ^ (n - a)) •
        symplecticVolumeForm F x y =
      ∑ a : Fin n, Λ ^ (a.val + 1) • invariantTopBundleForm σ F x y (a.val + 1) := by
  let g := fundamentalMatrix (F x) y; let E_mat := meanBerwaldMatrix F x y
  let dα := extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y)
  have hdα : dα = (2 : ℝ) • adaptedTwoForm F (meanBerwaldCurvature F x y) x y := by
    rw [show dα = extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) from rfl,
      extDeriv_frolicherNijenhuisAlphaWith_eq hU hF hσ_cd hσ_pos hx hy, hχ, zero_add]
  have hmul : g * (scaledMeanBerwaldEndoMatrix F x y + Λ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (2 * F x y) • E_mat + Λ • g := by
    rw [mul_add, scaledMeanBerwaldEndoMatrix_def, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv g
        (isUnit_iff_ne_zero.mpr ((hF.2 x hx).fundamentalMatrix_posDef hy).det_pos.ne'),
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have hLHS : (∑ a ∈ Finset.range (n + 1), firstIntegralCharpolyCoeff F x y a * Λ ^ (n - a)) •
        symplecticVolumeForm F x y =
      (((-1 : ℝ) ^ (n * (n + 1) / 2)) / (n.factorial : ℝ)) •
        (F x y • (Λ • hilbertTwoForm F x y + dα) +
          Λ • (dFormF F x y).wedge (hilbertOneForm F x y)).wedgePow n := by
    simp_rw [firstIntegralCharpolyCoeff_def]
    rw [← det_add_smul_one_eq_sum_charpolyShiftCoeff, symplecticVolumeForm_eq_det_mul hU hF hx hy,
      smul_smul, mul_comm _ g.det, ← det_mul, hmul]
    have hB : adaptedTwoForm F
        ((2 * F x y) • meanBerwaldCurvature F x y + Λ • fundamentalTensor (F x) y) x y =
        F x y • (Λ • hilbertTwoForm F x y + dα) +
          Λ • (dFormF F x y).wedge (hilbertOneForm F x y) := by
      rw [adaptedTwoForm_add, adaptedTwoForm_smul, adaptedTwoForm_smul,
        ← symplecticTwoForm_eq_adaptedTwoForm hU hF hx hy, symplecticTwoForm_eq hU hF hx hy, hdα]
      simp only [smul_add, smul_smul]; module
    rw [← hB, wedgePow_adaptedTwoForm_eq_det_smul]
    exact congrArg (· • coordVolumeForm n) (congrArg det
      (Matrix.ext fun i j ↦ by simp [E_mat, g, meanBerwaldMatrix_apply, fundamentalMatrix_def]))
  have hγ0 : (F x y • (Λ • hilbertTwoForm F x y + dα)).wedgePow n = 0 := by
    rw [wedgePow_smul]
    have hη : Λ • hilbertTwoForm F x y + dα =
        adaptedTwoForm F (Λ • ((F x y)⁻¹ • angularTensor (F x) y) +
          (2 : ℝ) • meanBerwaldCurvature F x y) x y := by
      rw [hilbertTwoForm_eq_adaptedTwoForm hU hF hx hy, hdα, ← adaptedTwoForm_smul,
        ← adaptedTwoForm_smul, ← adaptedTwoForm_add]
    rw [hη, adaptedTwoForm_wedgePow_eq_zero_of_apply_self F _ hy fun u ↦ by
      simp [(hF.2 x hx).angularTensor_apply_self_right hy u,
        meanBerwaldCurvature_apply_self_right hU hF hx hy u], smul_zero]
  rw [hLHS, wedgePow_add_rankOne_eq hn _ (dFormF F x y) (hilbertOneForm F x y) Λ hγ0, wedgePow_smul,
    wedge_smul_right, castDeg_smul, wedgePow_add, ContinuousAlternatingMap.wedge_sum_right,
    castDeg_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj1 : 1 ≤ j.val + 1 := by omega
  have hj2 : j.val + 1 ≤ m + 1 := by omega
  rw [invariantTopBundleForm, invariantTopSphereForm]
  simp only [hn, hj1, hj2, and_self, ↓reduceDIte, Nat.add_sub_cancel,
    wedge_smul_right, wedgePow_smul, wedge_smul_left, castDeg_smul, smul_smul]
  have hw_aux : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
      {h1 : 2 + 2 * (m + 1 - 1) = 2 * (m + 1)} {h2 : 2 * a₁ + 2 * b₁ = 2 * (m + 1 - 1)}
      (h3 : 1 + (2 * (m + 1) - 1) = 2 * (m + 1)) (h4 : 1 + (2 * a₂ + 2 * b₂) = 2 * (m + 1) - 1),
      castDeg h1 (((dFormF F x y).wedge (hilbertOneForm F x y)).wedge
        (castDeg h2 (((hilbertTwoForm F x y).wedgePow a₁).wedge (dα.wedgePow b₁)))) =
      castDeg h3 ((dFormF F x y).wedge (castDeg h4 ((hilbertOneForm F x y).wedge
        (((hilbertTwoForm F x y).wedgePow a₂).wedge (dα.wedgePow b₂))))) := by
    intro a₁ a₂ b₁ b₂ ha hb; subst ha; subst hb; intros
    ext v; rw [castDeg_apply, castDeg_apply, wedge_castDeg_right, wedge_castDeg_right, wedge_assoc]
    rfl
  rw [hw_aux (by omega : j.val = j.val + 1 - 1)
    (by omega : m + 1 - 1 - j.val = m + 1 - (j.val + 1)) (by omega) (by omega)]
  congr 1
  have hch : (m.choose j.val : ℝ) * (j.val.factorial : ℝ) * ((m - j.val).factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hjf : (j.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdjf : ((m - j.val).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show m + 1 + 1 = m + 2 by omega, neg_one_pow_tri_succ, Nat.factorial_succ, Nat.cast_mul,
    pow_succ, show m + 1 - 2 = m - 1 by omega, show m + 1 - (j.val + 1) = m - j.val by omega]
  field_simp [hm1, hmf, hjf, hdjf]; rw [← hch]; ring

/-- Individual top bundle form identity: `Ω'_a = g_{n - a} • Ω'_F`. -/
theorem invariantTopBundleForm_eq_charpolyShiftCoeff_smul (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hn : 1 ≤ n) {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) (hx : x ∈ U) (hy : y ≠ 0)
    (hχ : horizExtDerivVertS σ F x y = 0) :
    invariantTopBundleForm σ F x y a =
      firstIntegralCharpolyCoeff F x y (n - a) • symplecticVolumeForm F x y := by
  ext v
  let P : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    C (firstIntegralCharpolyCoeff F x y k * symplecticVolumeForm F x y v) * X ^ (n - k)
  let Q : ℝ[X] := ∑ j : Fin n, C (invariantTopBundleForm σ F x y (j.val + 1) v) * X ^ (j.val + 1)
  have hPQ : P = Q := Polynomial.funext fun Λ ↦ by
    have h := congrArg (fun φ ↦ φ v)
      (symplecticVolumeForm_charpoly_eq_wedge_sum hU hF hσ_cd hσ_pos hn hx hy hχ Λ)
    simp only [smul_apply, sum_apply,
      smul_eq_mul, Finset.sum_mul] at h
    change (evalRingHom Λ) P = (evalRingHom Λ) Q
    simp only [P, Q, map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
    exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
      (h.trans (Finset.sum_congr rfl fun _ _ ↦ by ring))
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff a) hPQ
  simp only [P, Q, poly_finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero] at hc
  rw [Finset.sum_eq_single (n - a)
      (fun k hk hne ↦ by rw [ite_eq_right_iff]; intro h; rw [Finset.mem_range] at hk; omega)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
    Finset.sum_eq_single (⟨a - 1, by omega⟩ : Fin n)
      (fun j _ hne ↦ by
        have : j.val ≠ a - 1 := fun h ↦ hne (Fin.ext h)
        rw [ite_eq_right_iff]; intro; omega)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hc
  simp only [show n - (n - a) = a by omega, show a - 1 + 1 = a by omega, ↓reduceIte] at hc
  exact hc.symm

/-- **Invariant Top Sphere Form Identity.** When `d_h d_J S_σ = 0`, `Ω_a = g_{n - a} • Ω_F`
for `1 ≤ a ≤ n`. -/
theorem invariantTopSphereForm_eq_charpolyShiftCoeff_smul (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hn : 1 ≤ n) {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) (hx : x ∈ U) (hy : y ≠ 0)
    (hχ : horizExtDerivVertS σ F x y = 0) :
    invariantTopSphereForm σ F x y a =
      firstIntegralCharpolyCoeff F x y (n - a) • contactVolumeForm F x y := by
  have hFne : F x y ≠ 0 := ne_of_gt ((hF.2 x hx).2.2.1 y hy)
  have hcur : ∀ m (hm : 2 * n - 1 = m + 1),
      (castDeg hm (invariantTopSphereForm σ F x y a)).curryLeft (liouvilleVector x y) = 0 := by
    intro m hm; rw [invariantTopSphereForm]; simp only [ha1, han, and_self, ↓reduceDIte]
    rw [castDeg_smul, curryLeft_smul, smul_apply, castDeg_castDeg]
    obtain rfl : m = 2 * (a - 1) + 2 * (n - a) := by omega
    rw [curryLeft_wedge_one _ _ _ (curryLeft_wedge_eq_zero _ _ _
      (curryLeft_wedgePow_eq_zero _ _ fun w ↦ by
        rw [hilbertTwoForm_eq_adaptedTwoForm hU hF hx hy, adaptedTwoForm_apply]
        simp [liouvilleVector_def, vertCovector_apply,
          (hF.2 x hx).angularTensor_apply_self_left hy])
      (curryLeft_wedgePow_eq_zero _ _ fun w ↦ by
        rw [extDeriv_frolicherNijenhuisAlphaWith_eq hU hF hσ_cd hσ_pos hx hy, hχ, zero_add,
          smul_apply, adaptedTwoForm_apply]
        simp [liouvilleVector_def, vertCovector_apply,
          meanBerwaldCurvature_apply_self_left hU hF hx hy]))]
    simp [liouvilleVector_def]
  have hbun := congrArg (fun θ ↦ -((F x y ^ n)⁻¹) •
      (castDeg (by omega : 2 * n = (2 * n - 1) + 1) θ).curryLeft (liouvilleVector x y))
    (invariantTopBundleForm_eq_charpolyShiftCoeff_smul hU hF hσ_cd hσ_pos hn ha1 han hx hy hχ)
  rw [castDeg_smul, curryLeft_smul, smul_apply, smul_comm,
    ← contactVolumeForm_eq_neg_inv_pow_curryLeft_symplecticVolumeForm hU hF hn hx hy,
    invariantTopBundleForm] at hbun
  simp only [hn, ↓reduceDIte] at hbun
  rw [castDeg_smul, curryLeft_smul, smul_apply, smul_smul, castDeg_castDeg,
    curryLeft_wedge_one (dFormF F x y) (invariantTopSphereForm σ F x y a)
      (liouvilleVector x y) hcur,
    dFormF_liouville hU hF hx hy, smul_smul] at hbun
  have hp : F x y ^ (n - 1) * F x y = F x y ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rwa [show -((F x y ^ n)⁻¹) * -(F x y ^ (n - 1)) * F x y = 1 by field_simp [hFne]; linarith [hp],
    one_smul] at hbun

/-- **Bordered Determinant Formula for `g_{n - 1}`.** For `n ≥ 1`,
`det(g) * g_{n - 1} = -det(rankOneBorderedMatrix (2 F E) ℓ ℓ 0)`. -/
theorem firstIntegralCharpolyCoeff_sub_one_eq_neg_borderedDet (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hn : 1 ≤ n) (hx : x ∈ U) (hy : y ≠ 0) :
    (fundamentalMatrix (F x) y).det * firstIntegralCharpolyCoeff F x y (n - 1) =
      -(rankOneBorderedMatrix ((2 * F x y) • meanBerwaldMatrix F x y)
        (fun i ↦ fderiv ℝ (F x) y (EuclideanSpace.single i 1))
        (fun i ↦ fderiv ℝ (F x) y (EuclideanSpace.single i 1)) 0).det := by
  let g := fundamentalMatrix (F x) y; let E2 := (2 * F x y) • meanBerwaldMatrix F x y
  let ℓ : Fin n → ℝ := fun i ↦ fderiv ℝ (F x) y (stdVec i)
  let H : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦ angularTensor (F x) y (stdVec i) (stdVec j)
  have hFne : F x y ≠ 0 := ne_of_gt ((hF.2 x hx).2.2.1 y hy)
  have hg_eq : g = H + of fun i j ↦ ℓ i * ℓ j := by
    ext i j
    simp only [g, H, ℓ, fundamentalMatrix_def, Matrix.add_apply, of_apply, angularTensor_apply]
    have hs : ∀ u, fundamentalTensor (F x) y y u = F x y * fderiv ℝ (F x) y u := fun u ↦ by
      rw [(hF.2 x hx).fundamentalTensor_apply_self_left hy,
        fderiv_halfSq_eq_mul_fderiv_F (hF.2 x hx) hy]; rfl
    rw [hs, hs]; field_simp [hFne]; ring
  have hH_y : H *ᵥ (fun i ↦ y i) = 0 :=
    mat_mulVec_self_eq_zero ((hF.2 x hx).angularTensor_apply_self_right hy)
  have hE2_y : E2 *ᵥ (fun i ↦ y i) = 0 := by
    rw [show E2 *ᵥ (fun i ↦ y i) = (2 * F x y) • (meanBerwaldMatrix F x y *ᵥ (fun i ↦ y i)) from
        smul_mulVec _ _ _,
      show meanBerwaldMatrix F x y *ᵥ (fun i ↦ y i) = 0 from
        mat_mulVec_self_eq_zero (meanBerwaldCurvature_apply_self_right hU hF hx hy), smul_zero]
  have hgn0 : firstIntegralCharpolyCoeff F x y n = 0 :=
    charpolyShiftCoeff_self_eq_zero_of_mulVec_eq_zero
      (fun h ↦ hy (by ext i; exact congrFun h i))
        (scaledMeanBerwaldEndoMatrix_mulVec_self hU hF hx hy)
  have hpoly : ∀ Λ : ℝ, Λ ≠ 0 →
      g.det * ∑ a ∈ Finset.range n, firstIntegralCharpolyCoeff F x y a * Λ ^ (n - 1 - a) =
        -(rankOneBorderedMatrix (E2 + Λ • H) ℓ ℓ 0).det := fun Λ hΛ ↦ by
    have hmul : g * (scaledMeanBerwaldEndoMatrix F x y + Λ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        E2 + Λ • g := by
      rw [mul_add, scaledMeanBerwaldEndoMatrix_def, Matrix.mul_smul, ← Matrix.mul_assoc,
        mul_nonsing_inv g
          (isUnit_iff_ne_zero.mpr ((hF.2 x hx).fundamentalMatrix_posDef hy).det_pos.ne'),
        Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    have hdet_sum : (scaledMeanBerwaldEndoMatrix F x y + Λ • (1 : Matrix (Fin n) (Fin n) ℝ)).det =
        ∑ a ∈ Finset.range (n + 1), firstIntegralCharpolyCoeff F x y a * Λ ^ (n - a) := by
      simp_rw [firstIntegralCharpolyCoeff_def]; exact det_add_smul_one_eq_sum_charpolyShiftCoeff _ Λ
    have h1 : (E2 + Λ • g).det = g.det *
        (Λ * ∑ a ∈ Finset.range n, firstIntegralCharpolyCoeff F x y a * Λ ^ (n - 1 - a)) := by
      rw [← hmul, det_mul, hdet_sum, Finset.sum_range_succ, hgn0, zero_mul, add_zero]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_range] at ha; rw [show n - a = (n - 1 - a) + 1 by omega, pow_succ]; ring
    have h2 : E2 + Λ • g = (E2 + Λ • H) + of fun i j ↦ (Λ * ℓ i) * ℓ j := by
      rw [hg_eq, smul_add, ← add_assoc]; congr 1; ext i j; simp [mul_assoc]
    have hker : (E2 + Λ • H) *ᵥ (fun i ↦ y i) = 0 := by
      rw [add_mulVec, hE2_y, smul_mulVec, hH_y, smul_zero, add_zero]
    have h3 := borderedDet_eq_neg_det_add_mulVec
      (fun h ↦ hy (by ext i; exact congrFun h i)) hker (fun i ↦ Λ * ℓ i) ℓ
    have hcol : rankOneBorderedMatrix (E2 + Λ • H) (fun i ↦ Λ * ℓ i) ℓ 0 =
        (rankOneBorderedMatrix (E2 + Λ • H) ℓ ℓ 0).updateCol (Sum.inr 0)
          (Λ • fun i ↦ rankOneBorderedMatrix (E2 + Λ • H) ℓ ℓ 0 i (Sum.inr 0)) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        (try fin_cases i) <;> (try fin_cases j) <;>
        simp [rankOneBorderedMatrix_def, updateCol_ne, updateCol_self]
    rw [hcol, det_updateCol_smul, updateCol_eq_self] at h3; rw [← h2, h1] at h3
    exact mul_left_cancel₀ hΛ (by linarith)
  have hc1 : Continuous (fun Λ : ℝ ↦
      g.det * ∑ a ∈ Finset.range n, firstIntegralCharpolyCoeff F x y a * Λ ^ (n - 1 - a)) := by
    fun_prop
  have hc2 : Continuous (fun Λ : ℝ ↦ -(rankOneBorderedMatrix (E2 + Λ • H) ℓ ℓ 0).det) := by
    refine continuous_iff_continuousAt.mpr fun Λ₀ ↦ ContinuousAt.neg ?_
    have heq : (fun Λ : ℝ ↦ (rankOneBorderedMatrix (E2 + Λ • H) ℓ ℓ 0).det) = fun Λ ↦
        (reindex (finSumFinEquiv (m := n) (n := 1)) (finSumFinEquiv (m := n) (n := 1))
          (rankOneBorderedMatrix (E2 + Λ • H) ℓ ℓ 0)).det :=
            funext fun Λ ↦ (det_reindex_self _ _).symm
    rw [heq]; refine (contDiffAt_matrix_det fun i j ↦ ?_).continuousAt
    simp only [reindex_apply, submatrix_apply]
    rcases (finSumFinEquiv (m := n) (n := 1)).symm i with a | a <;>
      rcases (finSumFinEquiv (m := n) (n := 1)).symm j with b | b
    · simp only [rankOneBorderedMatrix_def, fromBlocks_apply₁₁, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    · simp only [rankOneBorderedMatrix_def, fromBlocks_apply₁₂, of_apply]; exact contDiffAt_const
    · simp only [rankOneBorderedMatrix_def, fromBlocks_apply₂₁, of_apply]; exact contDiffAt_const
    · simp only [rankOneBorderedMatrix_def, fromBlocks_apply₂₂, of_apply]; exact contDiffAt_const
  have h0 := congrFun (Continuous.ext_on (dense_compl_singleton 0) hc1 hc2 fun Λ hΛ ↦ hpoly Λ hΛ) 0
  rw [zero_smul, add_zero, Finset.sum_eq_single (n - 1)
    (fun a ha hne ↦ by rw [Finset.mem_range] at ha; rw [zero_pow (by omega), mul_zero])
    (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), Nat.sub_self, pow_zero, mul_one] at h0
  exact h0

private lemma contDiffAt_extDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} {θ : V → V [⋀^Fin k]→L[ℝ] ℝ} {p : V} (hθ : ContDiffAt ℝ ∞ θ p) :
    ContDiffAt ℝ ∞ (extDeriv θ) p :=
  ((alternatizeUncurryFinCLM ℝ V ℝ (n := k)).contDiff.contDiffAt.comp p
    (hθ.fderiv_right (m :=
      ∞) (by simp))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma contDiffAt_wedge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} {θ : V → V [⋀^Fin k]→L[ℝ] ℝ} {η : V → V [⋀^Fin l]→L[ℝ] ℝ} {p : V}
    (hθ : ContDiffAt ℝ ∞ θ p) (hη : ContDiffAt ℝ ∞ η p) :
    ContDiffAt ℝ ∞ (fun q ↦ (θ q).wedge (η q)) p := by
  simp_rw [wedge_def]; exact ContDiffAt.pairedWedge contDiffAt_const hθ hη

private lemma contDiffAt_castDeg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (h : k = l) {θ : V → V [⋀^Fin k]→L[ℝ] ℝ} {p : V} (hθ : ContDiffAt ℝ ∞ θ p) :
    ContDiffAt ℝ ∞ (fun q ↦ castDeg h (θ q)) p := by subst h; exact hθ

private lemma extDeriv_castDeg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (h : k = l) (θ : V → V [⋀^Fin k]→L[ℝ] ℝ) (p : V) :
    extDeriv (fun q ↦ castDeg h (θ q)) p = castDeg (congrArg (· + 1) h) (extDeriv θ p) := by
  subst h; rfl

private lemma contDiffAt_wedgePow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} {η : V → V [⋀^Fin k]→L[ℝ] ℝ} {p : V} (hη : ContDiffAt ℝ ∞ η p) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun q ↦ (η q).wedgePow m) p := by
  induction m with
  | zero =>
    rw [show (fun q ↦ (η q).wedgePow 0) = fun _ ↦ (η p).wedgePow 0 from funext fun q ↦ by
      ext w; simp [wedgePow_zero_apply]]
    exact contDiffAt_const
  | succ r ih => simp_rw [wedgePow_succ]; exact ContDiffAt.pairedWedge contDiffAt_const ih hη

private lemma extDeriv_wedgePow_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : V → V [⋀^Fin 2]→L[ℝ] ℝ} {p : V} (hη : ContDiffAt ℝ ∞ η p)
    (hclosed : extDeriv η p = 0) (m : ℕ) : extDeriv (fun q ↦ (η q).wedgePow m) p = 0 := by
  induction m with
  | zero =>
    rw [show (fun q ↦ (η q).wedgePow 0) = fun _ ↦ (η p).wedgePow 0 from funext fun q ↦ by
      ext w; simp [wedgePow_zero_apply], extDeriv, fderiv_const_apply]
    exact map_zero (alternatizeUncurryFinCLM ℝ V ℝ)
  | succ r ih =>
    ext v; simp_rw [wedgePow_succ]
    rw [TauCeti.extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        ((contDiffAt_wedgePow hη r).differentiableAt (by simp)) (hη.differentiableAt (by simp)),
      ih, hclosed, pairedWedge_zero_left, pairedWedge_zero_right]; simp

private lemma curryLeft_hilbertTwoForm_reeb (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : (hilbertTwoForm F x y).curryLeft (reebVector F x y) = 0 := by
  ext w; rw [curryLeft_apply_apply, vecCons_fin1, hilbertTwoForm_eq_adaptedTwoForm hU hF hx hy,
    adaptedTwoForm_apply]
  have hRv : vertCovector F x y (reebVector F x y) = 0 := by
    simp [reebVector_def, vertCovector_apply, sprayVector_def,
      hF.nonlinearConn_apply_self hU hx hy]
  change _ = 0; rw [hRv, map_zero, zero_apply, zero_sub, neg_eq_zero]
  simp [reebVector_def, sprayVector_def, (hF.2 x hx).angularTensor_apply_self_right hy]

/-- The Hilbert `1`-form is Reeb-invariant: `L_R (d_J F) = 0`. -/
theorem lieDerivForm_reebVector_hilbertOneForm_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0) :
    TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
      (fun p ↦ hilbertOneForm F p.1 p.2) (x, y) = 0 := by
  rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add
      ((contDiffAt_hilbertOneForm hU hF hx hy).differentiableAt (by simp))
      ((contDiffAt_reebVector hU hF hx hy).differentiableAt (by simp))]
  have hcur1 : (fun p : T𝔼 n ↦ (hilbertOneForm F p.1 p.2).curryLeft (reebVector F p.1 p.2)) =ᶠ[𝓝 (x,
    y)]
      fun _ ↦ constOfIsEmpty ℝ (T𝔼 n) (Fin 0) (1 : ℝ) := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
    ext w; rw [curryLeft_apply_apply, vecCons_fin0, hilbertOneForm_apply]
    simp only [reebVector_def, sprayVector_def, Prod.smul_fst, map_smul, smul_eq_mul,
      fderiv_F_apply_self (hF.2 p.1 hp.1) hp.2,
      inv_mul_cancel₀ ((hF.2 p.1 hp.1).2.2.1 p.2 hp.2).ne',
      ContinuousAlternatingMap.constOfIsEmpty_apply]
  have hd_const : extDeriv (fun _ : T𝔼 n ↦ constOfIsEmpty ℝ (T𝔼 n) (Fin 0) (1 : ℝ)) (x, y) = 0 := by
    ext v; rw [fin1_eq v, extDeriv_constOfIsEmpty_apply, fderiv_const_apply]; rfl
  rw [hcur1.extDeriv_eq, hd_const, ← hilbertTwoForm_def,
    curryLeft_hilbertTwoForm_reeb hU hF hx hy, add_zero]

/-- The Hilbert `2`-form is Reeb-invariant: `L_R (dd_J F) = 0`. -/
theorem lieDerivForm_reebVector_hilbertTwoForm_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0) :
    TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
      (fun p ↦ hilbertTwoForm F p.1 p.2) (x, y) = 0 := by
  have h1 := contDiffAt_hilbertOneForm hU hF hx hy
  have hh2 : (fun p : T𝔼 n ↦ hilbertTwoForm F p.1 p.2) =
      extDeriv (fun p ↦ hilbertOneForm F p.1 p.2) := funext fun p ↦ hilbertTwoForm_def F p.1 p.2
  rw [hh2, TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add
      ((contDiffAt_extDeriv h1).differentiableAt (by simp))
      ((contDiffAt_reebVector hU hF hx hy).differentiableAt (by simp)),
    extDeriv_extDeriv_apply h1 (by simp)]
  simp only [curryLeft_zero, zero_apply, zero_add]
  have hcur0 : (fun p : T𝔼 n ↦ (extDeriv (fun q ↦ hilbertOneForm F q.1 q.2) p).curryLeft
      (reebVector F p.1 p.2)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
    rw [← hilbertTwoForm_def]; exact curryLeft_hilbertTwoForm_reeb hU hF hp.1 hp.2
  rw [hcur0.extDeriv_eq, extDeriv_zero_apply]

/-- When `δ_G S_σ = 0`, the Frölicher--Nijenhuis `1`-form `α` is Reeb-invariant: `L_R α = 0`. -/
theorem lieDerivForm_reebVector_frolicherNijenhuisAlphaWith_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, eulerLagrangeSCurvatureWith σ F z w = 0) (hx : x ∈ U) (hy : y ≠ 0) :
    TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
      (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) = 0 := by
  have hdα_all : ∀ z ∈ U, ∀ w ≠
    0, extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (z, w) =
      (2 : ℝ) • adaptedTwoForm F (meanBerwaldCurvature F z w) z w :=
    ((eulerLagrangeSCurvatureWith_eq_zero_tfae hU hF hσ_cd hσ_pos).out 1 4).mp hχ
  rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add
      ((contDiffAt_frolicherNijenhuisAlphaWith hU hF hσ_cd hσ_pos hx hy).differentiableAt (by simp))
      ((contDiffAt_reebVector hU hF hx hy).differentiableAt (by simp))]
  have hcur0 : (fun p : T𝔼 n ↦
      (frolicherNijenhuisAlphaWith σ F p.1 p.2).curryLeft (reebVector F p.1 p.2)) =ᶠ[𝓝 (x,
        y)] 0 := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
    ext w; rw [curryLeft_apply_apply, vecCons_fin0, reebVector_def,
      show ![(F p.1 p.2)⁻¹ • sprayVector F p.1 p.2] =
          Function.update ![sprayVector F p.1 p.2] 0 ((F p.1 p.2)⁻¹ • sprayVector F p.1 p.2) from
        funext fun i ↦ by fin_cases i; rfl,
      ContinuousAlternatingMap.map_update_smul,
      show Function.update ![sprayVector F p.1 p.2] 0 (sprayVector F p.1 p.2) =
          ![sprayVector F p.1 p.2] from funext fun i ↦ by fin_cases i; rfl,
      frolicherNijenhuisAlphaWith_interior_spray hU hF hσ_cd hσ_pos hp.1 hp.2, smul_zero]; rfl
  rw [hcur0.extDeriv_eq, extDeriv_zero_apply, add_zero, hdα_all x hx y hy]
  ext w; rw [curryLeft_apply_apply, vecCons_fin1, smul_apply,
    adaptedTwoForm_apply, show vertCovector F x y (reebVector F x y) = 0 by
      simp [reebVector_def, vertCovector_apply, sprayVector_def,
        hF.nonlinearConn_apply_self hU hx hy],
    map_zero, zero_apply, show (reebVector F x y).1 = (F x y)⁻¹ • y from rfl, map_smul,
    meanBerwaldCurvature_apply_self_right hU hF hx hy, smul_zero, sub_zero, smul_zero]; rfl

/-- **Reeb Invariance of Invariant Top Forms.** When `δ_G S_σ = 0`, `L_R Ω_a = 0` for
`1 ≤ a ≤ n`. -/
theorem lieDerivForm_reebVector_invariantTopSphereForm_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hn : 1 ≤ n) {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, eulerLagrangeSCurvatureWith σ F z w = 0) (hx : x ∈ U) (hy : y ≠ 0) :
    TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
      (fun p ↦ invariantTopSphereForm σ F p.1 p.2 a) (x, y) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdα_all : ∀ z ∈ U, ∀ w ≠ 0,
      extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (z, w) =
        (2 : ℝ) • adaptedTwoForm F (meanBerwaldCurvature F z w) z w :=
    ((eulerLagrangeSCurvatureWith_eq_zero_tfae hU hF hσ_cd hσ_pos).out 1 4).mp hχ
  have ha : 1 ≤ a ∧ a ≤ m + 1 := ⟨ha1, han⟩
  have h1_cd := contDiffAt_hilbertOneForm hU hF hx hy
  have hα_cd := contDiffAt_frolicherNijenhuisAlphaWith hU hF hσ_cd hσ_pos hx hy
  have hh2_eq : (fun p : T𝔼 (m + 1) ↦ hilbertTwoForm F p.1 p.2) =
      extDeriv (fun p ↦ hilbertOneForm F p.1 p.2) := funext fun p ↦ hilbertTwoForm_def F p.1 p.2
  have h2_cd : ContDiffAt ℝ ∞ (fun p : T𝔼 (m + 1) ↦ hilbertTwoForm F p.1 p.2) (x, y) := by
    rw [hh2_eq]; exact contDiffAt_extDeriv h1_cd
  have hdα_cd := contDiffAt_extDeriv hα_cd
  let ψ : T𝔼 (m + 1) → T𝔼 (m + 1) [⋀^Fin (2 * (a - 1) + 2 * (m + 1 - a))]→L[ℝ] ℝ :=
    fun p ↦ ((hilbertTwoForm F p.1 p.2).wedgePow (a - 1)).wedge
      ((extDeriv (fun q ↦ frolicherNijenhuisAlphaWith σ F q.1 q.2) p).wedgePow (m + 1 - a))
  have hψ_cd : ContDiffAt ℝ ∞ ψ (x, y) :=
    contDiffAt_wedge (contDiffAt_wedgePow h2_cd (a - 1))
      (contDiffAt_wedgePow hdα_cd (m + 1 - a))
  have hdψ : extDeriv ψ (x, y) = 0 := by
    ext v; have hψ_eq : ψ = fun p ↦ pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((hilbertTwoForm F p.1 p.2).wedgePow (a - 1))
        ((extDeriv (fun q ↦ frolicherNijenhuisAlphaWith σ F q.1 q.2) p).wedgePow (m + 1 - a)) :=
      funext fun p ↦ wedge_def _ _
    have hd2_0 : extDeriv (fun p : T𝔼 (m + 1) ↦ hilbertTwoForm F p.1 p.2) (x, y) = 0 := by
      rw [hh2_eq]; exact extDeriv_extDeriv_apply h1_cd (by simp)
    rw [hψ_eq, TauCeti.extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        ((contDiffAt_wedgePow h2_cd (a - 1)).differentiableAt (by simp))
        ((contDiffAt_wedgePow hdα_cd (m + 1 - a)).differentiableAt (by simp)),
      extDeriv_wedgePow_eq_zero h2_cd hd2_0,
      extDeriv_wedgePow_eq_zero hdα_cd (extDeriv_extDeriv_apply hα_cd (by simp)),
      pairedWedge_zero_left, pairedWedge_zero_right]; simp
  let c : ℝ := ((-1 : ℝ) ^ ((m + 1 - 1) * (m + 1 - 2) / 2)) /
    (((a - 1).factorial : ℝ) * ((m + 1 - a).factorial : ℝ))
  have hdeg : 1 + (2 * (a - 1) + 2 * (m + 1 - a)) = 2 * m + 1 := by omega
  have hΩ_eq : (fun p : T𝔼 (m + 1) ↦ invariantTopSphereForm σ F p.1 p.2 a) =
      fun p ↦ c • castDeg hdeg ((hilbertOneForm F p.1 p.2).wedge (ψ p)) :=
    funext fun p ↦ by simp [invariantTopSphereForm, ha, c, ψ]
  have hcast_cd : ContDiffAt ℝ ∞
      (fun p : T𝔼 (m + 1) ↦ c • castDeg hdeg ((hilbertOneForm F p.1 p.2).wedge (ψ p))) (x, y) :=
    (contDiffAt_const (c := c)).smul (contDiffAt_castDeg hdeg (contDiffAt_wedge h1_cd hψ_cd))
  rw [hΩ_eq, TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add (hcast_cd.differentiableAt (by simp))
      ((contDiffAt_reebVector hU hF hx hy).differentiableAt (by simp))]
  have hdΩ : extDeriv (fun p ↦ c • castDeg hdeg ((hilbertOneForm F p.1 p.2).wedge (ψ p))) (x, y) =
    0 := by
    rw [show (fun p ↦ c • castDeg hdeg ((hilbertOneForm F p.1 p.2).wedge (ψ p))) =
        c • fun p ↦ castDeg hdeg ((hilbertOneForm F p.1 p.2).wedge (ψ p)) from rfl,
      extDeriv_smul, extDeriv_castDeg]
    suffices h0 : castDeg (by omega : 2 * m + 1 + 1 = 2 * (m + 1)) (castDeg (congrArg (· + 1) hdeg)
        (extDeriv (fun p ↦ (hilbertOneForm F p.1 p.2).wedge (ψ p)) (x, y))) = 0 by
      have h0' : castDeg (congrArg (· + 1) hdeg)
          (extDeriv (fun p ↦ (hilbertOneForm F p.1 p.2).wedge (ψ p)) (x, y)) = 0 := by
        ext v
        have hv := congrArg (fun φ ↦ φ (v ∘ Fin.cast (by omega))) h0
        rw [castDeg_apply, castDeg_apply] at hv
        rw [castDeg_apply]
        exact (congrArg _ (funext fun i ↦ rfl)).trans hv
      rw [h0', smul_zero]
    refine topForm_eq_zero_of_curryLeft_liouville_eq_zero hn hy ?_
    have hdw : extDeriv (fun p ↦ (hilbertOneForm F p.1 p.2).wedge (ψ p)) (x, y) =
        castDeg (by omega) ((hilbertTwoForm F x y).wedge (ψ (x, y))) := by
      ext v; have hw_eq : (fun p ↦ (hilbertOneForm F p.1 p.2).wedge (ψ p)) = fun p ↦
          pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (hilbertOneForm F p.1 p.2) (ψ p) := funext fun p ↦ wedge_def _ _
      rw [hw_eq, TauCeti.extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (h1_cd.differentiableAt (by simp)) (hψ_cd.differentiableAt (by simp)), hdψ,
        pairedWedge_zero_right]
      simp [hilbertTwoForm_def, wedge_def, castDeg_apply]
    rw [hdw, castDeg_castDeg, castDeg_castDeg, castDeg_castDeg]
    have hdα_at := hdα_all x hx y hy
    exact curryLeft_wedge_eq_zero (hilbertTwoForm F x y) (ψ (x, y)) (0, y)
      (fun k hk ↦ by
        obtain rfl : k = 1 := by omega
        ext w
        rw [curryLeft_apply_apply, castDeg_apply,
          show vecCons (0, y) w ∘ Fin.cast rfl = ![(0, y), w 0] from fin2_eq _,
          hilbertTwoForm_eq_adaptedTwoForm hU hF hx hy, adaptedTwoForm_apply]
        simp [vertCovector_apply, (hF.2 x hx).angularTensor_apply_self_left hy])
      (curryLeft_wedge_eq_zero _ _ _
        (curryLeft_wedgePow_eq_zero _ _ fun w ↦ by
          rw [hilbertTwoForm_eq_adaptedTwoForm hU hF hx hy, adaptedTwoForm_apply]
          simp [vertCovector_apply, (hF.2 x hx).angularTensor_apply_self_left hy])
        (curryLeft_wedgePow_eq_zero _ _ fun w ↦ by
          rw [hdα_at, smul_apply, adaptedTwoForm_apply]
          simp [vertCovector_apply, meanBerwaldCurvature_apply_self_left hU hF hx hy]))
      (2 * (m + 1) - 1) (by omega)
  have hcur_eq : (fun p : T𝔼 (m + 1) ↦ (c • castDeg hdeg ((hilbertOneForm F p.1 p.2).wedge
        (ψ p))).curryLeft (reebVector F p.1 p.2)) =ᶠ[𝓝 (x,
          y)] fun p ↦ c • castDeg (by omega) (ψ p) := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
    have hdα_p := hdα_all p.1 hp.1 p.2 hp.2
    have hRv : vertCovector F p.1 p.2 (reebVector F p.1 p.2) = 0 := by
      simp [reebVector_def, vertCovector_apply, sprayVector_def,
        hF.nonlinearConn_apply_self hU hp.1 hp.2]
    have hdJ_R : hilbertOneForm F p.1 p.2 ![reebVector F p.1 p.2] = 1 := by
      rw [hilbertOneForm_apply]
      simp [reebVector_def, sprayVector_def, fderiv_F_apply_self (hF.2 p.1 hp.1) hp.2,
        inv_mul_cancel₀ ((hF.2 p.1 hp.1).2.2.1 p.2 hp.2).ne']
    have hψ_R : ∀ k (hk : 2 * (a - 1) + 2 * (m + 1 - a) = k + 1),
        (castDeg hk (ψ p)).curryLeft (reebVector F p.1 p.2) = 0 :=
      curryLeft_wedge_eq_zero _ _ _
        (curryLeft_wedgePow_eq_zero _ _ fun w ↦ by
          rw [hilbertTwoForm_eq_adaptedTwoForm hU hF hp.1 hp.2, adaptedTwoForm_apply, hRv,
            map_zero, zero_apply, zero_sub, neg_eq_zero]
          simp [reebVector_def, sprayVector_def,
            (hF.2 p.1 hp.1).angularTensor_apply_self_right hp.2])
        (curryLeft_wedgePow_eq_zero _ _ fun w ↦ by
          rw [hdα_p, smul_apply, adaptedTwoForm_apply, hRv,
            map_zero, zero_apply, zero_sub, smul_eq_mul]
          simp [reebVector_def, sprayVector_def,
            meanBerwaldCurvature_apply_self_right hU hF hp.1 hp.2])
    rw [curryLeft_smul, smul_apply]; congr 1
    have h1 := curryLeft_wedge_one (hilbertOneForm F p.1 p.2) (ψ p) (reebVector F p.1 p.2) hψ_R
    rw [hdJ_R, one_smul] at h1
    ext w; have hw := congrArg (fun φ ↦ φ (w ∘ Fin.cast (by omega))) h1
    simp only [curryLeft_apply_apply, castDeg_apply] at hw ⊢
    exact (congrArg (fun u ↦ ((hilbertOneForm F p.1 p.2).wedge (ψ p)) u)
      (funext fun i ↦ by rcases i with ⟨i, hi⟩; cases i <;> rfl)).trans hw
  rw [hdΩ, curryLeft_zero, zero_apply, zero_add, hcur_eq.extDeriv_eq,
    show (fun p : T𝔼 (m + 1) ↦ c • castDeg (by omega) (ψ p)) = c • fun p ↦ castDeg (by omega) (ψ p)
      from rfl, extDeriv_smul, extDeriv_castDeg, hdψ, castDeg_zero, smul_zero]

/-- **First-Integral Theorem Along the Geodesic Spray.** When `δ_G S_σ = 0`, `G(g_a) = 0`. -/
theorem fderiv_firstIntegralCharpolyCoeff_sprayVector_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hn : 1 ≤ n) {a : ℕ} (ha : a ≤ n)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, eulerLagrangeSCurvatureWith σ F z w = 0) (hx : x ∈ U) (hy : y ≠ 0) :
    fderiv ℝ (fun p : T𝔼 n ↦ firstIntegralCharpolyCoeff F p.1 p.2 a) (x, y) (sprayVector F x y) =
      0 := by
  by_cases han : a = n
  · rw [han]
    have hev : (fun p : T𝔼 n ↦ firstIntegralCharpolyCoeff F p.1 p.2 n) =ᶠ[𝓝 (x, y)] 0 := by
      filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
      exact charpolyShiftCoeff_self_eq_zero_of_mulVec_eq_zero
        (fun h ↦ hp.2 (by ext i; exact congrFun h i))
        (scaledMeanBerwaldEndoMatrix_mulVec_self hU hF hp.1 hp.2)
    rw [hev.fderiv_eq, fderiv_zero]; rfl
  · let b : ℕ := n - a; have hb1 : 1 ≤ b := by omega
    have hbn : b ≤ n := by omega
    have hnb : n - b = a := by omega
    have hga_cd : ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ firstIntegralCharpolyCoeff F p.1 p.2 a) (x,
      y) := by
      have hA_cd : ∀ i j : Fin n,
          ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ scaledMeanBerwaldEndoMatrix F p.1 p.2 i j) (x, y) := by
        intro i j
        simp_rw [scaledMeanBerwaldEndoMatrix_def, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
        refine (contDiffAt_const.mul (contDiffAt_uncurry_F hU hF hx hy)).mul
          (ContDiffAt.sum fun k _ ↦
            (contDiffAt_fundamentalMatrix_inv_entry hU hF hx hy i k).mul ?_)
        have hS := contDiffAt_uncurry_sCurvatureWith hU hF hσ_cd hσ_pos hx hy
        refine (((contDiffAt_const (c := (1 / 2 : ℝ))).mul
          ((((hS.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
            (contDiffAt_const (c := ((0 : 𝔼 n), stdVec k)))).clm_apply
            (contDiffAt_const (c := ((0 : 𝔼 n), stdVec j))))).congr_of_eventuallyEq ?_)
        filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
        have h1 := DFunLike.congr_fun (DFunLike.congr_fun
          ((differentiableAt_fderiv_sCurvatureWith hU hF hσ_cd hσ_pos hp.1 hp.2).hasFDerivAt.comp
            p.2 (hasFDerivAt_prod_right p.1 p.2)).fderiv (stdVec k)) (stdVec j)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h1
        change fderiv ℝ (fderiv ℝ (sCurvatureWith σ F p.1)) p.2 (stdVec k) (stdVec j) = _ at h1
        rw [meanBerwaldMatrix_apply, meanBerwaldCurvature_eq_half_fderiv2_sCurvatureWith hU hF
          (hσ_cd.of_le (by simp)) hσ_pos hp.1 hp.2, h1,
          fderiv2_sCurvature_vert hU hF hσ_cd hσ_pos hp.1 hp.2]
      have hpow : ∀ k : ℕ, ∀ i j : Fin n,
          ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ ((scaledMeanBerwaldEndoMatrix F p.1 p.2) ^ k) i j) (x,
            y) := by
        intro k; induction k with
        | zero => intro _ _; simp only [pow_zero]; exact contDiffAt_const
        | succ m ih =>
          intro i j; simp_rw [pow_succ, Matrix.mul_apply]
          exact ContDiffAt.sum fun r _ ↦ (ih i r).mul (hA_cd r j)
      rw [show (fun p : T𝔼 n ↦ firstIntegralCharpolyCoeff F p.1 p.2 a) =
          fun p ↦ newtonDet (fun k ↦ ((scaledMeanBerwaldEndoMatrix F p.1 p.2) ^ k).trace) a from
        funext fun p ↦ (newtonDet_eq_charpolyShiftCoeff _ a).symm]
      simp_rw [newtonDet_def]; refine contDiffAt_const.mul (contDiffAt_matrix_det fun i j ↦ ?_)
      simp_rw [newtonHessenbergMatrix_apply]; split_ifs
      · simp_rw [Matrix.trace, diag_apply]; exact ContDiffAt.sum fun r _ ↦ hpow _ r r
      · exact contDiffAt_const
      · exact contDiffAt_const
    have hΩn_cd : ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ contactVolumeForm F p.1 p.2) (x, y) := by
      have h1 := contDiffAt_hilbertOneForm hU hF hx hy
      have h2 : ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ hilbertTwoForm F p.1 p.2) (x, y) := by
        rw [show (fun p : T𝔼 n ↦ hilbertTwoForm F p.1 p.2) =
          extDeriv (fun p ↦ hilbertOneForm F p.1 p.2) from
            funext fun p ↦ hilbertTwoForm_def F p.1 p.2]
        exact contDiffAt_extDeriv h1
      have hdeg : 1 + 2 * (n - 1) = 2 * n - 1 := by omega
      let cn : ℝ := ((-1 : ℝ) ^ ((n - 1) * (n - 2) / 2)) / ((n - 1).factorial : ℝ)
      rw [show (fun p : T𝔼 n ↦ contactVolumeForm F p.1 p.2) =
          fun p ↦ cn • castDeg hdeg ((hilbertOneForm F p.1 p.2).wedge
            ((hilbertTwoForm F p.1 p.2).wedgePow (n - 1))) from
        funext fun p ↦ by rw [contactVolumeForm_def hn]]
      exact (contDiffAt_const (c := cn)).smul (contDiffAt_castDeg hdeg
        (contDiffAt_wedge h1 (contDiffAt_wedgePow h2 (n - 1))))
    have hhoriz_all : ∀ z ∈ U, ∀ w ≠ 0, horizExtDerivVertS σ F z w = 0 :=
      ((eulerLagrangeSCurvatureWith_eq_zero_tfae hU hF hσ_cd hσ_pos).out 1 3).mp hχ
    have hprod_eq : (fun p : T𝔼 n ↦ invariantTopSphereForm σ F p.1 p.2 b) =ᶠ[𝓝 (x, y)]
        (fun p : T𝔼 n ↦ firstIntegralCharpolyCoeff F p.1 p.2 a • contactVolumeForm F p.1 p.2) := by
      filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
      simpa [hnb] using invariantTopSphereForm_eq_charpolyShiftCoeff_smul hU hF hσ_cd hσ_pos hn
        hb1 hbn hp.1 hp.2 (hhoriz_all p.1 hp.1 p.2 hp.2)
    have hL_prod : TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
        (fun p ↦ firstIntegralCharpolyCoeff F p.1 p.2 a • contactVolumeForm F p.1 p.2) (x, y) =
        (fderiv ℝ (fun p : T𝔼 n ↦ firstIntegralCharpolyCoeff F p.1 p.2 a) (x,
          y) (reebVector F x y)) •
          contactVolumeForm F x y +
        firstIntegralCharpolyCoeff F x y a • TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
          (fun p ↦ contactVolumeForm F p.1 p.2) (x, y) := by
      ext w; rw [TauCeti.lieDerivForm_apply, add_apply,
        smul_apply, smul_apply,
        TauCeti.lieDerivForm_apply]
      have hf := ((hga_cd.differentiableAt (by simp)).hasFDerivAt.smul
        (hΩn_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [show (fun p : T𝔼 n ↦ firstIntegralCharpolyCoeff F p.1 p.2 a •
            contactVolumeForm F p.1 p.2) =
          (fun p : T𝔼 n ↦ firstIntegralCharpolyCoeff F p.1 p.2 a) •
            (fun p : T𝔼 n ↦ contactVolumeForm F p.1 p.2) from rfl, hf]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul]
      rw [mul_add, Finset.mul_sum]; ring
    have hL_Ωb : TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
        (fun p ↦ firstIntegralCharpolyCoeff F p.1 p.2 a • contactVolumeForm F p.1 p.2) (x, y) =
          0 := by
      have heqL : TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
          (fun p ↦ invariantTopSphereForm σ F p.1 p.2 b) (x, y) =
          TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
            (fun p ↦ firstIntegralCharpolyCoeff F p.1 p.2 a • contactVolumeForm F p.1 p.2) (x,
              y) := by
        ext w; rw [TauCeti.lieDerivForm_apply, TauCeti.lieDerivForm_apply, hprod_eq.fderiv_eq]
        have hpt : invariantTopSphereForm σ F x y b =
            firstIntegralCharpolyCoeff F x y a • contactVolumeForm F x y := hprod_eq.self_of_nhds
        dsimp only; rw [hpt]
      rw [← heqL]
      exact lieDerivForm_reebVector_invariantTopSphereForm_eq_zero
        hU hF hσ_cd hσ_pos hn hb1 hbn hχ hx hy
    have hL_Ωn : TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
        (fun p ↦ contactVolumeForm F p.1 p.2) (x, y) = 0 := by
      rw [show (fun p : T𝔼 n ↦ contactVolumeForm F p.1 p.2) =
          fun p ↦ invariantTopSphereForm σ F p.1 p.2 n from
        funext fun p ↦ (invariantTopSphereForm_self σ F hn p.1 p.2).symm]
      exact lieDerivForm_reebVector_invariantTopSphereForm_eq_zero
        hU hF hσ_cd hσ_pos hn hn le_rfl hχ hx hy
    rw [hL_Ωb, hL_Ωn, smul_zero, add_zero] at hL_prod
    have hΩn_ne : contactVolumeForm F x y ≠ 0 := fun h0 ↦ by
      have hsym := symplecticVolumeForm_eq_neg_wedge_contactVolumeForm hU hF hn hx hy
      rw [h0, wedge_def, pairedWedge_zero_right, castDeg_zero, smul_zero,
        symplecticVolumeForm_eq_det_mul hU hF hx hy] at hsym
      exact coordVolumeForm_ne_zero n
        ((smul_eq_zero.mp hsym).resolve_left ((hF.2 x hx).fundamentalMatrix_posDef hy).det_pos.ne')
    have hR0 := (smul_eq_zero.mp hL_prod.symm).resolve_right hΩn_ne
    rw [reebVector_def, map_smul, smul_eq_mul] at hR0
    exact (mul_eq_zero.mp hR0).resolve_left (inv_ne_zero (ne_of_gt ((hF.2 x hx).2.2.1 y hy)))

end InvariantFormsAndFirstIntegrals

end FinslerGeometry
