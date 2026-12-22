module

public import PaperLib.Geometry.Finsler.ChiCurvature
public import PaperLib.Geometry.Finsler.SprayExteriorAlgebra

import PaperLib.Geometry.Finsler.Randers
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Spectral First Integrals for Finsler Metrics with Vanishing $\chi$-Curvature

Bridge identities connecting Shen's $\chi$-curvature and horizontal-vertical mixed $S$-curvature
with the Frölicher--Nijenhuis spray exterior algebra, the four-way TFAE characterization of
vanishing $\chi$-curvature, the scaled mean Berwald $(1, 1)$-endomorphism
`meanBerwaldEndomorphism`, its power-trace and characteristic-polynomial spectral invariants
(`firstIntegralPowerTrace`, `firstIntegralCharpolyCoeff`), two independent proofs that both
families are first integrals of the geodesic spray whenever $\chi = 0$ (via dynamical covariant
differentiation and via Reeb-invariant $(2n - 1)$-forms with Newton's identities), geodesic
constancy and scalar/constant flag curvature corollaries, explicit formulas for $g_{n - 1}$ and
$f_1 = g_1$, manifold-level lifting, and explicit Euclidean and Randers examples.
-/

public section

open Filter Set Matrix
open PaperLib
open Function (uncurry)
open ContinuousLinearMap (smulRight_apply id_apply)
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry
local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "T𝔼" n:max => EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 0. Private Calculus and Linear Algebra Helpers -/

section PrivateHelpers
private abbrev SlitSet {E : Type*} [Zero E] (U : Set E) : Set (E × E) :=
  U ×ˢ ({(0 : E)}ᶜ : Set E)

private noncomputable abbrev stdE {n : ℕ} (i : Fin n) : 𝔼 n := EuclideanSpace.single i (1 : ℝ)

private noncomputable abbrev coordProj {n : ℕ} (k : Fin n) : 𝔼 n →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) k

private lemma openSlit {E : Type*} [NormedAddCommGroup E] {U : Set E} (hU : IsOpen U) :
    IsOpen (SlitSet U) := hU.prod isOpen_compl_singleton

private lemma mem_nhds_slit {E : Type*} [NormedAddCommGroup E] {U : Set E} (hU : IsOpen U)
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) : SlitSet U ∈ 𝓝 (x, y) :=
  (openSlit hU).mem_nhds (show (x, y) ∈ SlitSet U from ⟨hx, hy⟩)

private lemma fin1_eta {α : Type*} (v : Fin 1 → α) : v = ![v 0] :=
  funext fun i ↦ by fin_cases i; rfl

private lemma fin2_eta {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma vecCons_fin0_eq {α : Type*} (a : α) (w : Fin 0 → α) : Matrix.vecCons a w = ![a] :=
  funext fun i ↦ by fin_cases i; rfl

private lemma evEq_slit {E G : Type*} [NormedAddCommGroup E] {U : Set E} (hU : IsOpen U)
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) {f g : E × E → G}
    (h : ∀ z ∈ U, ∀ w ≠ 0, f (z, w) = g (z, w)) : f =ᶠ[𝓝 (x, y)] g :=
  Filter.eventually_of_mem (mem_nhds_slit hU hx hy) fun q hq ↦ h q.1 hq.1 q.2 hq.2

private lemma vec_eq_sum_stdE {n : ℕ} (v : 𝔼 n) : v = ∑ i : Fin n, v i • stdE i := by
  ext k; simp [stdE, EuclideanSpace.single, Pi.single_apply]

private lemma fderiv_prod_split {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : DifferentiableAt ℝ g (x, y)) (u v : E) :
    fderiv ℝ g (x, y) (u, v) =
      fderiv ℝ (fun z ↦ g (z, y)) x u + fderiv ℝ (fun w ↦ g (x, w)) y v := by
  have hL : HasFDerivAt (fun z ↦ g (z, y))
      ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
    hg.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl))
  have hR : HasFDerivAt (fun w ↦ g (x, w))
      ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inr ℝ E E)) y :=
    hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl))
  rw [show (u, v) = ContinuousLinearMap.inl ℝ E E u + ContinuousLinearMap.inr ℝ E E v from
    Prod.ext (by simp) (by simp), map_add, DFunLike.congr_fun hL.fderiv u,
    DFunLike.congr_fun hR.fderiv v]; rfl

private lemma contDiffOn_fy {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set (E × E)} (hS : IsOpen S)
    {f : E × E → G} (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ fderiv ℝ (fun w ↦ f (p.1, w)) p.2) S := by
  refine (((ContinuousLinearMap.compL ℝ E (E × E) G).flip
    (ContinuousLinearMap.inr ℝ E E)).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦ ?_
  have hd := (hf.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp p.2 (((hasFDerivAt_const p.1 p.2).prodMk
    (hasFDerivAt_id p.2)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl))).fderiv

private lemma contDiffOn_sprayDiv_uncurry {n : ℕ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : T𝔼 n ↦ sprayDiv F p.1 p.2) (SlitSet U) := by
  rw [show (fun p : T𝔼 n ↦ sprayDiv F p.1 p.2) = fun p ↦
    ∑ m : Fin n, nonlinearConn F p.1 p.2 (stdE m) m from funext fun p ↦ sprayDiv_apply F p.1 p.2]
  exact ContDiffOn.sum fun m _ ↦
    ((coordProj m).comp (ContinuousLinearMap.apply ℝ (𝔼 n) (stdE m))).contDiff.comp_contDiffOn
      (hF.contDiffOn_uncurry_nonlinearConn hU)

private lemma differentiableAt_fderiv_sCurvatureWith_c2 {n : ℕ} {σ : 𝔼 n → ℝ}
    {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) {x y : 𝔼 n}
    (hx : x ∈ U) (hy : y ≠ 0) :
    DifferentiableAt ℝ (fun p : T𝔼 n ↦ fderiv ℝ (sCurvatureWith σ F p.1) p.2) (x, y) := by
  have hS_cd := contDiffOn_sprayDiv_uncurry hU hF
  have hDS_cd := contDiffOn_fy (openSlit hU) hS_cd
  have hσ1 : ContDiffOn ℝ 1 σ U := hσ_cd.of_le (by norm_num)
  have hφ_at := (hσ_cd.log fun z hz ↦ (hσ_pos z hz).ne').contDiffAt (hU.mem_nhds hx)
  have hdφ : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun u ↦ Real.log (σ u)) z) x :=
    (hφ_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdDS : DifferentiableAt ℝ (fun p : T𝔼 n ↦ fderiv ℝ (sprayDiv F p.1) p.2) (x, y) :=
    (hDS_cd.contDiffAt (mem_nhds_slit hU hx hy)).differentiableAt (by simp)
  refine (hdDS.sub (hdφ.comp (x, y) differentiableAt_fst)).congr_of_eventuallyEq
    (evEq_slit hU hx hy fun z hz w hw ↦ ?_)
  have hev : sCurvatureWith σ F z =ᶠ[𝓝 w]
      fun v ↦ sprayDiv F z v - fderiv ℝ (fun u ↦ Real.log (σ u)) z v :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hw) fun v hv ↦
      sCurvatureWith_eq_sprayDiv_sub hU hF hσ1 hσ_pos hz hv
  have hSw : DifferentiableAt ℝ (sprayDiv F z) w :=
    ((hS_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hv ↦ ⟨hz, hv⟩).contDiffAt
      (isOpen_compl_singleton.mem_nhds hw)).differentiableAt (by simp)
  rw [hev.fderiv_eq, fderiv_fun_sub hSw (fderiv ℝ (fun u ↦ Real.log (σ u)) z).differentiableAt,
    (fderiv ℝ (fun u ↦ Real.log (σ u)) z).hasFDerivAt.fderiv]; rfl

private lemma meanBerwaldCurvature_symm {n : ℕ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) {x y : 𝔼 n}
    (hx : x ∈ U) (hy : y ≠ 0) (u v : 𝔼 n) :
    meanBerwaldCurvature F x y u v = meanBerwaldCurvature F x y v u := by
  simp only [meanBerwaldCurvature_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hF.berwaldCurvature_symm_23 hU hx hy]

private lemma meanBerwaldCurvature_apply_self_right_aux {n : ℕ} {F : 𝔼 n → 𝔼 n → ℝ}
    {U : Set (𝔼 n)} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) {x y : 𝔼 n}
    (hx : x ∈ U) (hy : y ≠ 0) (v : 𝔼 n) : meanBerwaldCurvature F x y v y = 0 := by
  rw [meanBerwaldCurvature_apply, Finset.sum_eq_zero fun i _ ↦ by
    rw [hF.berwaldCurvature_symm_13 hU hx hy, hF.berwaldCurvature_apply_self hU hx hy]; rfl,
    mul_zero]

private lemma meanBerwaldMatrix_mulVec_self_aux {n : ℕ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) {x y : 𝔼 n} (hx : x ∈ U) (hy : y ≠ 0) :
    meanBerwaldMatrix F x y *ᵥ y.ofLp = 0 := by
  ext i; simp only [mulVec, dotProduct, meanBerwaldMatrix_apply, Pi.zero_apply]
  have hs : ∑ j : Fin n, meanBerwaldCurvature F x y (stdE i) (stdE j) * y.ofLp j =
      meanBerwaldCurvature F x y (stdE i) (∑ j : Fin n, y j • stdE j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hs, ← vec_eq_sum_stdE y, meanBerwaldCurvature_apply_self_right_aux hU hF hx hy]

private lemma contDiffOn_matrix_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} {S : Set V} {A : V → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ A q i j) S) :
    ContDiffOn ℝ ∞ (fun q ↦ (A q).det) S := by
  simp_rw [det_apply, Units.smul_def, zsmul_eq_mul]
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
  have hp : ∀ s : Finset (Fin m), ContDiffOn ℝ ∞ (fun q ↦ ∏ i ∈ s, A q (σ i) i) S := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const (c := (1 : ℝ))
    | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hA (σ a) a).mul ih
  exact hp Finset.univ

private lemma contDiffOn_fundamentalMatrix_entry {n : ℕ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p : T𝔼 n ↦ fundamentalMatrix (F p.1) p.2 i j) (SlitSet U) := by
  have hS := openSlit hU
  have hg := contDiffOn_fy hS (contDiffOn_fy hS ((contDiffOn_const (c :=
    (1 / 2 : ℝ))).mul (hF.1.pow 2)))
  exact ((hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const).congr fun p _ ↦ rfl

private lemma contDiffOn_fundamentalMatrix_inv_entry {n : ℕ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p : T𝔼 n ↦ (fundamentalMatrix (F p.1) p.2)⁻¹ i j) (SlitSet U) := by
  have hdet := contDiffOn_matrix_det (fun a b ↦ contDiffOn_fundamentalMatrix_entry hU hF a b)
  have hadj : ContDiffOn ℝ ∞
      (fun p : T𝔼 n ↦ (fundamentalMatrix (F p.1) p.2).adjugate i j) (SlitSet U) := by
    simp_rw [adjugate_apply]; refine contDiffOn_matrix_det fun a b ↦ ?_
    by_cases h : a = j
    · subst h; simp only [updateRow_self]; exact contDiffOn_const
    · simp only [updateRow_ne h]; exact contDiffOn_fundamentalMatrix_entry hU hF a b
  have heq : (fun p : T𝔼 n ↦ (fundamentalMatrix (F p.1) p.2)⁻¹ i j) = fun p ↦
      ((fundamentalMatrix (F p.1) p.2).det)⁻¹ * (fundamentalMatrix (F p.1) p.2).adjugate i j :=
    funext fun p ↦ by
      rw [inv_def]
      by_cases h0 : (fundamentalMatrix (F p.1) p.2).det = 0 <;> simp [smul_eq_mul, Ring.inverse, h0]
  rw [heq]
  exact (hdet.inv fun p hp ↦ ((hF.2 p.1 hp.1).fundamentalMatrix_posDef hp.2).det_pos.ne').mul hadj

private lemma contDiffOn_meanBerwaldCurvature {n : ℕ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (uncurry (meanBerwaldCurvature F)) (SlitSet U) := by
  have hS := openSlit hU
  have hD2S := contDiffOn_fy hS (contDiffOn_fy hS (contDiffOn_sprayDiv_uncurry hU hF))
  exact ((contDiffOn_const (c := (1 / 2 : ℝ))).smul hD2S).congr fun p hp ↦ by
    ext u v; exact meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hp.1 hp.2 u v

private lemma differentiableAt_frolicherNijenhuisAlphaWith {n : ℕ} {σ : 𝔼 n → ℝ}
    {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) {x y : 𝔼 n}
    (hx : x ∈ U) (hy : y ≠ 0) :
    DifferentiableAt ℝ (fun p : T𝔼 n ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) := by
  let L₁ : (T𝔼 n →L[ℝ] ℝ) →L[ℝ] (T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    { toFun := oneFormOfCLM, map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
  have hS_d := differentiableAt_fderiv_sCurvatureWith_c2 hU hF (hσ_cd.of_le (by simp)) hσ_pos hx hy
  have hτ_cd : ContDiffOn ℝ ∞ (uncurry (distortionWith σ F)) (SlitSet U) := by
    have hdet := contDiffOn_matrix_det (fun i j ↦ contDiffOn_fundamentalMatrix_entry hU hF i j)
    have hσ1 : ContDiffOn ℝ ∞ (fun p : T𝔼 n ↦ σ p.1) (SlitSet U) :=
      hσ_cd.comp contDiffOn_fst fun p hp ↦ hp.1
    refine (((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      (hdet.log fun p hp ↦ ((hF.2 p.1 hp.1).fundamentalMatrix_posDef hp.2).det_pos.ne')).sub
      (hσ1.log fun p hp ↦ (hσ_pos p.1 hp.1).ne')).congr fun p hp ↦
        (hF.2 p.1 hp.1).distortionWith_eq_sub (hσ_pos p.1 hp.1) hp.2
  have hτ_d : DifferentiableAt ℝ (fderiv ℝ (uncurry (distortionWith σ F))) (x, y) :=
    ((hτ_cd.contDiffAt (mem_nhds_slit hU hx hy)).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero
  have hcomp : DifferentiableAt ℝ
      (fun p : T𝔼 n ↦ (fderiv ℝ (sCurvatureWith σ F p.1) p.2).comp (horizProj n)) (x, y) :=
    ((ContinuousLinearMap.compL ℝ (T𝔼 n) (𝔼 n) ℝ).flip (horizProj n)).differentiableAt.comp
      (x, y) hS_d
  refine (L₁.differentiableAt.comp (x, y) (hcomp.sub hτ_d)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)
  ext v; rw [fin1_eta v, frolicherNijenhuisAlphaWith_apply]; rfl

private lemma geodesicSprayDeriv_const {n : ℕ} {F : 𝔼 n → 𝔼 n → ℝ} {x y : 𝔼 n} (c : ℝ) :
    geodesicSprayDeriv F (fun _ _ ↦ c) x y = 0 := by
  rw [geodesicSprayDeriv_apply, show uncurry (fun (_ _ : 𝔼 n) ↦ c) = fun _ ↦ c from rfl,
    fderiv_const_apply]; rfl

private lemma geodesicSprayDeriv_mul {n : ℕ} {F : 𝔼 n → 𝔼 n → ℝ} {x y : 𝔼 n}
    {f g : 𝔼 n → 𝔼 n → ℝ} (hf : DifferentiableAt ℝ (uncurry f) (x, y))
    (hg : DifferentiableAt ℝ (uncurry g) (x, y)) :
    geodesicSprayDeriv F (fun z w ↦ f z w * g z w) x y =
      geodesicSprayDeriv F f x y * g x y + f x y * geodesicSprayDeriv F g x y := by
  have h := DFunLike.congr_fun (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
    (y, -(2 : ℝ) • sprayCoeff F x y)
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  change fderiv ℝ (uncurry f * uncurry g) (x, y) _ = _
  rw [h]; simp only [geodesicSprayDeriv_apply, Function.uncurry_apply_pair]; ring

private lemma geodesicSprayDeriv_const_mul {n : ℕ} {F : 𝔼 n → 𝔼 n → ℝ} {x y : 𝔼 n}
    {f : 𝔼 n → 𝔼 n → ℝ} (c : ℝ) (hf : DifferentiableAt ℝ (uncurry f) (x, y)) :
    geodesicSprayDeriv F (fun z w ↦ c * f z w) x y = c * geodesicSprayDeriv F f x y := by
  rw [geodesicSprayDeriv_mul (differentiableAt_const c) hf, geodesicSprayDeriv_const, zero_mul,
    zero_add]

private lemma geodesicSprayDeriv_sum {n : ℕ} {ι : Type*} {F : 𝔼 n → 𝔼 n → ℝ} {x y : 𝔼 n}
    {s : Finset ι} {f : ι → 𝔼 n → 𝔼 n → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (uncurry (f i)) (x, y)) :
    geodesicSprayDeriv F (fun z w ↦ ∑ i ∈ s, f i z w) x y =
      ∑ i ∈ s, geodesicSprayDeriv F (f i) x y := by
  have h := DFunLike.congr_fun
    (HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt).fderiv (y, -(2 : ℝ) • sprayCoeff F x y)
  rw [geodesicSprayDeriv_apply, show uncurry (fun z w ↦ ∑ i ∈ s, f i z w) =
      fun p ↦ ∑ i ∈ s, uncurry (f i) p from funext fun ⟨_, _⟩ ↦ rfl]
  simpa only [geodesicSprayDeriv_apply, sum_apply] using h

end PrivateHelpers

/-! ### 1. Bridge Identities between `ChiCurvature` and `SprayExteriorAlgebra` -/

section BridgeIdentities
variable {n : ℕ} {σ : 𝔼 n → ℝ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)} {x y : 𝔼 n}
/-- On smooth data, the horizontal exterior derivative `d_h d_J S_σ` agrees with the bilinear
horizontal-vertical mixed $S$-curvature `horizVertMixedSCurvature`. -/
theorem horizExtDerivVertS_eq_horizVertMixedSCurvature (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hx : x ∈ U) (hy : y ≠ 0) (p q : T𝔼 n) :
    horizExtDerivVertS σ F x y ![p, q] = horizVertMixedSCurvature σ F x y p.1 q.1 := by
  have hd := differentiableAt_fderiv_sCurvatureWith_c2 hU hF hσ_cd hσ_pos hx hy
  rw [horizExtDerivVertS_apply, horizVertMixedSCurvature_apply, horizFDeriv_apply,
    horizFDeriv_apply, horizLift_apply, horizLift_apply, fderiv_prod_split hd,
    fderiv_prod_split hd]
  simp only [add_apply, map_neg, neg_apply, sub_eq_add_neg]

/-- On smooth data, `horizExtDerivVertS σ F x y = 0` iff `horizVertMixedSCurvature σ F x y = 0`. -/
theorem horizExtDerivVertS_eq_zero_iff (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    horizExtDerivVertS σ F x y = 0 ↔ horizVertMixedSCurvature σ F x y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    have hv := congrArg (fun φ ↦ φ ![(u, (0 : 𝔼 n)), (v, (0 : 𝔼 n))]) h
    rw [horizExtDerivVertS_eq_horizVertMixedSCurvature hU hF hσ_cd hσ_pos hx hy] at hv
    simpa only [FunLike.coe_zero, Pi.zero_apply, zero_apply] using hv
  · ext v
    rw [fin2_eta v, horizExtDerivVertS_eq_horizVertMixedSCurvature hU hF hσ_cd hσ_pos hx hy, h]
    simp

/-- On smooth data, the Euler--Lagrange $S$-curvature `1`-form evaluates to
`2 * chiCurvatureWith`. -/
theorem eulerLagrangeSCurvatureWith_eq_two_chiCurvatureWith (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hx : x ∈ U) (hy : y ≠ 0) (v : T𝔼 n) :
    eulerLagrangeSCurvatureWith σ F x y ![v] = 2 * chiCurvatureWith σ F x y v.1 := by
  have hα_d := differentiableAt_frolicherNijenhuisAlphaWith hU hF hσ_cd hσ_pos hx hy
  have hG_d : DifferentiableAt ℝ (fun p : T𝔼 n ↦ sprayVector F p.1 p.2) (x, y) :=
    differentiableAt_snd.prodMk
      (((hF.contDiffOn_uncurry_sprayCoeff hU).contDiffAt (mem_nhds_slit hU hx hy)).differentiableAt
        (by simp) |>.const_smul (-(2 : ℝ)))
  have hcur0 : (fun p : T𝔼 n ↦
      (frolicherNijenhuisAlphaWith σ F p.1 p.2).curryLeft (sprayVector F p.1 p.2)) =ᶠ[𝓝 (x, y)]
        0 := by
    filter_upwards [mem_nhds_slit hU hx hy] with p hp
    ext w
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, vecCons_fin0_eq,
      frolicherNijenhuisAlphaWith_interior_spray hU hF hσ_cd hσ_pos hp.1 hp.2]; rfl
  have hd0 : extDeriv (0 : T𝔼 n → T𝔼 n [⋀^Fin 0]→L[ℝ] ℝ) (x, y) = 0 := by
    rw [extDeriv, fderiv_zero]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (T𝔼 n) ℝ)
  rw [← lieDerivForm_sprayVector_frolicherNijenhuisAlphaWith hU hF hσ_cd hσ_pos hx hy,
    TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add hα_d hG_d, hcur0.extDeriv_eq, hd0, add_zero,
    extDeriv_frolicherNijenhuisAlphaWith_eq hU hF hσ_cd hσ_pos hx hy]
  change (horizExtDerivVertS σ F x y +
      (2 : ℝ) • adaptedTwoForm F (meanBerwaldCurvature F x y) x y) ![sprayVector F x y, v] = _
  rw [add_apply, smul_apply,
    horizExtDerivVertS_eq_horizVertMixedSCurvature hU hF (hσ_cd.of_le (by simp)) hσ_pos hx hy,
    adaptedTwoForm_apply, show vertCovector F x y (sprayVector F x y) = 0 by
      simp [vertCovector_apply, sprayVector_def, hF.nonlinearConn_apply_self hU hx hy],
    map_zero, zero_apply, show (sprayVector F x y).1 = y from rfl,
    meanBerwaldCurvature_apply_self_right_aux hU hF hx hy, sub_zero, smul_zero, add_zero,
    horizVertMixedSCurvature_apply_self hU hF (hσ_cd.of_le (by simp)) hσ_pos hx hy]
  simp only [smul_apply, smul_eq_mul]

/-- On smooth data, `eulerLagrangeSCurvatureWith` vanishes iff `chiCurvatureWith` vanishes. -/
theorem eulerLagrangeSCurvatureWith_eq_zero_iff (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    eulerLagrangeSCurvatureWith σ F x y = 0 ↔ chiCurvatureWith σ F x y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u
    have hv := congrArg (fun φ ↦ φ ![(u, (0 : 𝔼 n))]) h
    rw [eulerLagrangeSCurvatureWith_eq_two_chiCurvatureWith hU hF hσ_cd hσ_pos hx hy] at hv
    simp only [zero_apply] at hv ⊢
    linarith
  · ext v
    rw [fin1_eta v, eulerLagrangeSCurvatureWith_eq_two_chiCurvatureWith hU hF hσ_cd hσ_pos hx hy, h]
    simp

end BridgeIdentities

/-! ### 2. Characterization of Vanishing $\chi$-Curvature -/

section VanishingChiCharacterization
variable {n : ℕ} {σ : 𝔼 n → ℝ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)}
/-- **Characterization of Vanishing $\chi$-Curvature.** On open `U`, vanishing $\chi$-curvature is
equivalent to spray-invariance of the Frölicher--Nijenhuis `1`-form $\alpha$, vanishing of
`horizExtDerivVertS`, and the exterior derivative identity `dα = adaptedTwoForm F (2 • E)`. -/
theorem chiCurvatureWith_eq_zero_tfae (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) :
    List.TFAE
      [ ∀ x ∈ U, ∀ y ≠ 0, chiCurvatureWith σ F x y = 0,
        ∀ x ∈ U, ∀ y ≠ 0, TauCeti.lieDerivForm (fun p ↦ sprayVector F p.1 p.2)
          (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) = 0,
        ∀ x ∈ U, ∀ y ≠ 0, horizExtDerivVertS σ F x y = 0,
        ∀ x ∈ U, ∀ y ≠ 0, extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) =
          adaptedTwoForm F ((2 : ℝ) • meanBerwaldCurvature F x y) x y ] := by
  have htfae := eulerLagrangeSCurvatureWith_eq_zero_tfae hU hF hσ_cd hσ_pos
  have h1 : (∀ x ∈ U, ∀ y ≠ 0, chiCurvatureWith σ F x y = 0) ↔
      (∀ x ∈ U, ∀ y ≠ 0, eulerLagrangeSCurvatureWith σ F x y = 0) :=
    forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦
      (eulerLagrangeSCurvatureWith_eq_zero_iff hU hF hσ_cd hσ_pos hx hy).symm
  have h4 : (∀ x ∈ U, ∀ y ≠ 0, extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) =
        adaptedTwoForm F ((2 : ℝ) • meanBerwaldCurvature F x y) x y) ↔
      (∀ x ∈ U, ∀ y ≠ 0, extDeriv (fun p ↦ frolicherNijenhuisAlphaWith σ F p.1 p.2) (x, y) =
        (2 : ℝ) • adaptedTwoForm F (meanBerwaldCurvature F x y) x y) :=
    forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ by rw [adaptedTwoForm_smul]
  tfae_have 1 ↔ 2 := h1.trans (htfae.out 1 2)
  tfae_have 2 ↔ 3 := htfae.out 2 3
  tfae_have 3 ↔ 4 := (htfae.out 3 4).trans h4.symm
  tfae_finish

/-- On open `U` with `C²` positive density `σ`, vanishing $\chi$-curvature on `U ×ˢ {0}ᶜ` is
equivalent to vanishing `horizVertMixedSCurvature` on `U ×ˢ {0}ᶜ`. -/
theorem chiCurvatureWith_eq_zero_iff_horizVertMixedSCurvature_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) :
    (∀ x ∈ U, ∀ y ≠ 0, chiCurvatureWith σ F x y = 0) ↔
      (∀ x ∈ U, ∀ y ≠ 0, horizVertMixedSCurvature σ F x y = 0) := by
  refine ⟨fun hχ x hx y hy ↦ ?_, fun hvm x hx y hy ↦ ?_⟩
  · have h31 := (dynamicalCovDerivMeanBerwald_tfae hU hF hσ_cd hσ_pos).out 3 1
    have hE0 := h31.mp ⟨0, fun _ _ _ _ ↦ by simp, fun z hz w hw ↦ by simp [hχ z hz w hw]⟩
    have hev : (fun w ↦ (2 : ℝ) • chiCurvatureWith σ F x w) =ᶠ[𝓝 y] 0 :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hy) fun w hw ↦ by
        simp [hχ x hx w hw]
    ext u v
    have hfd := fderiv_two_smul_chiCurvatureWith hU hF hσ_cd hσ_pos hx hy u v
    rw [hev.fderiv_eq, fderiv_zero, hE0 x hx y hy] at hfd
    simp only [zero_apply, mul_zero, zero_add] at hfd ⊢
    exact hfd.symm
  · have h := horizVertMixedSCurvature_apply_self hU hF hσ_cd hσ_pos hx hy
    rw [hvm x hx y hy, zero_apply] at h
    exact (smul_eq_zero.mp h.symm).resolve_left two_ne_zero

end VanishingChiCharacterization

/-! ### 3. Mean Berwald `(1, 1)`-Endomorphism and Spectral First Integrals -/

section SpectralInvariants
variable {n : ℕ}
/-- The scaled mean Berwald `(1, 1)`-endomorphism `A = 2 F • g⁻¹ E` acting on `𝔼 n`, whose matrix
in the standard basis is `scaledMeanBerwaldEndoMatrix F x y`. -/
@[expose] noncomputable def meanBerwaldEndomorphism (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    𝔼 n →L[ℝ] 𝔼 n :=
  ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    ((scaledMeanBerwaldEndoMatrix F x y).mulVecLin.comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap

/-- Definitional formula for `meanBerwaldEndomorphism`. -/
theorem meanBerwaldEndomorphism_def (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    meanBerwaldEndomorphism F x y =
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
        ((scaledMeanBerwaldEndoMatrix F x y).mulVecLin.comp
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap := rfl

/-- Evaluation formula for `meanBerwaldEndomorphism`. -/
@[simp, grind =] theorem meanBerwaldEndomorphism_apply (F : 𝔼 n → 𝔼 n → ℝ) (x y u : 𝔼 n) :
    meanBerwaldEndomorphism F x y u =
      WithLp.toLp 2 (scaledMeanBerwaldEndoMatrix F x y *ᵥ u.ofLp) := rfl

/-- In the standard basis of `𝔼 n`, `meanBerwaldEndomorphism F x y` has matrix
`scaledMeanBerwaldEndoMatrix F x y`. -/
theorem meanBerwaldEndomorphism_toMatrix_eq (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (meanBerwaldEndomorphism F x y).toLinearMap =
      scaledMeanBerwaldEndoMatrix F x y := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  ext i j
  rw [LinearMap.toMatrix_apply, B.coe_toBasis, B.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  change (scaledMeanBerwaldEndoMatrix F x y *ᵥ (stdE j).ofLp) i = _
  simp [mulVec, dotProduct, stdE]

/-- Raising/lowering identity: `g_y(A u, v) = 2 * F(x, y) * E(x, y)(u, v)`. -/
theorem fundamentalTensor_meanBerwaldEndomorphism {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) {x y : 𝔼 n} (hx : x ∈ U) (hy : y ≠ 0)
    (u v : 𝔼 n) :
    fundamentalTensor (F x) y (meanBerwaldEndomorphism F x y u) v =
      2 * F x y * meanBerwaldCurvature F x y u v := by
  have hFx := hF.2 x hx
  have hdet : IsUnit (fundamentalMatrix (F x) y).det :=
    isUnit_iff_ne_zero.mpr (hFx.fundamentalMatrix_posDef hy).det_pos.ne'
  have hsym : (fundamentalMatrix (F x) y)ᵀ = fundamentalMatrix (F x) y :=
    (hFx.fundamentalMatrix_posDef hy).isHermitian
  rw [meanBerwaldEndomorphism_apply, ← WithLp.toLp_ofLp (p := 2) v,
    ← dotProduct_mulVec_fundamentalMatrix_bilinear, dotProduct_mulVec, ← mulVec_transpose, hsym,
    mulVec_mulVec, scaledMeanBerwaldEndoMatrix_def, Matrix.mul_smul, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hdet, Matrix.one_mul, smul_mulVec]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mulVec]
  have hE : ∑ i : Fin n, (∑ j : Fin n, meanBerwaldMatrix F x y i j * u.ofLp j) * v.ofLp i =
      meanBerwaldCurvature F x y v u := by
    conv_rhs => rw [vec_eq_sum_stdE v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [vec_eq_sum_stdE u]
    simp only [map_sum, map_smul, smul_eq_mul, meanBerwaldMatrix_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show ∑ i : Fin n, 2 * F x y *
        (∑ j : Fin n, meanBerwaldMatrix F x y i j * u.ofLp j) * v.ofLp i =
      2 * F x y * ∑ i : Fin n,
        (∑ j : Fin n, meanBerwaldMatrix F x y i j * u.ofLp j) * v.ofLp i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
    hE, meanBerwaldCurvature_symm hU hF hx hy]

/-- Power-trace spectral invariant `f_a(x, y) = tr((2 F g⁻¹ E)^a)`. -/
@[expose] noncomputable def firstIntegralPowerTrace (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (a : ℕ) : ℝ :=
  ((scaledMeanBerwaldEndoMatrix F x y) ^ a).trace

/-- Definitional formula for `firstIntegralPowerTrace`. -/
theorem firstIntegralPowerTrace_def (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (a : ℕ) :
    firstIntegralPowerTrace F x y a = ((scaledMeanBerwaldEndoMatrix F x y) ^ a).trace := rfl

/-- Evaluation formula for `firstIntegralPowerTrace`. -/
theorem firstIntegralPowerTrace_apply (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (a : ℕ) :
    firstIntegralPowerTrace F x y a = ((scaledMeanBerwaldEndoMatrix F x y) ^ a).trace := rfl

/-- At `a = 0`, `firstIntegralPowerTrace F x y 0 = n`. -/
@[simp] theorem firstIntegralPowerTrace_zero (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    firstIntegralPowerTrace F x y 0 = (n : ℝ) := by
  simp [firstIntegralPowerTrace_apply, Matrix.trace]

/-- `firstIntegralPowerTrace F x y a` equals the linear-map trace of
`(meanBerwaldEndomorphism F x y) ^ a`. -/
theorem firstIntegralPowerTrace_eq_linearMap_trace (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (a : ℕ) :
    firstIntegralPowerTrace F x y a =
      LinearMap.trace ℝ (𝔼 n) ((meanBerwaldEndomorphism F x y) ^ a).toLinearMap := by
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ B, firstIntegralPowerTrace_apply]
  have hpow : LinearMap.toMatrix B B ((meanBerwaldEndomorphism F x y) ^ a).toLinearMap =
      (scaledMeanBerwaldEndoMatrix F x y) ^ a := by
    induction a with
    | zero => rw [pow_zero, pow_zero]; exact LinearMap.toMatrix_one B
    | succ k ih =>
      rw [pow_succ, pow_succ, show ((meanBerwaldEndomorphism F x y) ^ k *
          meanBerwaldEndomorphism F x y).toLinearMap =
        ((meanBerwaldEndomorphism F x y) ^ k).toLinearMap *
          (meanBerwaldEndomorphism F x y).toLinearMap from rfl,
        LinearMap.toMatrix_mul B, ih, meanBerwaldEndomorphism_toMatrix_eq]
  rw [hpow]
variable {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)} {x y : 𝔼 n}
/-- Radial annihilation of the scaled mean Berwald endomorphism matrix: `A(x, y) *ᵥ y = 0`. -/
theorem scaledMeanBerwaldEndoMatrix_mulVec_self (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : scaledMeanBerwaldEndoMatrix F x y *ᵥ y.ofLp = 0 := by
  rw [scaledMeanBerwaldEndoMatrix_def, smul_mulVec, ← mulVec_mulVec,
    meanBerwaldMatrix_mulVec_self_aux hU hF hx hy, mulVec_zero, smul_zero]

/-- Radial annihilation of `meanBerwaldEndomorphism`: `A(x, y)(y) = 0`. -/
theorem meanBerwaldEndomorphism_apply_self (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : meanBerwaldEndomorphism F x y y = 0 := by
  rw [meanBerwaldEndomorphism_apply, scaledMeanBerwaldEndoMatrix_mulVec_self hU hF hx hy]; rfl

/-- Since `y ≠ 0` lies in `ker(A)`, the determinant of `scaledMeanBerwaldEndoMatrix` vanishes. -/
theorem det_scaledMeanBerwaldEndoMatrix_eq_zero (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : (scaledMeanBerwaldEndoMatrix F x y).det = 0 := by
  rw [← Matrix.charpolyShiftCoeff_self]
  exact Matrix.charpolyShiftCoeff_self_eq_zero_of_mulVec_eq_zero
    (fun h ↦ hy (by ext i; exact congrFun h i))
    (scaledMeanBerwaldEndoMatrix_mulVec_self hU hF hx hy)

/-- Zeroth characteristic polynomial coefficient: `g_0 = 1`. -/
@[simp] theorem firstIntegralCharpolyCoeff_zero (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    firstIntegralCharpolyCoeff F x y 0 = 1 := by
  rw [firstIntegralCharpolyCoeff_def, Matrix.charpolyShiftCoeff_zero]

/-- First characteristic polynomial coefficient equals the first power trace: `g_1 = f_1`. -/
theorem firstIntegralCharpolyCoeff_one (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    firstIntegralCharpolyCoeff F x y 1 = firstIntegralPowerTrace F x y 1 := by
  rw [firstIntegralCharpolyCoeff_def, Matrix.charpolyShiftCoeff_one, firstIntegralPowerTrace_apply,
    pow_one]

/-- Top characteristic polynomial coefficient vanishes: `g_n = det(A) = 0`. -/
theorem firstIntegralCharpolyCoeff_self (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : firstIntegralCharpolyCoeff F x y n = 0 := by
  rw [firstIntegralCharpolyCoeff_def, Matrix.charpolyShiftCoeff_self,
    det_scaledMeanBerwaldEndoMatrix_eq_zero hU hF hx hy]

/-- Positive `0`-homogeneity of `scaledMeanBerwaldEndoMatrix F x` on `{0}ᶜ`. -/
theorem isPosHomogeneousOn_scaledMeanBerwaldEndoMatrix (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) :
    LorentzFinsler.IsPosHomogeneousOn 0 ({(0 : 𝔼 n)}ᶜ : Set (𝔼 n))
      (scaledMeanBerwaldEndoMatrix F x) := fun y hy t ht ↦ by
  have hFx := hF.2 x hx
  have hg : fundamentalMatrix (F x) (t • y) = fundamentalMatrix (F x) y := by
    simpa only [Real.rpow_zero, one_smul] using hFx.isPosHomogeneousOn_fundamentalMatrix hy ht
  have hE : meanBerwaldMatrix F x (t • y) = t⁻¹ • meanBerwaldMatrix F x y := by
    ext i j
    simp only [meanBerwaldMatrix_apply, meanBerwaldCurvature_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hF.isPosHomogeneousOn_berwaldCurvature hU hx hy ht, Real.rpow_neg_one]
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
  rw [Real.rpow_zero, one_smul, scaledMeanBerwaldEndoMatrix_def, scaledMeanBerwaldEndoMatrix_def,
    hFx.smul_pos ht y, hg, hE, Matrix.mul_smul, smul_smul]
  congr 1; field_simp [ht.ne']

/-- Positive `0`-homogeneity of `firstIntegralPowerTrace F x · a`. -/
theorem firstIntegralPowerTrace_smul_pos (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) (a : ℕ) :
    firstIntegralPowerTrace F x (t • y) a = firstIntegralPowerTrace F x y a := by
  have hA := isPosHomogeneousOn_scaledMeanBerwaldEndoMatrix hU hF hx hy ht
  rw [Real.rpow_zero, one_smul] at hA
  rw [firstIntegralPowerTrace_apply, firstIntegralPowerTrace_apply, hA]

/-- Positive `0`-homogeneity of `firstIntegralCharpolyCoeff F x · a`. -/
theorem firstIntegralCharpolyCoeff_smul_pos (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) (a : ℕ) :
    firstIntegralCharpolyCoeff F x (t • y) a = firstIntegralCharpolyCoeff F x y a := by
  have hA := isPosHomogeneousOn_scaledMeanBerwaldEndoMatrix hU hF hx hy ht
  rw [Real.rpow_zero, one_smul] at hA
  rw [firstIntegralCharpolyCoeff_def, firstIntegralCharpolyCoeff_def, hA]

/-- Newton--Hessenberg determinant representation: `g_a = newtonDet f a`. -/
theorem firstIntegralCharpolyCoeff_eq_newtonDet (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (a : ℕ) :
    firstIntegralCharpolyCoeff F x y a = Matrix.newtonDet (firstIntegralPowerTrace F x y) a := by
  rw [firstIntegralCharpolyCoeff_def]
  exact (Matrix.newtonDet_eq_charpolyShiftCoeff (scaledMeanBerwaldEndoMatrix F x y) a).symm

/-- Smoothness of `scaledMeanBerwaldEndoMatrix F` on `U ×ˢ {0}ᶜ`. -/
theorem contDiffOn_scaledMeanBerwaldEndoMatrix (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (uncurry (scaledMeanBerwaldEndoMatrix F)) (U ×ˢ ({(0 : 𝔼 n)}ᶜ : Set (𝔼 n))) := by
  have hE := contDiffOn_meanBerwaldCurvature hU hF
  let e : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hEntry : ∀ i j : Fin n,
      ContDiffOn ℝ ∞ (fun p : T𝔼 n ↦ scaledMeanBerwaldEndoMatrix F p.1 p.2 i j) (SlitSet U) := by
    intro i j
    simp_rw [scaledMeanBerwaldEndoMatrix_def, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
      meanBerwaldMatrix_apply]
    refine (contDiffOn_const.mul hF.1).mul (ContDiffOn.sum fun k _ ↦
      (contDiffOn_fundamentalMatrix_inv_entry hU hF i k).mul
        ((hE.clm_apply contDiffOn_const).clm_apply contDiffOn_const))
  exact (e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
    hEntry i j)).congr fun p _ ↦ by ext i j; rfl

/-- Smoothness of `meanBerwaldEndomorphism F` on `U ×ˢ {0}ᶜ`. -/
theorem contDiffOn_meanBerwaldEndomorphism (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (uncurry (meanBerwaldEndomorphism F)) (U ×ˢ ({(0 : 𝔼 n)}ᶜ : Set (𝔼 n))) := by
  let Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (𝔼 n →L[ℝ] 𝔼 n) :=
    { toFun := fun A ↦ ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
        (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext u i; simp
      map_smul' := fun _ _ ↦ by ext u i; simp }
  exact Φ.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_scaledMeanBerwaldEndoMatrix hU hF)

/-- Smoothness of `firstIntegralPowerTrace F · · a` on `U ×ˢ {0}ᶜ`. -/
theorem contDiffOn_firstIntegralPowerTrace (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (a : ℕ) :
    ContDiffOn ℝ ∞ (fun p : T𝔼 n ↦ firstIntegralPowerTrace F p.1 p.2 a)
      (U ×ˢ ({(0 : 𝔼 n)}ᶜ : Set (𝔼 n))) := by
  have hA := contDiffOn_scaledMeanBerwaldEndoMatrix hU hF
  have hEntry : ∀ i j : Fin n,
      ContDiffOn ℝ ∞ (fun p : T𝔼 n ↦ scaledMeanBerwaldEndoMatrix F p.1 p.2 i j) (SlitSet U) :=
    fun i j ↦ by
      let projIJ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact projIJ.toContinuousLinearMap.contDiff.comp_contDiffOn hA
  have hPow : ∀ k : ℕ, ∀ i j : Fin n,
      ContDiffOn ℝ ∞ (fun p : T𝔼 n ↦ ((scaledMeanBerwaldEndoMatrix F p.1 p.2) ^ k) i j)
        (SlitSet U) := fun k ↦ by
    induction k with
    | zero => intro _ _; simp only [pow_zero]; exact contDiffOn_const
    | succ m ih =>
      intro i j; simp_rw [pow_succ, Matrix.mul_apply]
      exact ContDiffOn.sum fun r _ ↦ (ih i r).mul (hEntry r j)
  simp_rw [firstIntegralPowerTrace_apply, Matrix.trace, Matrix.diag_apply]
  exact ContDiffOn.sum fun i _ ↦ hPow a i i

/-- Smoothness of `firstIntegralCharpolyCoeff F · · a` on `U ×ˢ {0}ᶜ`. -/
theorem contDiffOn_firstIntegralCharpolyCoeff (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (a : ℕ) :
    ContDiffOn ℝ ∞ (fun p : T𝔼 n ↦ firstIntegralCharpolyCoeff F p.1 p.2 a)
      (U ×ˢ ({(0 : 𝔼 n)}ᶜ : Set (𝔼 n))) := by
  simp_rw [firstIntegralCharpolyCoeff_eq_newtonDet, Matrix.newtonDet_def]
  refine contDiffOn_const.mul (contDiffOn_matrix_det fun i j ↦ ?_)
  simp_rw [Matrix.newtonHessenbergMatrix_apply]
  split_ifs
  · exact contDiffOn_firstIntegralPowerTrace hU hF _
  · exact contDiffOn_const
  · exact contDiffOn_const

end SpectralInvariants

/-! ### 4. Two Independent Proofs of First Integrals under Vanishing $\chi$-Curvature -/

section FirstIntegralProofs
variable {n : ℕ} {σ : 𝔼 n → ℝ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)} {x y : 𝔼 n}
/-- If `∇ E = 0` at `(x, y)`, then the scaled mean Berwald endomorphism satisfies `∇ A = 0`
at `(x, y)`. -/
theorem dynamicalCovDerivEndo_meanBerwaldEndomorphism_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0)
    (hE0 : dynamicalCovDerivBilin F (meanBerwaldCurvature F) x y = 0) :
    dynamicalCovDerivEndo F (meanBerwaldEndomorphism F) x y = 0 := by
  let B : 𝔼 n → 𝔼 n → (𝔼 n →L[ℝ] 𝔼 n →L[ℝ] ℝ) :=
    fun z w ↦ (2 * F z w) • meanBerwaldCurvature F z w
  have hA_diff : DifferentiableAt ℝ (uncurry (meanBerwaldEndomorphism F)) (x, y) :=
    ((contDiffOn_meanBerwaldEndomorphism hU hF).contDiffAt
      (mem_nhds_slit hU hx hy)).differentiableAt (by simp)
  have hF_diff : DifferentiableAt ℝ (uncurry F) (x, y) :=
    (hF.1.contDiffAt (mem_nhds_slit hU hx hy)).differentiableAt (by simp)
  have hE_diff : DifferentiableAt ℝ (uncurry (meanBerwaldCurvature F)) (x, y) :=
    ((contDiffOn_meanBerwaldCurvature hU hF).contDiffAt
      (mem_nhds_slit hU hx hy)).differentiableAt (by simp)
  have hB_diff : DifferentiableAt ℝ (uncurry B) (x, y) := by
    have hsm := (hF_diff.const_mul 2).fun_smul hE_diff
    exact hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ rfl)
  have hB0 : dynamicalCovDerivBilin F B x y = 0 := by
    have hGB : ∀ u v, geodesicSprayDeriv F B x y u v =
        (2 * F x y) * geodesicSprayDeriv F (meanBerwaldCurvature F) x y u v := fun u v ↦ by
      let ev : (𝔼 n →L[ℝ] 𝔼 n →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (𝔼 n →L[ℝ] ℝ) u)
      have hevB : geodesicSprayDeriv F B x y u v =
          geodesicSprayDeriv F (fun z w ↦ B z w u v) x y := by
        have h1 := DFunLike.congr_fun
          (ev.hasFDerivAt.comp (x, y) hB_diff.hasFDerivAt).fderiv (y, -(2 : ℝ) • sprayCoeff F x y)
        exact h1.symm
      have hevE : geodesicSprayDeriv F (meanBerwaldCurvature F) x y u v =
          geodesicSprayDeriv F (fun z w ↦ meanBerwaldCurvature F z w u v) x y := by
        have h1 := DFunLike.congr_fun
          (ev.hasFDerivAt.comp (x, y) hE_diff.hasFDerivAt).fderiv (y, -(2 : ℝ) • sprayCoeff F x y)
        exact h1.symm
      have hEuv_d : DifferentiableAt ℝ
          (uncurry fun z w ↦ meanBerwaldCurvature F z w u v) (x, y) :=
        (ev.differentiableAt.comp (x, y) hE_diff).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ rfl)
      rw [hevB, show (fun z w ↦ B z w u v) =
          fun z w ↦ (2 * F z w) * meanBerwaldCurvature F z w u v from
            funext fun z ↦ funext fun w ↦ by simp [B, smul_eq_mul],
        geodesicSprayDeriv_mul (hF_diff.const_mul 2) hEuv_d,
        geodesicSprayDeriv_const_mul 2 hF_diff, geodesicSprayDeriv_self_eq_zero hU hF hx hy,
        mul_zero, zero_mul, zero_add, ← hevE]
    ext u v
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun hE0 u) v
    simp only [dynamicalCovDerivBilin_apply, zero_apply] at h0 ⊢
    rw [hGB]; simp only [B, smul_apply, smul_eq_mul]; linear_combination (2 * F x y) * h0
  exact dynamicalCovDerivEndo_inv_mul_eq_zero_of_eq_zero hU hF hx hy hA_diff
    (fun z hz w hw u v ↦ by
      simp only [B, smul_apply, smul_eq_mul]
      exact (fundamentalTensor_meanBerwaldEndomorphism hU hF hz hw u v).symm) hB0

/-- **First Proof (Dynamical Covariant Derivative Route):** When `χ_σ = 0` on `U ×ˢ {0}ᶜ`, every
power-trace invariant `f_a` is a first integral of the geodesic spray: `G(f_a) = 0`. -/
theorem geodesicSprayDeriv_firstIntegralPowerTrace_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith σ F z w = 0) (hx : x ∈ U) (hy : y ≠ 0) (a : ℕ) :
    geodesicSprayDeriv F (fun z w ↦ firstIntegralPowerTrace F z w a) x y = 0 := by
  have h31 := (dynamicalCovDerivMeanBerwald_tfae hU hF hσ_cd hσ_pos).out 3 1
  have hE0 := h31.mp ⟨0, fun _ _ _ _ ↦ by simp, fun z hz w hw ↦ by simp [hχ z hz w hw]⟩ x hx y hy
  have hA0 := dynamicalCovDerivEndo_meanBerwaldEndomorphism_eq_zero hU hF hx hy hE0
  have hA_diff : DifferentiableAt ℝ (uncurry (meanBerwaldEndomorphism F)) (x, y) :=
    ((contDiffOn_meanBerwaldEndomorphism hU hF).contDiffAt
      (mem_nhds_slit hU hx hy)).differentiableAt (by simp)
  rw [show (fun z w ↦ firstIntegralPowerTrace F z w a) = fun z w ↦
      LinearMap.trace ℝ (𝔼 n) ((meanBerwaldEndomorphism F z w) ^ a).toLinearMap from
    funext fun z ↦ funext fun w ↦ firstIntegralPowerTrace_eq_linearMap_trace F z w a]
  exact geodesicSprayDeriv_trace_pow_eq_zero_of_dynamicalCovDerivEndo_eq_zero hA_diff hA0 a

private lemma newton_geodesicSprayDeriv_recurrence (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * geodesicSprayDeriv F
        (fun z w ↦ firstIntegralCharpolyCoeff F z w (r + 1)) x y =
      ∑ k ∈ Finset.Icc 1 (r + 1),
        (-1 : ℝ) ^ (k - 1) * (geodesicSprayDeriv F
            (fun z w ↦ firstIntegralPowerTrace F z w k) x y *
            firstIntegralCharpolyCoeff F x y (r + 1 - k) +
          firstIntegralPowerTrace F x y k * geodesicSprayDeriv F
            (fun z w ↦ firstIntegralCharpolyCoeff F z w (r + 1 - k)) x y) := by
  have hfd_g : ∀ k, DifferentiableAt ℝ
      (uncurry fun z w ↦ firstIntegralCharpolyCoeff F z w k) (x, y) := fun k ↦
    ((contDiffOn_firstIntegralCharpolyCoeff hU hF k).contDiffAt
      (mem_nhds_slit hU hx hy)).differentiableAt (by simp)
  have hfd_f : ∀ k, DifferentiableAt ℝ
      (uncurry fun z w ↦ firstIntegralPowerTrace F z w k) (x, y) := fun k ↦
    ((contDiffOn_firstIntegralPowerTrace hU hF k).contDiffAt
      (mem_nhds_slit hU hx hy)).differentiableAt (by simp)
  have hrec : (fun z w ↦ ((r + 1 : ℕ) : ℝ) * firstIntegralCharpolyCoeff F z w (r + 1)) =
      fun z w ↦ ∑ k ∈ Finset.Icc 1 (r + 1),
        (-1 : ℝ) ^ (k - 1) * firstIntegralPowerTrace F z w k *
          firstIntegralCharpolyCoeff F z w (r + 1 - k) :=
    funext fun z ↦ funext fun w ↦ by
      simp_rw [firstIntegralCharpolyCoeff_def, firstIntegralPowerTrace_apply]
      exact Matrix.mul_charpolyShiftCoeff_eq_sum (scaledMeanBerwaldEndoMatrix F z w) (r + 1)
  have hG := congrArg (fun h ↦ geodesicSprayDeriv F h x y) hrec
  rw [geodesicSprayDeriv_const_mul _ (hfd_g (r + 1)), geodesicSprayDeriv_sum (fun k _ ↦
    ((differentiableAt_const _).mul (hfd_f k)).mul (hfd_g (r + 1 - k)))] at hG
  refine hG.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [geodesicSprayDeriv_mul ((differentiableAt_const _).mul (hfd_f k)) (hfd_g (r + 1 - k)),
    geodesicSprayDeriv_const_mul _ (hfd_f k)]; ring

/-- Newton's recurrence transfers `G(f_k) = 0` (for all `k`) to `G(g_a) = 0` (for all `a`). -/
theorem geodesicSprayDeriv_firstIntegralCharpolyCoeff_eq_zero_of_powerTrace (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0)
    (hpt : ∀ k, geodesicSprayDeriv F (fun z w ↦ firstIntegralPowerTrace F z w k) x y = 0)
    (a : ℕ) :
    geodesicSprayDeriv F (fun z w ↦ firstIntegralCharpolyCoeff F z w a) x y = 0 := by
  induction a using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [show (fun z w ↦ firstIntegralCharpolyCoeff F z w 0) = fun _ _ ↦ (1 : ℝ) from
        funext fun z ↦ funext fun w ↦ firstIntegralCharpolyCoeff_zero F z w]
      exact geodesicSprayDeriv_const 1
    | succ r =>
      have hG := newton_geodesicSprayDeriv_recurrence hU hF hx hy r
      rw [Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [hpt k, ih (r + 1 - k) (by omega)]; ring] at hG
      exact (mul_eq_zero.mp hG).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))

/-- Under vanishing $\chi$-curvature (`C²` positive density `σ`), every characteristic polynomial
coefficient `g_a` is a first integral of the geodesic spray: `G(g_a) = 0`. -/
theorem geodesicSprayDeriv_firstIntegralCharpolyCoeff_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith σ F z w = 0) (hx : x ∈ U) (hy : y ≠ 0) (a : ℕ) :
    geodesicSprayDeriv F (fun z w ↦ firstIntegralCharpolyCoeff F z w a) x y = 0 :=
  geodesicSprayDeriv_firstIntegralCharpolyCoeff_eq_zero_of_powerTrace hU hF hx hy
    (geodesicSprayDeriv_firstIntegralPowerTrace_eq_zero hU hF hσ_cd hσ_pos hχ hx hy) a

/-- **Second Proof (Invariant `(2n - 1)`-Forms Route):** When `χ_σ = 0` on `U ×ˢ {0}ᶜ` for `n ≥ 1`,
Reeb invariance of the top sphere forms `Ω_a = g_{n - a} • Ω_F` directly implies `G(g_a) = 0`. -/
theorem geodesicSprayDeriv_firstIntegralCharpolyCoeff_eq_zero_via_forms (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hn : 1 ≤ n) {a : ℕ} (ha : a ≤ n) (hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith σ F z w = 0)
    (hx : x ∈ U) (hy : y ≠ 0) :
    geodesicSprayDeriv F (fun z w ↦ firstIntegralCharpolyCoeff F z w a) x y = 0 := by
  have hEL : ∀ z ∈ U, ∀ w ≠ 0, eulerLagrangeSCurvatureWith σ F z w = 0 := fun z hz w hw ↦
    (eulerLagrangeSCurvatureWith_eq_zero_iff hU hF hσ_cd hσ_pos hz hw).mpr (hχ z hz w hw)
  rw [geodesicSprayDeriv_apply, show uncurry (fun z w ↦ firstIntegralCharpolyCoeff F z w a) =
      fun p : T𝔼 n ↦ firstIntegralCharpolyCoeff F p.1 p.2 a from funext fun ⟨_, _⟩ ↦ rfl]
  simpa only [sprayVector_def] using
    fderiv_firstIntegralCharpolyCoeff_sprayVector_eq_zero hU hF hσ_cd hσ_pos hn ha hEL hx hy

/-- Newton's recurrence transfers `G(g_k) = 0` (for `k ≤ n`) to `G(f_a) = 0` (for all `a`). -/
theorem geodesicSprayDeriv_firstIntegralPowerTrace_eq_zero_of_charpoly (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0)
    (hch : ∀ k ≤ n, geodesicSprayDeriv F (fun z w ↦ firstIntegralCharpolyCoeff F z w k) x y = 0)
    (a : ℕ) :
    geodesicSprayDeriv F (fun z w ↦ firstIntegralPowerTrace F z w a) x y = 0 := by
  have hch_all : ∀ k, geodesicSprayDeriv F
      (fun z w ↦ firstIntegralCharpolyCoeff F z w k) x y = 0 := fun k ↦ by
    by_cases hk : k ≤ n
    · exact hch k hk
    · rw [show (fun z w ↦ firstIntegralCharpolyCoeff F z w k) = fun _ _ ↦ (0 : ℝ) from
        funext fun z ↦ funext fun w ↦ by
          rw [firstIntegralCharpolyCoeff_def, Matrix.charpolyShiftCoeff_of_gt _ (by omega)]]
      exact geodesicSprayDeriv_const 0
  induction a using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [show (fun z w ↦ firstIntegralPowerTrace F z w 0) = fun _ _ ↦ (n : ℝ) from
        funext fun z ↦ funext fun w ↦ firstIntegralPowerTrace_zero F z w]
      exact geodesicSprayDeriv_const (n : ℝ)
    | succ r =>
      have hG := newton_geodesicSprayDeriv_recurrence hU hF hx hy r
      rw [hch_all (r + 1), mul_zero, ← Finset.add_sum_erase _ _
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)] at hG
      have herase : ∑ k ∈ (Finset.Icc 1 (r + 1)).erase (r + 1),
          (-1 : ℝ) ^ (k - 1) * (geodesicSprayDeriv F
              (fun z w ↦ firstIntegralPowerTrace F z w k) x y *
              firstIntegralCharpolyCoeff F x y (r + 1 - k) +
            firstIntegralPowerTrace F x y k * geodesicSprayDeriv F
              (fun z w ↦ firstIntegralCharpolyCoeff F z w (r + 1 - k)) x y) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : k ≠ r + 1 := Finset.ne_of_mem_erase hk
        have hk_le : k ≤ r + 1 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).2
        rw [ih k (by omega), hch_all (r + 1 - k)]; ring
      rw [herase, add_zero, Nat.sub_self, firstIntegralCharpolyCoeff_zero, hch_all 0, mul_zero,
        add_zero, mul_one, Nat.add_sub_cancel] at hG
      exact (mul_eq_zero.mp hG.symm).resolve_left (pow_ne_zero r (by norm_num))

/-- When `χ_σ = 0`, every power-trace invariant `f_a` is constant along Finsler geodesics. -/
theorem const_along_geodesic_firstIntegralPowerTrace (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith σ F z w = 0) {γ : ℝ → 𝔼 n} {I : Set ℝ}
    (hI : Convex ℝ I) (hγU : ∀ t ∈ I, γ t ∈ U) (hγ_ne : ∀ t ∈ I, deriv γ t ≠ 0)
    (hγ : IsFinslerGeodesic F γ I) (a : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    firstIntegralPowerTrace F (γ t₁) (deriv γ t₁) a =
      firstIntegralPowerTrace F (γ t₂) (deriv γ t₂) a :=
  const_along_geodesic_of_geodesicSprayDeriv_eq_zero
    (f := fun z w ↦ firstIntegralPowerTrace F z w a) hI hγU hγ_ne hγ
    (fun t ht ↦ (((contDiffOn_firstIntegralPowerTrace hU hF a).contDiffAt
      (mem_nhds_slit hU (hγU t ht) (hγ_ne t ht))).differentiableAt
        (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ rfl))
    (fun z hz w hw ↦ geodesicSprayDeriv_firstIntegralPowerTrace_eq_zero hU hF hσ_cd hσ_pos hχ
      hz hw a) ht₁ ht₂

/-- When `χ_σ = 0`, every characteristic polynomial coefficient `g_a` is constant along Finsler
geodesics. -/
theorem const_along_geodesic_firstIntegralCharpolyCoeff (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith σ F z w = 0) {γ : ℝ → 𝔼 n} {I : Set ℝ}
    (hI : Convex ℝ I) (hγU : ∀ t ∈ I, γ t ∈ U) (hγ_ne : ∀ t ∈ I, deriv γ t ≠ 0)
    (hγ : IsFinslerGeodesic F γ I) (a : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    firstIntegralCharpolyCoeff F (γ t₁) (deriv γ t₁) a =
      firstIntegralCharpolyCoeff F (γ t₂) (deriv γ t₂) a :=
  const_along_geodesic_of_geodesicSprayDeriv_eq_zero
    (f := fun z w ↦ firstIntegralCharpolyCoeff F z w a) hI hγU hγ_ne hγ
    (fun t ht ↦ (((contDiffOn_firstIntegralCharpolyCoeff hU hF a).contDiffAt
      (mem_nhds_slit hU (hγU t ht) (hγ_ne t ht))).differentiableAt
        (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ rfl))
    (fun z hz w hw ↦ geodesicSprayDeriv_firstIntegralCharpolyCoeff_eq_zero hU hF hσ_cd hσ_pos hχ
      hz hw a) ht₁ ht₂

/-- For scalar flag curvature independent of direction (`K(x, y) = κ(x)`), `f_a` is constant along
geodesics. -/
theorem IsScalarFlagCurvatureOn.const_along_geodesic_firstIntegralPowerTrace {κ : 𝔼 n → ℝ}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hK : IsScalarFlagCurvatureOn F U (fun x _ ↦ κ x)) {γ : ℝ → 𝔼 n} {I : Set ℝ}
    (hI : Convex ℝ I) (hγU : ∀ t ∈ I, γ t ∈ U) (hγ_ne : ∀ t ∈ I, deriv γ t ≠ 0)
    (hγ : IsFinslerGeodesic F γ I) (a : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    firstIntegralPowerTrace F (γ t₁) (deriv γ t₁) a =
      firstIntegralPowerTrace F (γ t₂) (deriv γ t₂) a :=
  FinslerGeometry.const_along_geodesic_firstIntegralPowerTrace (σ := fun _ ↦ 1) hU hF
    contDiffOn_const (fun _ _ ↦ zero_lt_one)
    (fun _ hz _ hw ↦ hK.chiCurvatureWith_eq_zero hU hF contDiffOn_const (fun _ _ ↦ zero_lt_one)
      hz hw) hI hγU hγ_ne hγ a ht₁ ht₂

/-- For scalar flag curvature independent of direction (`K(x, y) = κ(x)`), `g_a` is constant along
geodesics. -/
theorem IsScalarFlagCurvatureOn.const_along_geodesic_firstIntegralCharpolyCoeff {κ : 𝔼 n → ℝ}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hK : IsScalarFlagCurvatureOn F U (fun x _ ↦ κ x)) {γ : ℝ → 𝔼 n} {I : Set ℝ}
    (hI : Convex ℝ I) (hγU : ∀ t ∈ I, γ t ∈ U) (hγ_ne : ∀ t ∈ I, deriv γ t ≠ 0)
    (hγ : IsFinslerGeodesic F γ I) (a : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    firstIntegralCharpolyCoeff F (γ t₁) (deriv γ t₁) a =
      firstIntegralCharpolyCoeff F (γ t₂) (deriv γ t₂) a :=
  FinslerGeometry.const_along_geodesic_firstIntegralCharpolyCoeff (σ := fun _ ↦ 1) hU hF
    contDiffOn_const (fun _ _ ↦ zero_lt_one)
    (fun _ hz _ hw ↦ hK.chiCurvatureWith_eq_zero hU hF contDiffOn_const (fun _ _ ↦ zero_lt_one)
      hz hw) hI hγU hγ_ne hγ a ht₁ ht₂

/-- For constant flag curvature `k`, `f_a` is constant along geodesics. -/
theorem IsConstantFlagCurvatureOn.const_along_geodesic_firstIntegralPowerTrace {k : ℝ}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (hK : IsConstantFlagCurvatureOn F U k)
    {γ : ℝ → 𝔼 n} {I : Set ℝ} (hI : Convex ℝ I) (hγU : ∀ t ∈ I, γ t ∈ U)
    (hγ_ne : ∀ t ∈ I, deriv γ t ≠ 0) (hγ : IsFinslerGeodesic F γ I) (a : ℕ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    firstIntegralPowerTrace F (γ t₁) (deriv γ t₁) a =
      firstIntegralPowerTrace F (γ t₂) (deriv γ t₂) a :=
  IsScalarFlagCurvatureOn.const_along_geodesic_firstIntegralPowerTrace hU hF hK hI hγU hγ_ne hγ a
    ht₁ ht₂

/-- For constant flag curvature `k`, `g_a` is constant along geodesics. -/
theorem IsConstantFlagCurvatureOn.const_along_geodesic_firstIntegralCharpolyCoeff {k : ℝ}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (hK : IsConstantFlagCurvatureOn F U k)
    {γ : ℝ → 𝔼 n} {I : Set ℝ} (hI : Convex ℝ I) (hγU : ∀ t ∈ I, γ t ∈ U)
    (hγ_ne : ∀ t ∈ I, deriv γ t ≠ 0) (hγ : IsFinslerGeodesic F γ I) (a : ℕ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    firstIntegralCharpolyCoeff F (γ t₁) (deriv γ t₁) a =
      firstIntegralCharpolyCoeff F (γ t₂) (deriv γ t₂) a :=
  IsScalarFlagCurvatureOn.const_along_geodesic_firstIntegralCharpolyCoeff hU hF hK hI hγU hγ_ne hγ
    a ht₁ ht₂

end FirstIntegralProofs

/-! ### 5. Explicit Formulas for `g_{n - 1}` and `f_1 = g_1` -/

section ExplicitFormulas
variable {n : ℕ} {σ : 𝔼 n → ℝ} {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)} {x y : 𝔼 n}
/-- Bordered-determinant formula for `g_{n - 1}` divided by `det(g)`. -/
theorem firstIntegralCharpolyCoeff_sub_one_eq_neg_borderedDet_div (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hn : 1 ≤ n) (hx : x ∈ U) (hy : y ≠ 0) :
    firstIntegralCharpolyCoeff F x y (n - 1) =
      -((fundamentalMatrix (F x) y).det⁻¹) *
        (Matrix.rankOneBorderedMatrix ((2 * F x y) • meanBerwaldMatrix F x y)
          (fun i ↦ partialDeriv (F x) y i) (fun j ↦ partialDeriv (F x) y j) 0).det := by
  have hdet_ne : (fundamentalMatrix (F x) y).det ≠ 0 :=
    ((hF.2 x hx).fundamentalMatrix_posDef hy).det_pos.ne'
  have h := firstIntegralCharpolyCoeff_sub_one_eq_neg_borderedDet hU hF hn hx hy
  simp_rw [← partialDeriv_apply] at h
  calc firstIntegralCharpolyCoeff F x y (n - 1)
      = (fundamentalMatrix (F x) y).det⁻¹ *
          ((fundamentalMatrix (F x) y).det * firstIntegralCharpolyCoeff F x y (n - 1)) := by
        rw [inv_mul_cancel_left₀ hdet_ne]
    _ = -((fundamentalMatrix (F x) y).det⁻¹) * _ := by rw [h]; ring

/-- Explicit rank-one-perturbation determinant formula for `g_{n - 1}`. -/
theorem firstIntegralCharpolyCoeff_sub_one_eq_det_div (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hn : 1 ≤ n) (hx : x ∈ U) (hy : y ≠ 0) :
    firstIntegralCharpolyCoeff F x y (n - 1) =
      (fundamentalMatrix (F x) y).det⁻¹ *
        ((2 * F x y) • meanBerwaldMatrix F x y +
          Matrix.of fun i j ↦ partialDeriv (F x) y i * partialDeriv (F x) y j).det := by
  have hE : ((2 * F x y) • meanBerwaldMatrix F x y) *ᵥ y.ofLp = 0 := by
    rw [smul_mulVec, meanBerwaldMatrix_mulVec_self_aux hU hF hx hy, smul_zero]
  have hbd := Matrix.borderedDet_eq_neg_det_add_mulVec
    (fun h ↦ hy (by ext i; exact congrFun h i)) hE
    (fun i ↦ partialDeriv (F x) y i) (fun j ↦ partialDeriv (F x) y j)
  rw [firstIntegralCharpolyCoeff_sub_one_eq_neg_borderedDet_div hU hF hn hx hy,
    neg_mul, ← mul_neg, ← hbd]

/-- Sharp Cartan--Landsberg trace formula for `f_1 = g_1`. -/
theorem firstIntegralPowerTrace_one_eq_cartan_landsberg (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    firstIntegralPowerTrace F x y 1 =
      F x y * ∑ i : Fin n, ∑ j : Fin n,
        (fundamentalMatrix (F x) y)⁻¹ i j *
          (berwaldHorizCovDerivCartan F x y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
            fderiv ℝ (meanLandsbergCovector σ F x) y
              (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) := by
  rw [firstIntegralPowerTrace_apply, pow_one, scaledMeanBerwaldEndoMatrix_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    meanBerwaldMatrix_apply]
  rw [← Finset.mul_sum]
  have hterm : ∀ i j : Fin n,
      (fundamentalMatrix (F x) y)⁻¹ i j * meanBerwaldCurvature F x y (stdE j) (stdE i) =
        (1 / 2 : ℝ) * ((fundamentalMatrix (F x) y)⁻¹ i j *
          (berwaldHorizCovDerivCartan F x y (stdE i) (stdE j) +
            fderiv ℝ (meanLandsbergCovector σ F x) y (stdE j) (stdE i))) := fun i j ↦ by
    rw [meanBerwaldCurvature_symm hU hF hx hy (stdE j) (stdE i),
      meanBerwaldCurvature_eq_half_cartan_landsberg hU hF hσ_pos hx hy (stdE i) (stdE j)]; ring
  simp_rw [stdE] at hterm; simp_rw [hterm, ← Finset.mul_sum]; ring

/-- The unscaled Cartan--Landsberg trace differs from `f_1 = g_1` by the factor `(2 * F x y)⁻¹`. -/
theorem half_cartan_landsberg_trace_eq (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (fundamentalMatrix (F x) y)⁻¹ i j *
          (berwaldHorizCovDerivCartan F x y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
            fderiv ℝ (meanLandsbergCovector σ F x) y
              (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) =
      (2 * F x y)⁻¹ * firstIntegralPowerTrace F x y 1 := by
  have hFne : F x y ≠ 0 := ((hF.2 x hx).pos_of_ne_zero hy).ne'
  rw [firstIntegralPowerTrace_one_eq_cartan_landsberg hU hF hσ_pos hx hy]
  field_simp [hFne]

end ExplicitFormulas

/-! ### 6. Manifold-Level Lifting and Witnesses -/

section ManifoldLifting
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

section Defs
variable (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
/-- Manifold-level power-trace spectral invariant `f_a(x, y)` via `chartFinsler`. -/
@[expose] noncomputable def manifoldFirstIntegralPowerTrace (a : ℕ) (x : M)
    (y : TangentSpace (𝓡 n) x) : ℝ :=
  firstIntegralPowerTrace (chartFinsler n F x) (extChartAt (𝓡 n) x x)
    (tangentSpaceCastModel (𝓡 n) x y) a

/-- Definitional formula for `manifoldFirstIntegralPowerTrace`. -/
theorem manifoldFirstIntegralPowerTrace_def (a : ℕ) (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldFirstIntegralPowerTrace n F a x y =
      firstIntegralPowerTrace (chartFinsler n F x) (extChartAt (𝓡 n) x x)
        (tangentSpaceCastModel (𝓡 n) x y) a := rfl

/-- Evaluation formula for `manifoldFirstIntegralPowerTrace`. -/
@[simp, grind =] theorem manifoldFirstIntegralPowerTrace_apply (a : ℕ) (x : M)
    (y : TangentSpace (𝓡 n) x) :
    manifoldFirstIntegralPowerTrace n F a x y =
      firstIntegralPowerTrace (chartFinsler n F x) (extChartAt (𝓡 n) x x)
        (tangentSpaceCastModel (𝓡 n) x y) a := rfl

/-- Manifold-level characteristic polynomial coefficient `g_a(x, y)` via `chartFinsler`. -/
@[expose] noncomputable def manifoldFirstIntegralCharpolyCoeff (a : ℕ) (x : M)
    (y : TangentSpace (𝓡 n) x) : ℝ :=
  firstIntegralCharpolyCoeff (chartFinsler n F x) (extChartAt (𝓡 n) x x)
    (tangentSpaceCastModel (𝓡 n) x y) a

/-- Definitional formula for `manifoldFirstIntegralCharpolyCoeff`. -/
theorem manifoldFirstIntegralCharpolyCoeff_def (a : ℕ) (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldFirstIntegralCharpolyCoeff n F a x y =
      firstIntegralCharpolyCoeff (chartFinsler n F x) (extChartAt (𝓡 n) x x)
        (tangentSpaceCastModel (𝓡 n) x y) a := rfl

/-- Evaluation formula for `manifoldFirstIntegralCharpolyCoeff`. -/
@[simp, grind =] theorem manifoldFirstIntegralCharpolyCoeff_apply (a : ℕ) (x : M)
    (y : TangentSpace (𝓡 n) x) :
    manifoldFirstIntegralCharpolyCoeff n F a x y =
      firstIntegralCharpolyCoeff (chartFinsler n F x) (extChartAt (𝓡 n) x x)
        (tangentSpaceCastModel (𝓡 n) x y) a := rfl

/-- Chart-uniform vanishing of the coordinate $\chi$-curvature across every chart target
`(extChartAt (𝓡 n) α).target`. -/
@[expose] def HasVanishingChiCurvatureOnCharts : Prop :=
  ∀ (α : M) (u : EuclideanSpace ℝ (Fin n)), u ∈ (extChartAt (𝓡 n) α).target →
    ∀ v ≠ 0, chiCurvatureWith (fun _ ↦ (1 : ℝ)) (chartFinsler n F α) u v = 0

/-- Definitional formula for `HasVanishingChiCurvatureOnCharts`. -/
theorem hasVanishingChiCurvatureOnCharts_def :
    HasVanishingChiCurvatureOnCharts n F =
      (∀ (α : M) (u : EuclideanSpace ℝ (Fin n)), u ∈ (extChartAt (𝓡 n) α).target →
        ∀ v ≠ 0, chiCurvatureWith (fun _ ↦ (1 : ℝ)) (chartFinsler n F α) u v = 0) := rfl

end Defs

end ManifoldLifting
/-- Characterization of `HasVanishingChiCurvatureOnCharts`. -/
@[simp, grind =] theorem hasVanishingChiCurvatureOnCharts_iff {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} :
    HasVanishingChiCurvatureOnCharts n F ↔
      ∀ (α : M) (u : EuclideanSpace ℝ (Fin n)), u ∈ (extChartAt (𝓡 n) α).target →
        ∀ v ≠ 0, chiCurvatureWith (fun _ ↦ (1 : ℝ)) (chartFinsler n F α) u v = 0 := Iff.rfl

/-- When the Busemann--Hausdorff density is `C²` on each chart target,
`HasVanishingChiCurvatureOnCharts` implies `HasVanishingChiCurvature`. -/
theorem HasVanishingChiCurvatureOnCharts.hasVanishingChiCurvature {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hBH : ∀ α : M, ContDiffOn ℝ 2
      (fun u ↦ busemannHausdorffSigma (chartFinsler n F α u)) (extChartAt (𝓡 n) α).target)
    (hχ : HasVanishingChiCurvatureOnCharts n F) :
    HasVanishingChiCurvature n F := fun x y hy ↦ by
  have hopen : IsOpen (extChartAt (𝓡 n) x).target := isOpen_extChartAt_target x
  have hxmem : extChartAt (𝓡 n) x x ∈ (extChartAt (𝓡 n) x).target := mem_extChartAt_target x
  have hsm := hF.isSmoothFinslerMetricOn_chartFinsler x
  have hvy : tangentSpaceCastModel (𝓡 n) x y ≠ 0 := fun h0 ↦
    hy ((tangentSpaceCastModel (𝓡 n) x).map_eq_zero_iff.mp h0)
  ext w
  rw [manifoldChiCurvature_apply, chiCurvature_apply,
    chiCurvatureWith_eq_chiCurvatureWith_one hopen hsm (hBH x)
      (fun z hz ↦ (hsm.2 z hz).busemannHausdorffSigma_pos) hxmem hvy,
    hχ x (extChartAt (𝓡 n) x x) hxmem _ hvy]; rfl

/-- **Chartwise Manifold First-Integral Theorem:** For a smooth manifold Finsler structure with
chartwise vanishing $\chi$-curvature, both `f_a` and `g_a` have vanishing geodesic spray derivative
in every local chart. -/
theorem IsFinslerStructure.geodesicSprayDeriv_chartFinsler_firstIntegrals_eq_zero {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hχ : HasVanishingChiCurvatureOnCharts n F) (α : M) {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (extChartAt (𝓡 n) α).target) (hv : v ≠ 0) (a : ℕ) :
    geodesicSprayDeriv (chartFinsler n F α)
        (fun z w ↦ firstIntegralPowerTrace (chartFinsler n F α) z w a) u v = 0 ∧
      geodesicSprayDeriv (chartFinsler n F α)
        (fun z w ↦ firstIntegralCharpolyCoeff (chartFinsler n F α) z w a) u v = 0 := by
  have hopen : IsOpen (extChartAt (𝓡 n) α).target := isOpen_extChartAt_target α
  have hsm := hF.isSmoothFinslerMetricOn_chartFinsler α
  exact ⟨geodesicSprayDeriv_firstIntegralPowerTrace_eq_zero (σ := fun _ ↦ 1) hopen hsm
      contDiffOn_const (fun _ _ ↦ zero_lt_one) (hχ α) hu hv a,
    geodesicSprayDeriv_firstIntegralCharpolyCoeff_eq_zero (σ := fun _ ↦ 1) hopen hsm
      contDiffOn_const (fun _ _ ↦ zero_lt_one) (hχ α) hu hv a⟩

section Witnesses
private lemma scaledMeanBerwaldEndoMatrix_euclidean {n : ℕ} (x y : 𝔼 n) :
    scaledMeanBerwaldEndoMatrix (fun (_ w : 𝔼 n) ↦ ‖w‖) x y = 0 := by
  rw [scaledMeanBerwaldEndoMatrix_def]
  have hE : meanBerwaldMatrix (fun (_ w : 𝔼 n) ↦ ‖w‖) x y = 0 := by
    ext i j; simp [meanBerwaldMatrix_apply, meanBerwaldCurvature_apply, berwaldCurvature_euclidean]
  rw [hE, Matrix.mul_zero, smul_zero]

/-- Non-vacuity witness: on Euclidean space, `f_a = n` for `a = 0` and `0` for `a ≥ 1`. -/
theorem firstIntegralPowerTrace_euclidean {n : ℕ} (x y : 𝔼 n) (a : ℕ) :
    firstIntegralPowerTrace (fun (_ w : 𝔼 n) ↦ ‖w‖) x y a = if a = 0 then (n : ℝ) else 0 := by
  cases a with
  | zero => simp
  | succ k =>
    simp [firstIntegralPowerTrace_apply, scaledMeanBerwaldEndoMatrix_euclidean,
      zero_pow (Nat.succ_ne_zero k)]

/-- Non-vacuity witness: on Euclidean space, `g_a = 1` for `a = 0` and `0` for `a ≥ 1`. -/
theorem firstIntegralCharpolyCoeff_euclidean {n : ℕ} (x y : 𝔼 n) (a : ℕ) :
    firstIntegralCharpolyCoeff (fun (_ w : 𝔼 n) ↦ ‖w‖) x y a = if a = 0 then 1 else 0 := by
  cases a with
  | zero => simp
  | succ k =>
    rw [firstIntegralCharpolyCoeff_def, scaledMeanBerwaldEndoMatrix_euclidean,
      Matrix.charpolyShiftCoeff_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte, neg_zero]
    split_ifs with h
    · rw [Matrix.charmatrix_zero, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Polynomial.coeff_X_pow, ite_eq_right_iff]
      intro heq; omega
    · rfl

/-- The Euclidean Finsler structure has chartwise vanishing $\chi$-curvature. -/
theorem hasVanishingChiCurvatureOnCharts_euclideanFinsler {n : ℕ} :
    HasVanishingChiCurvatureOnCharts n
      (euclideanFinsler (fun (_ w : EuclideanSpace ℝ (Fin n)) ↦ ‖w‖)) := fun α u _ v _ ↦ by
  have hchart : chartFinsler n (euclideanFinsler (fun (_ w : 𝔼 n) ↦ ‖w‖)) α = fun _ w ↦ ‖w‖ := by
    ext p q
    rw [chartFinsler_apply, euclideanFinsler_apply, NormedSpace.fromTangentSpace_apply]
    have htriv := (trivializationAt (𝔼 n) (TangentSpace (𝓡 n)) α).symm_apply_apply_mk
      (mem_univ p) q
    rw [trivializationAt_model_space_apply] at htriv; exact congrArg norm htriv
  rw [hchart]; exact chiCurvatureWith_euclidean u v

private noncomputable abbrev witF (z w : 𝔼 2) : ℝ := ‖w‖ + z 0 * w 0

private abbrev witU : Set (𝔼 2) := {z : 𝔼 2 | |z 0| < (1 / 2 : ℝ)}

private lemma witU_open : IsOpen witU :=
  isOpen_lt (continuous_abs.comp (coordProj (0 : Fin 2)).continuous) continuous_const

private lemma witSmooth : IsSmoothFinslerMetricOn witF witU := by
  have hmul : ContDiff ℝ ∞ (fun p : T𝔼 2 ↦ p.1 0 * p.2 0) :=
    ((coordProj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (𝔼 2) (𝔼 2))).contDiff.mul
      ((coordProj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (𝔼 2) (𝔼 2))).contDiff
  refine ⟨(contDiffOn_snd.norm ℝ fun (p : T𝔼 2) (hp : p ∈ SlitSet witU) ↦ hp.2).add
    hmul.contDiffOn, fun z hz ↦ ?_⟩
  have hEq : witF z = randersNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (z 0 • stdE 0) := by
    ext w; rw [randersNorm_apply, riemannianNorm_one, real_inner_smul_left]
    simp [witF, stdE, EuclideanSpace.inner_single_left]
  rw [hEq]; refine isMinkowskiNorm_randersNorm Matrix.PosDef.one ?_
  rw [covectorNormSq_one, norm_smul, Real.norm_eq_abs,
    show ‖(stdE (0 : Fin 2) : 𝔼 2)‖ = 1 by simp [stdE, PiLp.norm_single], mul_one, sq_abs]
  have habs : |z 0| < 1 / 2 := hz; nlinarith [sq_abs (z 0), abs_nonneg (z 0)]

private lemma witSpray_zero {w : 𝔼 2} (hw : w ≠ 0) :
    sprayCoeff witF 0 w = (w 0 ^ 2 / (2 * ‖w‖)) • w := by
  have hFy : ∀ a, HasFDerivAt (witF a) ((‖w‖⁻¹ • innerSL ℝ w) + a 0 • coordProj 0) w := fun a ↦
    (TauCeti.hasFDerivAt_norm_of_ne hw).add ((coordProj (0 : Fin 2)).hasFDerivAt.const_mul (a 0))
  have hFx : HasFDerivAt (fun a : 𝔼 2 ↦ witF a w) (w 0 • coordProj 0) 0 :=
    ((hasFDerivAt_const ‖w‖ (0 : 𝔼 2)).add
      (((coordProj (0 : Fin 2)).hasFDerivAt (x := 0)).mul_const (w 0))).congr_fderiv
        (by ext u; simp [coordProj, smul_eq_mul])
  have hvel : ∀ a, velDerivHalfSq witF a w =
      witF a w • ((‖w‖⁻¹ • innerSL ℝ w) + a 0 • coordProj 0) := fun a ↦ by
    rw [show velDerivHalfSq witF a w = _ from (((hFy a).pow 2).const_mul (1 / 2 : ℝ)).fderiv]
    ext u; simp only [smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring
  have hrhs : ∀ u, sprayRHS witF 0 w u = w 0 ^ 2 * ‖w‖⁻¹ * ⟪w, u⟫ := fun u ↦ by
    rw [sprayRHS_apply, posDerivHalfSq_apply]
    have h0 : witF 0 w = ‖w‖ := by simp [witF]
    have hV : HasFDerivAt (fun a ↦ velDerivHalfSq witF a w)
        ((w 0 • coordProj 0).smulRight ((‖w‖⁻¹ • innerSL ℝ w) + (0 : ℝ) • coordProj 0) +
          ‖w‖ • ((coordProj 0).smulRight (coordProj 0))) 0 := by
      refine ((hFx.smul ((hasFDerivAt_const (‖w‖⁻¹ • innerSL ℝ w) (0 : 𝔼 2)).add
        ((coordProj (0 : Fin 2)).hasFDerivAt.smul_const (coordProj 0)))).congr_fderiv
          (by ext a b; simp [coordProj, h0, smul_eq_mul]; ring)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall hvel)
    have hP : HasFDerivAt (fun a ↦ halfSq (witF a) w) ((‖w‖ * w 0) • coordProj 0) 0 :=
      ((hFx.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv (by
        ext a; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul,
          show (2 : ℕ) - 1 = 1 from rfl, pow_one, h0]; push_cast; ring)
    rw [hV.fderiv, hP.fderiv]
    simp only [add_apply, smul_apply, smulRight_apply, innerSL_apply_apply, zero_smul, add_zero,
      smul_eq_mul]
    change w 0 * w 0 * (‖w‖⁻¹ * ⟪w, u⟫) + ‖w‖ * (w 0 * u 0) - ‖w‖ * w 0 * u 0 = _; ring
  have hg1 : fundamentalMatrix (witF 0) w = 1 := by
    rw [show witF 0 = fun v : 𝔼 2 ↦ ‖v‖ from funext fun v ↦ by simp [witF]]
    exact fundamentalMatrix_norm w
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := by simp
  ext i; rw [sprayCoeff_apply, hg1, h1inv]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, hrhs, PiLp.smul_apply, smul_eq_mul]
  rw [show ⟪w, stdE i⟫ = w i by simp [stdE, EuclideanSpace.inner_single_right]]; ring

private lemma witSprayDiv_zero {w : 𝔼 2} (hw : w ≠ 0) :
    sprayDiv witF 0 w = (3 / 2 : ℝ) * (w 0 ^ 2 * ‖w‖⁻¹) := by
  let P : 𝔼 2 → ℝ := fun v ↦ v 0 ^ 2 * (2 * ‖v‖)⁻¹
  have hP_d : DifferentiableAt ℝ P w :=
    (((coordProj (0 : Fin 2)).hasFDerivAt.pow 2).mul
      ((hasDerivAt_inv (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hw))).comp_hasFDerivAt w
        ((TauCeti.hasFDerivAt_norm_of_ne hw).const_mul 2))).differentiableAt
  have hev : sprayCoeff witF 0 =ᶠ[𝓝 w] fun v ↦ P v • v :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hw) fun v hv ↦ by
      rw [witSpray_zero hv]; simp only [P, div_eq_mul_inv]
  have hPw_self : fderiv ℝ P w w = P w := by
    have h1 : HasDerivAt (fun t : ℝ ↦ P (t • w)) (fderiv ℝ P w w) 1 := by
      simpa only [Function.comp_def] using
        (show HasFDerivAt P (fderiv ℝ P w) ((1 : ℝ) • w) by
          simpa only [one_smul] using hP_d.hasFDerivAt).comp_hasDerivAt (1 : ℝ)
          (by simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const w)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * P w) (P w) 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (P w)
    exact h1.unique (h2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ by
        simp only [P, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le]
        field_simp [ht.ne', norm_ne_zero_iff.mpr hw]))
  rw [sprayDiv_apply, nonlinearConn_def, hev.fderiv_eq,
    show fderiv ℝ (fun v ↦ P v • v) w = _ from (hP_d.hasFDerivAt.smul (hasFDerivAt_id w)).fderiv]
  simp only [add_apply, smulRight_apply, smul_apply, id_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, id_eq]
  have hdiag : ∀ m : Fin 2, (EuclideanSpace.single m (1 : ℝ) : 𝔼 2) m = 1 := fun m ↦ by simp
  simp_rw [hdiag, mul_one]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum : ∑ m : Fin 2, fderiv ℝ P w (stdE m) * w m = fderiv ℝ P w w := by
    conv_rhs => arg 2; rw [vec_eq_sum_stdE w]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [show (∑ m : Fin 2, fderiv ℝ P w (EuclideanSpace.single m 1) * w m) = fderiv ℝ P w w from
    hsum, hPw_self]
  simp only [P, mul_inv]; push_cast; ring

/-- Sharpness witness: on `U = {x : ℝ² | |x 0| < 1 / 2}`, the smooth Randers metric
`F(x, y) = ‖y‖ + x 0 * y 0` has non-vanishing spectral first-integral candidate
`f_1(0, e_1) = 3 ≠ 0`. -/
theorem exists_firstIntegralPowerTrace_one_ne_zero :
    ∃ (U : Set (𝔼 2)) (F : 𝔼 2 → 𝔼 2 → ℝ) (x y : 𝔼 2),
      IsOpen U ∧ IsSmoothFinslerMetricOn F U ∧ x ∈ U ∧ y ≠ 0 ∧
        firstIntegralPowerTrace F x y 1 ≠ 0 := by
  let e₀ : 𝔼 2 := stdE 0; let e₁ : 𝔼 2 := stdE 1
  have h0U : (0 : 𝔼 2) ∈ witU := by change |(0 : 𝔼 2) 0| < 1 / 2; norm_num
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 1; simp [e₁, stdE] at this
  refine ⟨witU, witF, 0, e₁, witU_open, witSmooth, h0U, he₁_ne, ?_⟩
  have hnorm1 : ‖e₁‖ = 1 := by simp [e₁, stdE, PiLp.norm_single]
  have hF01 : witF 0 e₁ = 1 := by simp [witF, hnorm1]
  have hg1 : fundamentalMatrix (witF 0) e₁ = 1 := by
    rw [show witF 0 = fun v : 𝔼 2 ↦ ‖v‖ from funext fun v ↦ by simp [witF]]
    exact fundamentalMatrix_norm e₁
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := by simp
  have hE11 : meanBerwaldCurvature witF 0 e₁ e₁ e₁ = 0 :=
    meanBerwaldCurvature_apply_self_right_aux witU_open witSmooth h0U he₁_ne e₁
  have hfd_S : ∀ w ≠ (0 : 𝔼 2), fderiv ℝ (sprayDiv witF 0) w e₀ =
      (3 : ℝ) * w 0 * ‖w‖⁻¹ - (3 / 2 : ℝ) * w 0 ^ 3 * (‖w‖ ^ 3)⁻¹ := fun w hw ↦ by
    have hev : sprayDiv witF 0 =ᶠ[𝓝 w] fun v ↦ (3 / 2 : ℝ) * (v 0 ^ 2 * ‖v‖⁻¹) :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hw) fun v hv ↦ witSprayDiv_zero hv
    have hnum : HasFDerivAt (fun v : 𝔼 2 ↦ v 0 ^ 2) ((2 * w 0) • coordProj 0) w :=
      ((coordProj (0 : Fin 2)).hasFDerivAt.pow 2).congr_fderiv
        (by ext u; simp [coordProj, nsmul_eq_mul])
    have hinv : HasFDerivAt (fun v : 𝔼 2 ↦ ‖v‖⁻¹)
        ((-(‖w‖ ^ 2)⁻¹ * ‖w‖⁻¹) • innerSL ℝ w) w :=
      ((hasDerivAt_inv (norm_ne_zero_iff.mpr hw)).comp_hasFDerivAt w
        (TauCeti.hasFDerivAt_norm_of_ne hw)).congr_fderiv (by ext u; simp [smul_eq_mul]; ring)
    rw [hev.fderiv_eq, show fderiv ℝ (fun v : 𝔼 2 ↦ (3 / 2 : ℝ) * (v 0 ^ 2 * ‖v‖⁻¹)) w = _ from
      ((hnum.mul hinv).const_mul (3 / 2 : ℝ)).fderiv]
    simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul,
      show coordProj (0 : Fin 2) e₀ = 1 by simp [coordProj, e₀, stdE],
      show ⟪w, e₀⟫ = w 0 by simp [e₀, stdE, EuclideanSpace.inner_single_right]]
    field_simp [norm_ne_zero_iff.mpr hw]; ring
  have hE00 : meanBerwaldCurvature witF 0 e₁ e₀ e₀ = 3 / 2 := by
    rw [meanBerwaldCurvature_eq_half_fderiv2_sprayDiv witU_open witSmooth h0U he₁_ne e₀ e₀]
    have hDS_d : DifferentiableAt ℝ (fderiv ℝ (sprayDiv witF 0)) e₁ :=
      (((contDiffOn_sprayDiv_uncurry witU_open witSmooth).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hv ↦ ⟨h0U, hv⟩).contDiffAt
          (isOpen_compl_singleton.mem_nhds he₁_ne) |>.fderiv_right (m := 1)
            (by simp)).differentiableAt one_ne_zero
    have heval : fderiv ℝ (fderiv ℝ (sprayDiv witF 0)) e₁ e₀ e₀ =
        fderiv ℝ (fun w ↦ fderiv ℝ (sprayDiv witF 0) w e₀) e₁ e₀ :=
      (DFunLike.congr_fun
        (((ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt.comp e₁ hDS_d.hasFDerivAt).fderiv)
        e₀).symm
    rw [heval]
    have hev : (fun w ↦ fderiv ℝ (sprayDiv witF 0) w e₀) =ᶠ[𝓝 e₁]
        fun w ↦ (3 : ℝ) * w 0 * ‖w‖⁻¹ - (3 / 2 : ℝ) * w 0 ^ 3 * (‖w‖ ^ 3)⁻¹ :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds he₁_ne) hfd_S
    have he10 : e₁ 0 = 0 := by simp [e₁, stdE]
    have hinv : HasFDerivAt (fun v : 𝔼 2 ↦ ‖v‖⁻¹) (-(1 : ℝ) • innerSL ℝ e₁) e₁ :=
      ((hasDerivAt_inv (by rw [hnorm1]; norm_num : ‖e₁‖ ≠ 0)).comp_hasFDerivAt e₁
        (TauCeti.hasFDerivAt_norm_of_ne he₁_ne)).congr_fderiv (by ext u; simp [hnorm1])
    have ht1 : HasFDerivAt (fun w : 𝔼 2 ↦ (3 : ℝ) * w 0 * ‖w‖⁻¹) ((3 : ℝ) • coordProj 0) e₁ :=
      (((hasFDerivAt_const (3 : ℝ) e₁).mul (coordProj (0 : Fin 2)).hasFDerivAt).mul
        hinv).congr_fderiv (by ext u; simp [coordProj, he10, hnorm1])
    have ht2 : HasFDerivAt (fun w : 𝔼 2 ↦ (3 / 2 : ℝ) * w 0 ^ 3 * (‖w‖ ^ 3)⁻¹)
        (0 : 𝔼 2 →L[ℝ] ℝ) e₁ := by
      have hw3 : HasFDerivAt (fun w : 𝔼 2 ↦ (3 / 2 : ℝ) * w 0 ^ 3) (0 : 𝔼 2 →L[ℝ] ℝ) e₁ :=
        ((hasFDerivAt_const (3 / 2 : ℝ) e₁).mul
          ((coordProj (0 : Fin 2)).hasFDerivAt.pow 3)).congr_fderiv (by ext u; simp [coordProj,
            he10])
      have hn3 : DifferentiableAt ℝ (fun w : 𝔼 2 ↦ (‖w‖ ^ 3)⁻¹) e₁ :=
        ((hasDerivAt_inv (by rw [hnorm1]; norm_num : ‖e₁‖ ^ 3 ≠ 0)).comp_hasFDerivAt e₁
          ((TauCeti.hasFDerivAt_norm_of_ne he₁_ne).pow 3)).differentiableAt
      exact (hw3.mul hn3.hasFDerivAt).congr_fderiv (by ext u; simp [he10])
    rw [hev.fderiv_eq, (ht1.fun_sub ht2).fderiv]; simp [coordProj, e₀, stdE]; norm_num
  rw [firstIntegralPowerTrace_apply, pow_one, scaledMeanBerwaldEndoMatrix_def, hF01, hg1,
    h1inv, Matrix.one_mul, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, meanBerwaldMatrix_apply]
  change 2 * 1 * meanBerwaldCurvature witF 0 e₁ e₀ e₀ +
      2 * 1 * meanBerwaldCurvature witF 0 e₁ e₁ e₁ ≠ 0
  rw [hE00, hE11]; norm_num

end Witnesses

end FinslerGeometry
