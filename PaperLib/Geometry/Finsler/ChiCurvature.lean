module

public import PaperLib.Geometry.Finsler.Curvature
public import PaperLib.Geometry.Finsler.ManifoldMetric

import PaperLib.Geometry.Finsler.Randers
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Shen's $\chi$-Curvature, Dynamical Covariant Calculus, and Cartan--Landsberg Decomposition

Geodesic spray and horizontal Fréchet derivatives (`geodesicSprayDeriv`, `horizFDeriv`), Shen's
$\chi$-curvature (`chiCurvatureWith`, `chiCurvature`) with volume-density independence, radial
annihilation, homogeneity, Shen's curvature identity, scalar/constant flag curvature vanishing,
dynamical covariant calculus (`dynamicalCovDerivCovector`, `dynamicalCovDerivBilin`,
`dynamicalCovDerivEndo`), metric compatibility, the `∇ E = 0` TFAE characterization, the
Cartan--Landsberg decomposition, manifold-level lifting, and witnesses, under standard Lean axioms.

## References

* Ioan Bucataru, Oana Constantinescu, Georgeta Cretu, *First integrals for Finsler metrics with
  vanishing $\chi$-curvature*, arXiv:2204.05678 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Matrix
open PaperLib
open Function (uncurry)
open ContinuousLinearMap (flip_apply smulRight_apply apply_apply id_apply)
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry

/-! ### 0. Private Calculus Helpers -/

section PrivateHelpers
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Slit {E : Type*} [Zero E] (U : Set E) : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
private noncomputable abbrev eVec {n : ℕ} (i : Fin n) : Euc n := EuclideanSpace.single i (1 : ℝ)
private noncomputable abbrev projK {n : ℕ} (k : Fin n) : Euc n →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) k
private lemma oSlit {E : Type*} [NormedAddCommGroup E] {U : Set E} (hU : IsOpen U) :
    IsOpen (Slit U) := hU.prod isOpen_compl_singleton
private lemma evEq_slit {E G : Type*} [NormedAddCommGroup E] {U : Set E} (hU : IsOpen U)
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) {f g : E × E → G}
    (h : ∀ z ∈ U, ∀ w ≠ 0, f (z, w) = g (z, w)) : f =ᶠ[𝓝 (x, y)] g :=
  Filter.eventually_of_mem ((oSlit hU).mem_nhds ⟨hx, hy⟩) fun q hq ↦ h q.1 hq.1 q.2 hq.2
private lemma evEq_x {E G : Type*} [NormedAddCommGroup E] {U : Set E} (hU : IsOpen U) {x : E}
    (hx : x ∈ U) {f g : E → G} (h : ∀ z ∈ U, f z = g z) : f =ᶠ[𝓝 x] g :=
  Filter.eventually_of_mem (hU.mem_nhds hx) h
private lemma evEq_y {E G : Type*} [NormedAddCommGroup E] {y : E} (hy : y ≠ 0) {f g : E → G}
    (h : ∀ w ≠ 0, f w = g w) : f =ᶠ[𝓝 y] g :=
  Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hy) h
private noncomputable abbrev clmEval {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (a : G) : (G →L[ℝ] H) →L[ℝ] H :=
  ContinuousLinearMap.apply ℝ H a
section Normed
variable {n : ℕ} {E G H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
private lemma eVec_apply (i j : Fin n) : eVec i j = if j = i then (1 : ℝ) else 0 := by
  simp [eVec, EuclideanSpace.single]
private lemma eq_sum_eVec (v : Euc n) : v = ∑ i : Fin n, v i • eVec i := by
  ext k; simp [eVec, EuclideanSpace.single, Pi.single_apply]
private lemma tr_eq_sum_eVec (L : Euc n →L[ℝ] Euc n) :
    LinearMap.trace ℝ (Euc n) L.toLinearMap = ∑ k : Fin n, L (eVec k) k := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ B.toBasis L.toLinearMap]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [LinearMap.toMatrix_apply, B.coe_toBasis, B.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]; rfl
private lemma dId {x : E} : DifferentiableAt ℝ (fun z : E ↦ z) x := differentiableAt_fun_id
private lemma dAE {f : E → G →L[ℝ] H} {x : E} (hf : DifferentiableAt ℝ f x) (a : G) :
    DifferentiableAt ℝ (fun z ↦ f z a) x := hf.clm_apply (differentiableAt_const a)
private lemma dAC {f : E → Euc n} {x : E} (hf : DifferentiableAt ℝ f x) (k : Fin n) :
    DifferentiableAt ℝ (fun z ↦ f z k) x := (projK k).differentiableAt.comp x hf
private lemma fdEv {f : E → G →L[ℝ] H} {x : E} (hf : DifferentiableAt ℝ f x) (u : G) (v : E) :
    fderiv ℝ (fun z ↦ f z u) x v = fderiv ℝ f x v u :=
  DFunLike.congr_fun ((clmEval H u).hasFDerivAt.comp x hf.hasFDerivAt).fderiv v
private lemma fdEv2 {f : E → G →L[ℝ] H →L[ℝ] K} {x : E} (hf : DifferentiableAt ℝ f x) (u : G)
    (w : H) (v : E) : fderiv ℝ (fun z ↦ f z u w) x v = fderiv ℝ f x v u w := by
  rw [fdEv (dAE hf u) w v, fdEv hf u v]
private lemma fdSum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (v : E) :
    fderiv ℝ (fun y ↦ ∑ i, f i y) x v = ∑ i, fderiv ℝ (f i) x v := by
  simpa only [sum_apply] using
    DFunLike.congr_fun (HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasFDerivAt).fderiv v
private lemma fdC {f : E → Euc n} {x : E} (hf : DifferentiableAt ℝ f x) (k : Fin n) (v : E) :
    fderiv ℝ (fun a ↦ f a k) x v = fderiv ℝ f x v k :=
  DFunLike.congr_fun ((projK k).hasFDerivAt.comp x hf.hasFDerivAt).fderiv v
private lemma fdEvC {f : E → G →L[ℝ] Euc n} {x : E} (hf : DifferentiableAt ℝ f x) (a : G)
    (k : Fin n) (v : E) : fderiv ℝ (fun z ↦ f z a k) x v = fderiv ℝ f x v a k := by
  rw [fdC (dAE hf a) k v, fdEv hf a v]
private lemma fdApp {f : E → G →L[ℝ] H} {g : E → G} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun z ↦ f z (g z)) x v = f x (fderiv ℝ g x v) + fderiv ℝ f x v (g x) := by
  simpa [add_apply, ContinuousLinearMap.comp_apply, flip_apply] using
    DFunLike.congr_fun (hf.hasFDerivAt.clm_apply hg.hasFDerivAt).fderiv v
private lemma hfdL {g : E × E → G} {x y : E} (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun z ↦ g (z, y)) ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
  hg.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))
private lemma hfdR {g : E × E → G} {x y : E} (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun w ↦ g (x, w)) ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inr ℝ E E)) y :=
  hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))
private lemma fdSplit {g : E × E → G} {x y : E} (hg : DifferentiableAt ℝ g (x, y)) (u v : E) :
    fderiv ℝ g (x, y) (u, v) =
      fderiv ℝ (fun z ↦ g (z, y)) x u + fderiv ℝ (fun w ↦ g (x, w)) y v := by
  rw [show (u, v) = ContinuousLinearMap.inl ℝ E E u + ContinuousLinearMap.inr ℝ E E v from
    Prod.ext (by simp) (by simp), map_add, DFunLike.congr_fun (hfdL hg).fderiv u,
    DFunLike.congr_fun (hfdR hg).fderiv v]; rfl
private lemma fdMix {S : Set (E × E)} (hS : IsOpen S) {f : E × E → G} (hf : ContDiffOn ℝ 2 f S)
    {x y : E} (hxy : (x, y) ∈ S) (u v : E) : fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ f (z, w)) x u) y v
      = fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ f (z, w)) y v) x u := by
  have h2 := hf.contDiffAt (hS.mem_nhds hxy)
  have hd := (h2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hA : (fun w ↦ fderiv ℝ (fun z ↦ f (z, w)) x u) =ᶠ[𝓝 y] fun w ↦ fderiv ℝ f (x, w) (u, 0) :=
    Filter.eventually_of_mem ((hS.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxy)
      fun w hw ↦ DFunLike.congr_fun (hfdL ((hf.contDiffAt (hS.mem_nhds hw)).differentiableAt
        (by simp))).fderiv u
  have hB : (fun z ↦ fderiv ℝ (fun w ↦ f (z, w)) y v) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ f (z, y) (0, v) :=
    Filter.eventually_of_mem ((hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxy)
      fun z hz ↦ DFunLike.congr_fun (hfdR ((hf.contDiffAt (hS.mem_nhds hz)).differentiableAt
        (by simp))).fderiv v
  let e₁ := clmEval G (u, (0 : E)); let e₂ := clmEval G ((0 : E), v)
  have h1 := DFunLike.congr_fun (hfdR (e₁.differentiableAt.comp (x, y) hd)).fderiv v
  have h2' := DFunLike.congr_fun (hfdL (e₂.differentiableAt.comp (x, y) hd)).fderiv u
  rw [(e₁.hasFDerivAt.comp (x, y) hd.hasFDerivAt).fderiv] at h1
  rw [(e₂.hasFDerivAt.comp (x, y) hd.hasFDerivAt).fderiv] at h2'; rw [hA.fderiv_eq, hB.fderiv_eq]
  exact h1.trans (((h2.isSymmSndFDerivAt (by simp)).eq (0, v) (u, 0)).trans h2'.symm)
private lemma cdFx {S : Set (E × E)} (hS : IsOpen S) {f : E × E → G} (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ fderiv ℝ (fun z ↦ f (z, p.2)) p.1) S :=
  (((ContinuousLinearMap.compL ℝ E (E × E) G).flip (ContinuousLinearMap.inl ℝ E E)).contDiff
    |>.comp_contDiffOn (hf.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦
    (hfdL ((hf.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv
private lemma cdFy {S : Set (E × E)} (hS : IsOpen S) {f : E × E → G} (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ fderiv ℝ (fun w ↦ f (p.1, w)) p.2) S :=
  (((ContinuousLinearMap.compL ℝ E (E × E) G).flip (ContinuousLinearMap.inr ℝ E E)).contDiff
    |>.comp_contDiffOn (hf.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦
    (hfdR ((hf.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv
private lemma cdOn_y {U : Set E} {f : E × E → G} (hf : ContDiffOn ℝ ∞ f (Slit U)) {x : E}
    (hx : x ∈ U) : ContDiffOn ℝ ∞ (fun w ↦ f (x, w)) ({(0 : E)}ᶜ : Set E) :=
  hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hw ↦ ⟨hx, hw⟩
private lemma dAx {U : Set E} (hU : IsOpen U) {f : E × E → G} (hf : ContDiffOn ℝ ∞ f (Slit U))
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) : DifferentiableAt ℝ (fun z ↦ f (z, y)) x :=
  ((hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ ⟨hz, hy⟩).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)
private lemma dAy {U : Set E} {f : E × E → G} (hf : ContDiffOn ℝ ∞ f (Slit U)) {x y : E}
    (hx : x ∈ U) (hy : y ≠ 0) : DifferentiableAt ℝ (fun w ↦ f (x, w)) y :=
  ((cdOn_y hf hx).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
private lemma dAp {U : Set E} (hU : IsOpen U) {f : E × E → G} (hf : ContDiffOn ℝ ∞ f (Slit U))
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) : DifferentiableAt ℝ f (x, y) :=
  (hf.contDiffAt ((oSlit hU).mem_nhds (show (x, y) ∈ Slit U from ⟨hx, hy⟩))).differentiableAt
    (by simp)
private lemma cdAt2_y {U : Set E} {f : E × E → G} (hf : ContDiffOn ℝ ∞ f (Slit U)) {x y : E}
    (hx : x ∈ U) (hy : y ≠ 0) : ContDiffAt ℝ 2 (fun w ↦ f (x, w)) y :=
  ((cdOn_y hf hx).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
private lemma symm2_y {U : Set E} {f : E × E → G} (hf : ContDiffOn ℝ ∞ f (Slit U)) {x y : E}
    (hx : x ∈ U) (hy : y ≠ 0) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun w ↦ f (x, w))) y u v = fderiv ℝ (fderiv ℝ (fun w ↦ f (x, w))) y v u :=
  ((cdAt2_y hf hx hy).isSymmSndFDerivAt (by simp)).eq u v
private lemma eulerSelf {r : ℝ} {f : E → G}
    (hf : LorentzFinsler.IsPosHomogeneousOn r ({(0 : E)}ᶜ : Set E) f) {y : E} (hy : y ≠ 0)
    (hd : DifferentiableAt ℝ f y) : fderiv ℝ f y y = r • f y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (t • y)) (fderiv ℝ f y y) 1 :=
    (show HasFDerivAt f (fderiv ℝ f y) ((1 : ℝ) • y) by simpa only [one_smul] using hd.hasFDerivAt
      ).comp_hasDerivAt 1 (by simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const y)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ r • f y) (r • f y) 1 := by
    simpa only [Real.one_rpow, mul_one] using
      (Real.hasDerivAt_rpow_const (p := r) (Or.inl one_ne_zero)).smul_const (f y)
  exact h1.unique (h2.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ hf hy ht))
private lemma fdPosHom {r : ℝ} {f : E → G}
    (hf : LorentzFinsler.IsPosHomogeneousOn r ({(0 : E)}ᶜ : Set E) f) {y : E} (hy : y ≠ 0)
    (hd : DifferentiableAt ℝ f y) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ f (t • y) = t ^ (r - 1) • fderiv ℝ f y := by
  have h1 : HasFDerivAt (fun w ↦ f (t⁻¹ • w)) (t⁻¹ • fderiv ℝ f y) (t • y) :=
    ((show HasFDerivAt f (fderiv ℝ f y) (t⁻¹ • (t • y)) by
      simpa only [inv_smul_smul₀ ht.ne'] using hd.hasFDerivAt).comp (t • y)
        ((hasFDerivAt_id (t • y)).const_smul t⁻¹)).congr_fderiv (by ext v; simp)
  have hev : f =ᶠ[𝓝 (t • y)] fun w ↦ t ^ r • f (t⁻¹ • w) :=
    evEq_y (smul_ne_zero ht.ne' hy) fun w hw ↦ by
      have h := hf (smul_ne_zero (inv_ne_zero ht.ne') hw) ht; rwa [smul_inv_smul₀ ht.ne'] at h
  rw [hev.fderiv_eq, show fderiv ℝ (fun w ↦ t ^ r • f (t⁻¹ • w)) (t • y) = _ from
    (h1.const_smul (t ^ r)).fderiv, smul_smul, show t ^ r * t⁻¹ = t ^ (r - 1) by
      rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]]
private lemma fderiv_halfSq_val {g : E → ℝ} {a : E} (hg : DifferentiableAt ℝ g a) (v : E) :
    fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * g z ^ 2) a v = g a * fderiv ℝ g a v := by
  have h2 := DFunLike.congr_fun ((hg.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h2
  push_cast at h2; linarith
end Normed
section SmoothFinslerCD
variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))}
private lemma cd_spray (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ sprayCoeff F p.1 p.2) (Slit U) :=
  hF.contDiffOn_uncurry_sprayCoeff hU
private lemma cd_conn (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ nonlinearConn F p.1 p.2) (Slit U) :=
  hF.contDiffOn_uncurry_nonlinearConn hU
private lemma cd_berwald (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ berwaldConn F p.1 p.2) (Slit U) :=
  cdFy (oSlit hU) (cd_conn hU hF)
private lemma cd_sprayDiv (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ sprayDiv F p.1 p.2) (Slit U) := by
  rw [show (fun p : Euc n × Euc n ↦ sprayDiv F p.1 p.2) = fun p ↦
    ∑ m : Fin n, nonlinearConn F p.1 p.2 (eVec m) m from funext fun p ↦ sprayDiv_apply F p.1 p.2]
  exact ContDiffOn.sum fun m _ ↦
    ((projK m).comp (clmEval (Euc n) (eVec m))).contDiff.comp_contDiffOn (cd_conn hU hF)
private lemma cd_halfSq (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ halfSq (F p.1) p.2) (Slit U) :=
  contDiffOn_const.mul (hF.1.pow 2)
private lemma cd_velDeriv (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ velDerivHalfSq F p.1 p.2) (Slit U) :=
  cdFy (oSlit hU) (cd_halfSq hF)
private lemma cd_fundTensor (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ fundamentalTensor (F p.1) p.2) (Slit U) :=
  cdFy (oSlit hU) (cd_velDeriv hU hF)
private lemma cd_halfLogDet (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦
      (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F p.1) p.2).det) (Slit U) := by
  let e : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hM : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ fundamentalMatrix (F p.1) p.2) (Slit U) := by
    rw [show (fun p : Euc n × Euc n ↦ fundamentalMatrix (F p.1) p.2) = e ∘ fun p i j ↦
      fundamentalTensor (F p.1) p.2 (eVec i) (eVec j) from by ext p i j; rfl]
    exact e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
      ((cd_fundTensor hU hF).clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  exact contDiffOn_const.mul (((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
    hM).log fun p hp ↦ ((hF.2 p.1 hp.1).fundamentalMatrix_posDef hp.2).det_pos.ne')
private lemma cd_cartanOneForm (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ cartanOneForm (F p.1) p.2) (Slit U) :=
  cdFy (oSlit hU) (cd_halfLogDet hU hF)
private lemma posHom_dS (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) {z : Euc n}
    (hz : z ∈ U) : LorentzFinsler.IsPosHomogeneousOn 0 ({(0 : Euc n)}ᶜ : Set _)
      (fun w ↦ fderiv ℝ (sprayDiv F z) w) := fun w hw s hs ↦ by
  simpa only [sub_self, Real.rpow_zero, one_smul] using fdPosHom
    (hF.isPosHomogeneousOn_sprayDiv hU hz) hw (dAy (cd_sprayDiv hU hF) hz hw) hs
end SmoothFinslerCD
end PrivateHelpers
/-! ### 1. Geodesic Spray Derivative and Horizontal Fréchet Derivative -/

section SprayAndHorizDeriv
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
section
variable (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → V)
/-- Geodesic spray derivative `G(f)(x, y) = D(uncurry f)(x, y)(y, -2 • G(x, y))`. -/
@[expose] noncomputable def geodesicSprayDeriv (x y : EuclideanSpace ℝ (Fin n)) : V :=
  fderiv ℝ (uncurry f) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y)
theorem geodesicSprayDeriv_def : geodesicSprayDeriv F f = fun x y ↦
    fderiv ℝ (uncurry f) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y) := rfl
@[simp, grind =] theorem geodesicSprayDeriv_apply (x y : EuclideanSpace ℝ (Fin n)) :
    geodesicSprayDeriv F f x y =
      fderiv ℝ (uncurry f) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y) := rfl
/-- Horizontal Fréchet derivative `d_h f(x, y) = D_x f(x, y) - D_y f(x, y) ∘ N(x, y)`. -/
@[expose] noncomputable def horizFDeriv (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] V :=
  fderiv ℝ (fun z ↦ f z y) x - (fderiv ℝ (f x) y).comp (nonlinearConn F x y)
theorem horizFDeriv_def : horizFDeriv F f = fun x y ↦
    fderiv ℝ (fun z ↦ f z y) x - (fderiv ℝ (f x) y).comp (nonlinearConn F x y) := rfl
@[simp, grind =] theorem horizFDeriv_apply (x y u : EuclideanSpace ℝ (Fin n)) :
    horizFDeriv F f x y u =
      fderiv ℝ (fun z ↦ f z y) x u - fderiv ℝ (f x) y (nonlinearConn F x y u) := rfl
end
section
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → V} {x y : EuclideanSpace ℝ (Fin n)}
/-- On open `U`, `geodesicSprayDeriv F f x y = horizFDeriv F f x y y`. -/
theorem geodesicSprayDeriv_eq_horizFDeriv_self (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) (hf : DifferentiableAt ℝ (uncurry f) (x, y)) :
    geodesicSprayDeriv F f x y = horizFDeriv F f x y y := by
  rw [geodesicSprayDeriv_apply, horizFDeriv_apply, fdSplit hf,
    hF.nonlinearConn_apply_self hU hx hy, neg_smul, map_neg, sub_eq_add_neg]; rfl
/-- Derivative of `t ↦ f (γ t) (deriv γ t)` along a Finsler geodesic `γ`. -/
theorem hasDerivAt_comp_geodesic {γ : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hγ : IsFinslerGeodesic F γ I) {t : ℝ} (ht : t ∈ I)
    (hf : DifferentiableAt ℝ (uncurry f) (γ t, deriv γ t)) :
    HasDerivAt (fun s ↦ f (γ s) (deriv γ s)) (geodesicSprayDeriv F f (γ t) (deriv γ t)) t := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair, geodesicSprayDeriv_apply,
    neg_smul] using hf.hasFDerivAt.comp_hasDerivAt t ((hγ t ht).1.hasDerivAt.prodMk (hγ t ht).2)
/-- Vanishing `geodesicSprayDeriv F f` implies constancy of `f (γ t) (deriv γ t)` along
geodesics. -/
theorem const_along_geodesic_of_geodesicSprayDeriv_eq_zero {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {I : Set ℝ} (hI : Convex ℝ I) (hγU : ∀ t ∈ I, γ t ∈ U) (hγ_ne : ∀ t ∈ I, deriv γ t ≠ 0)
    (hγ : IsFinslerGeodesic F γ I)
    (hf : ∀ t ∈ I, DifferentiableAt ℝ (uncurry f) (γ t, deriv γ t))
    (hzero : ∀ x ∈ U, ∀ y ≠ 0, geodesicSprayDeriv F f x y = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f (γ t₁) (deriv γ t₁) = f (γ t₂) (deriv γ t₂) := by
  by_cases heq : t₁ = t₂; · rw [heq]
  have hsub := hI.ordConnected.uIcc_subset ht₁ ht₂
  have hd : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun s ↦ f (γ s) (deriv γ s)) 0 t := fun t ht ↦ by
    simpa only [hzero (γ t) (hγU t (hsub ht)) (deriv γ t) (hγ_ne t (hsub ht))] using
      hasDerivAt_comp_geodesic hγ (hsub ht) (hf t (hsub ht))
  exact (convex_uIcc t₁ t₂).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ((hd t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc (min_lt_max.mpr heq) t ht)).trans (by simp))
    Set.left_mem_uIcc Set.right_mem_uIcc
/-- Horizontal derivative of a smooth Finsler metric vanishes: `d_h F = 0`. -/
theorem horizFDeriv_self_eq_zero (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : horizFDeriv F F x y = 0 := by
  ext v; have h0 := horizDeriv_halfSq_eq_zero hU hF hx hy v
  rw [show fderiv ℝ (fun z ↦ halfSq (F z) y) x v = F x y * fderiv ℝ (fun z ↦ F z y) x v from
      fderiv_halfSq_val (dAx hU hF.1 hx hy) v,
    show fderiv ℝ (halfSq (F x)) y (nonlinearConn F x y v) =
      F x y * fderiv ℝ (F x) y (nonlinearConn F x y v) from
      fderiv_halfSq_val (dAy hF.1 hx hy) (nonlinearConn F x y v), ← mul_sub, mul_eq_zero] at h0
  simpa only [horizFDeriv_apply, zero_apply] using
    h0.resolve_left ((hF.2 x hx).pos_of_ne_zero hy).ne'
/-- Geodesic spray derivative of a smooth Finsler metric vanishes: `G(F) = 0`. -/
theorem geodesicSprayDeriv_self_eq_zero (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : geodesicSprayDeriv F F x y = 0 := by
  rw [geodesicSprayDeriv_eq_horizFDeriv_self hU hF hx hy (dAp hU hF.1 hx hy),
    horizFDeriv_self_eq_zero hU hF hx hy, zero_apply]
end
end SprayAndHorizDeriv
/-! ### 2. Shen's $\chi$-Curvature, Curvature Identity, and Scalar Flag Curvature -/

section ChiCurvatureDefsAndIdentities
variable {n : ℕ}
section
variable (σ : EuclideanSpace ℝ (Fin n) → ℝ)
  (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
/-- Shen's $\chi$-curvature relative to volume density `σ`:
`χ_σ(x, y) = (1 / 2) • (G(D_y S_σ)(x, y) - D_x S_σ(x, y))`. -/
@[expose] noncomputable def chiCurvatureWith (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (geodesicSprayDeriv F (fun z w ↦ fderiv ℝ (sCurvatureWith σ F z) w) x y -
    fderiv ℝ (fun z ↦ sCurvatureWith σ F z y) x)
theorem chiCurvatureWith_def : chiCurvatureWith σ F = fun x y ↦ (1 / 2 : ℝ) •
    (geodesicSprayDeriv F (fun z w ↦ fderiv ℝ (sCurvatureWith σ F z) w) x y -
      fderiv ℝ (fun z ↦ sCurvatureWith σ F z y) x) := rfl
@[simp, grind =] theorem chiCurvatureWith_apply (x y w : EuclideanSpace ℝ (Fin n)) :
    chiCurvatureWith σ F x y w = (1 / 2 : ℝ) *
      (geodesicSprayDeriv F (fun z v ↦ fderiv ℝ (sCurvatureWith σ F z) v) x y w -
        fderiv ℝ (fun z ↦ sCurvatureWith σ F z y) x w) := rfl
/-- Shen's $\chi$-curvature relative to the Busemann--Hausdorff volume density. -/
@[expose] noncomputable def chiCurvature (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  chiCurvatureWith (fun z ↦ busemannHausdorffSigma (F z)) F x y
theorem chiCurvature_def :
    chiCurvature F = chiCurvatureWith (fun z ↦ busemannHausdorffSigma (F z)) F := rfl
@[simp, grind =] theorem chiCurvature_apply (x y w : EuclideanSpace ℝ (Fin n)) :
    chiCurvature F x y w = chiCurvatureWith (fun z ↦ busemannHausdorffSigma (F z)) F x y w := rfl
end
section
variable {σ : EuclideanSpace ℝ (Fin n) → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {x y : EuclideanSpace ℝ (Fin n)}
private lemma fd_sCurv_sub (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ1 : ContDiffOn ℝ 1 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    fderiv ℝ (sCurvatureWith σ F x) y =
      fderiv ℝ (sprayDiv F x) y - fderiv ℝ (fun z ↦ Real.log (σ z)) x := by
  have hsp : sCurvatureWith σ F x =ᶠ[𝓝 y] fun w ↦ sprayDiv F x w -
    fderiv ℝ (fun z ↦ Real.log (σ z)) x w :=
    evEq_y hy fun w hw ↦ sCurvatureWith_eq_sprayDiv_sub hU hF hσ1 hσ_pos hx hw
  rw [hsp.fderiv_eq, fderiv_fun_sub (dAy (cd_sprayDiv hU hF) hx hy)
    (fderiv ℝ (fun z ↦ Real.log (σ z)) x).differentiableAt,
    (fderiv ℝ (fun z ↦ Real.log (σ z)) x).hasFDerivAt.fderiv]
private lemma chi_eq_sDiv (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    chiCurvatureWith σ F x y = (1 / 2 : ℝ) •
      (geodesicSprayDeriv F (fun z w ↦ fderiv ℝ (sprayDiv F z) w) x y -
        fderiv ℝ (fun z ↦ sprayDiv F z y) x) := by
  let φ : Euc n → ℝ := fun z ↦ Real.log (σ z)
  have hφ_at := (hσ_cd.log fun z hz ↦ (hσ_pos z hz).ne').contDiffAt (hU.mem_nhds hx)
  have hσ1 : ContDiffOn ℝ 1 σ U := hσ_cd.of_le (by norm_num)
  have hdφ := (hφ_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hS_cd := cd_sprayDiv hU hF; have hDS_cd := cdFy (oSlit hU) hS_cd
  have hev1 : (fun p : Euc n × Euc n ↦ fderiv ℝ (sCurvatureWith σ F p.1) p.2) =ᶠ[𝓝 (x, y)]
      fun p ↦ fderiv ℝ (sprayDiv F p.1) p.2 - fderiv ℝ φ p.1 :=
    evEq_slit hU hx hy fun z hz w hw ↦ fd_sCurv_sub hU hF hσ1 hσ_pos hz hw
  have hev2 : (fun z ↦ sCurvatureWith σ F z y) =ᶠ[𝓝 x] fun z ↦ sprayDiv F z y - fderiv ℝ φ z y :=
    evEq_x hU hx fun z hz ↦ sCurvatureWith_eq_sprayDiv_sub hU hF hσ1 hσ_pos hz hy
  ext w; rw [chiCurvatureWith_apply, geodesicSprayDeriv_apply, smul_apply, sub_apply,
    geodesicSprayDeriv_apply, smul_eq_mul]; congr 1
  change fderiv ℝ (fun p : Euc n × Euc n ↦ fderiv ℝ (sCurvatureWith σ F p.1) p.2) (x, y)
      (y, -(2 : ℝ) • sprayCoeff F x y) w - fderiv ℝ (fun z ↦ sCurvatureWith σ F z y) x w =
    fderiv ℝ (fun p : Euc n × Euc n ↦ fderiv ℝ (sprayDiv F p.1) p.2) (x, y)
      (y, -(2 : ℝ) • sprayCoeff F x y) w - fderiv ℝ (fun z ↦ sprayDiv F z y) x w
  rw [hev1.fderiv_eq, hev2.fderiv_eq,
    show fderiv ℝ (fun p : Euc n × Euc n ↦ fderiv ℝ (sprayDiv F p.1) p.2 - fderiv ℝ φ p.1) (x, y) =
      _ from ((dAp hU hDS_cd hx hy).hasFDerivAt.sub (hdφ.hasFDerivAt.comp (x, y)
        (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasFDerivAt)).fderiv,
    show fderiv ℝ (fun z ↦ sprayDiv F z y - fderiv ℝ φ z y) x = _ from
      ((dAx hU hS_cd hx hy).hasFDerivAt.sub
        ((clmEval ℝ y).hasFDerivAt.comp x hdφ.hasFDerivAt)).fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, apply_apply]
  change _ - fderiv ℝ (fderiv ℝ φ) x y w - (_ - fderiv ℝ (fderiv ℝ φ) x w y) = _
  rw [(hφ_at.isSymmSndFDerivAt (by simp)).eq y w]; ring
/-- **Volume-Density Independence of Shen's $\chi$-Curvature.** -/
theorem chiCurvatureWith_eq_chiCurvatureWith_one (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    chiCurvatureWith σ F x y = chiCurvatureWith (fun _ ↦ 1) F x y := by
  rw [chi_eq_sDiv hU hF hσ_cd hσ_pos hx hy,
    chi_eq_sDiv hU hF contDiffOn_const (fun _ _ ↦ zero_lt_one) hx hy]
/-- Radial annihilation: `χ_σ(x, y)(y) = 0`. -/
theorem chiCurvatureWith_apply_self (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    chiCurvatureWith σ F x y y = 0 := by
  rw [chi_eq_sDiv hU hF hσ_cd hσ_pos hx hy, smul_apply, sub_apply, smul_eq_mul]
  have hS_cd := cd_sprayDiv hU hF; have hDS_cd := cdFy (oSlit hU) hS_cd
  have hev : (fun p : Euc n × Euc n ↦ fderiv ℝ (sprayDiv F p.1) p.2 p.2) =ᶠ[𝓝 (x, y)]
      fun p ↦ sprayDiv F p.1 p.2 := evEq_slit hU hx hy fun z hz w hw ↦ by
    have h := eulerSelf (hF.isPosHomogeneousOn_sprayDiv hU hz) hw (dAy hS_cd hz hw)
    simpa only [one_smul] using h
  have h1 := DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev)
    (y, -(2 : ℝ) • sprayCoeff F x y)
  rw [fdApp (dAp hU hDS_cd hx hy) differentiableAt_snd, hasFDerivAt_snd.fderiv,
    fdSplit (dAp hU hS_cd hx hy)] at h1
  change fderiv ℝ (sprayDiv F x) y (-(2 : ℝ) • sprayCoeff F x y) +
      geodesicSprayDeriv F (fun z w ↦ fderiv ℝ (sprayDiv F z) w) x y y =
    fderiv ℝ (fun z ↦ sprayDiv F z y) x y + fderiv ℝ (sprayDiv F x) y (-(2 : ℝ) • sprayCoeff F x y)
    at h1
  rw [show geodesicSprayDeriv F (fun z w ↦ fderiv ℝ (sprayDiv F z) w) x y y -
    fderiv ℝ (fun z ↦ sprayDiv F z y) x y = 0 by linarith, mul_zero]
/-- Positive `1`-homogeneity: `χ_σ(x, t • y) = t • χ_σ(x, y)` for `t > 0`. -/
theorem chiCurvatureWith_smul_pos (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) {t : ℝ}
    (ht : 0 < t) : chiCurvatureWith σ F x (t • y) = t • chiCurvatureWith σ F x y := by
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  rw [chi_eq_sDiv hU hF hσ_cd hσ_pos hx hty, chi_eq_sDiv hU hF hσ_cd hσ_pos hx hy]
  have hS_cd := cd_sprayDiv hU hF; have hDS_cd := cdFy (oSlit hU) hS_cd
  have hG : sprayCoeff F x (t • y) = t ^ 2 • sprayCoeff F x y :=
    (by simpa only [Real.rpow_two] using hF.isPosHomogeneousOn_sprayCoeff hU hx hy ht)
  have hev1 : (fun z ↦ fderiv ℝ (sprayDiv F z) (t • y)) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ (sprayDiv F z) y :=
    evEq_x hU hx fun z hz ↦ by simpa only [Real.rpow_zero, one_smul] using posHom_dS hU hF hz hy ht
  have h2 : fderiv ℝ (fun w ↦ fderiv ℝ (sprayDiv F x) w) (t • y) (-(2 : ℝ) • sprayCoeff F x (t • y))
      = t • fderiv ℝ (fun w ↦ fderiv ℝ (sprayDiv F x) w) y (-(2 : ℝ) • sprayCoeff F x y) := by
    rw [fdPosHom (posHom_dS hU hF hx) hy (dAy hDS_cd hx hy) ht, hG, smul_apply,
      show (-(2 : ℝ) • t ^ 2 • sprayCoeff F x y) = t ^ 2 • (-(2 : ℝ) • sprayCoeff F x y) from
        smul_comm _ _ _, map_smul, smul_smul, show t ^ ((0 : ℝ) - 1) * t ^ 2 = t by
        rw [zero_sub, Real.rpow_neg ht.le, Real.rpow_one, sq]; field_simp [ht.ne']]
  have hev3 : (fun z ↦ sprayDiv F z (t • y)) =ᶠ[𝓝 x] fun z ↦ t • sprayDiv F z y :=
    evEq_x hU hx fun z hz ↦ by
      simpa only [Real.rpow_one, smul_eq_mul] using hF.isPosHomogeneousOn_sprayDiv hU hz hy ht
  have h3 : fderiv ℝ (fun z ↦ sprayDiv F z (t • y)) x = t • fderiv ℝ (fun z ↦ sprayDiv F z y) x :=
    hev3.fderiv_eq.trans ((dAx hU hS_cd hx hy).hasFDerivAt.const_smul t).fderiv
  change (1 / 2 : ℝ) • (fderiv ℝ (fun p : Euc n × Euc n ↦ fderiv ℝ (sprayDiv F p.1) p.2) (x, t • y)
      (t • y, -(2 : ℝ) • sprayCoeff F x (t • y)) - fderiv ℝ (fun z ↦ sprayDiv F z (t • y)) x) =
    t • (1 / 2 : ℝ) • (fderiv ℝ (fun p : Euc n × Euc n ↦ fderiv ℝ (sprayDiv F p.1) p.2) (x, y)
      (y, -(2 : ℝ) • sprayCoeff F x y) - fderiv ℝ (fun z ↦ sprayDiv F z y) x)
  rw [fdSplit (dAp hU hDS_cd hx hty), fdSplit (dAp hU hDS_cd hx hy), hev1.fderiv_eq, map_smul, h2,
    h3]; ext w; simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]; ring
private lemma fd_riem_c (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0)
    (a u : Euc n) (k : Fin n) : fderiv ℝ (fun v ↦ riemannCurvature F x v a k) y u =
      2 * fderiv ℝ (fun z ↦ nonlinearConn F z y u k) x a -
      fderiv ℝ (fun z ↦ nonlinearConn F z y a k) x u -
      fderiv ℝ (fun z ↦ berwaldConn F z y u a k) x y +
      2 * berwaldCurvature F x y u (sprayCoeff F x y) a k +
      2 * berwaldConn F x y (nonlinearConn F x y u) a k -
      berwaldConn F x y u (nonlinearConn F x y a) k -
      nonlinearConn F x y (berwaldConn F x y u a) k := by
  have hS := oSlit hU; have hG_cd := cd_spray hU hF; have hN_cd := cd_conn hU hF
  have hB_cd := cd_berwald hU hF; have hG_d := dAy hG_cd hx hy; have hN_d := dAy hN_cd hx hy
  have hB_d := dAy hB_cd hx hy; have hGx_d := dAy (cdFx hS hG_cd) hx hy
  have hNx_d := dAy (cdFx hS hN_cd) hx hy
  have ht1_d : DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x a k) y :=
    dAC (dAE hGx_d a) k
  have ht1 : fderiv ℝ (fun v ↦ (2 : ℝ) * fderiv ℝ (fun z ↦ sprayCoeff F z v) x a k) y u =
      2 * fderiv ℝ (fun z ↦ nonlinearConn F z y u k) x a := by
    rw [fderiv_const_mul ht1_d, smul_apply, smul_eq_mul]; congr 1
    have hevL : (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v) x a k) =ᶠ[𝓝 y]
        fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F z v k) x a :=
      evEq_y hy fun v hv ↦ (fdC (dAx hU hG_cd hx hv) k a).symm
    have hevR : (fun z ↦ fderiv ℝ (fun v ↦ sprayCoeff F z v k) y u) =ᶠ[𝓝 x]
        fun z ↦ nonlinearConn F z y u k := evEq_x hU hx fun z hz ↦ fdC (dAy hG_cd hz hy) k u
    rw [hevL.fderiv_eq, fdMix hS (show ContDiffOn ℝ 2 (fun p : Euc n × Euc n ↦
      sprayCoeff F p.1 p.2 k) _ from ((projK k).contDiff.comp_contDiffOn hG_cd).of_le (by simp))
      ⟨hx, hy⟩ a u, hevR.fderiv_eq]
  have ht2_d : DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun z ↦ nonlinearConn F z v) x v a k) y :=
    dAC (dAE (hNx_d.clm_apply dId) a) k
  have ht2 : fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ nonlinearConn F z v) x v a k) y u =
      fderiv ℝ (fun z ↦ nonlinearConn F z y a k) x u +
        fderiv ℝ (fun z ↦ berwaldConn F z y u a k) x y := by
    have hevL : (fun v ↦ fderiv ℝ (fun z ↦ nonlinearConn F z v) x y a k) =ᶠ[𝓝 y]
        fun v ↦ fderiv ℝ (fun z ↦ nonlinearConn F z v a k) x y :=
      evEq_y hy fun v hv ↦ (fdEvC (dAx hU hN_cd hx hv) a k y).symm
    have hevR : (fun z ↦ fderiv ℝ (fun v ↦ nonlinearConn F z v a k) y u) =ᶠ[𝓝 x]
        fun z ↦ berwaldConn F z y u a k := evEq_x hU hx fun z hz ↦ fdEvC (dAy hN_cd hz hy) a k u
    rw [fdEvC (hNx_d.clm_apply dId) a k u, fdApp hNx_d dId u, fderiv_fun_id, id_apply, add_apply,
      PiLp.add_apply, ← fdEvC (dAx hU hN_cd hx hy) a k u, ← fdEv2 hNx_d y a u,
      ← fdC (dAE (dAE hNx_d y) a) k u, hevL.fderiv_eq, fdMix hS (show ContDiffOn ℝ 2
        (fun p : Euc n × Euc n ↦ nonlinearConn F p.1 p.2 a k) _ from
          (((projK k).comp (clmEval (Euc n) a)).contDiff.comp_contDiffOn hN_cd).of_le (by simp))
        ⟨hx, hy⟩ y u, hevR.fderiv_eq]
  have ht3_d : DifferentiableAt ℝ (fun v ↦ berwaldConn F x v (sprayCoeff F x v) a k) y :=
    dAC (dAE (hB_d.clm_apply hG_d) a) k
  have ht3 : fderiv ℝ (fun v ↦ (2 : ℝ) * berwaldConn F x v (sprayCoeff F x v) a k) y u =
      2 * berwaldCurvature F x y u (sprayCoeff F x y) a k +
        2 * berwaldConn F x y (nonlinearConn F x y u) a k := by
    rw [fderiv_const_mul ht3_d, smul_apply, smul_eq_mul, fdEvC (hB_d.clm_apply hG_d) a k u,
      fdApp hB_d hG_d u, add_apply, PiLp.add_apply]
    change 2 * (berwaldConn F x y (nonlinearConn F x y u) a k +
      berwaldCurvature F x y u (sprayCoeff F x y) a k) = _; ring
  have ht4_d : DifferentiableAt ℝ (fun v ↦ nonlinearConn F x v (nonlinearConn F x v a) k) y :=
    dAC (hN_d.clm_apply (dAE hN_d a)) k
  have ht4 : fderiv ℝ (fun v ↦ nonlinearConn F x v (nonlinearConn F x v a) k) y u =
      berwaldConn F x y u (nonlinearConn F x y a) k +
        nonlinearConn F x y (berwaldConn F x y u a) k := by
    rw [fdC (hN_d.clm_apply (dAE hN_d a)) k u, fdApp hN_d (dAE hN_d a) u, fdEv hN_d a u,
      PiLp.add_apply]
    change nonlinearConn F x y (berwaldConn F x y u a) k +
      berwaldConn F x y u (nonlinearConn F x y a) k = _; ring
  have hq : (fun v ↦ riemannCurvature F x v a k) = fun v ↦
      (((2 : ℝ) * fderiv ℝ (fun z ↦ sprayCoeff F z v) x a k -
        fderiv ℝ (fun z ↦ nonlinearConn F z v) x v a k) +
        (2 : ℝ) * berwaldConn F x v (sprayCoeff F x v) a k) -
        nonlinearConn F x v (nonlinearConn F x v a) k := funext fun v ↦ by
    rw [riemannCurvature_apply]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
  rw [hq]
  exact (DFunLike.congr_fun ((((ht1_d.const_mul 2).hasFDerivAt.sub ht2_d.hasFDerivAt).add
    (ht3_d.const_mul 2).hasFDerivAt).sub ht4_d.hasFDerivAt).fderiv u).trans (by
      simp only [sub_apply, add_apply, ht1, ht2, ht3, ht4]; ring)
private lemma fd_ricci_sum (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U)
    (hy : y ≠ 0) (w : Euc n) : fderiv ℝ (ricciCurvature F x) y w =
      ∑ k : Fin n, fderiv ℝ (fun v ↦ riemannCurvature F x v (eVec k) k) y w := by
  have hS := oSlit hU; have hN_cd := cd_conn hU hF; have hN_d := dAy hN_cd hx hy
  have hR_d : DifferentiableAt ℝ (riemannCurvature F x) y :=
    ((((dAy (cdFx hS (cd_spray hU hF)) hx hy).const_smul (2 : ℝ)).sub
      ((dAy (cdFx hS hN_cd) hx hy).clm_apply dId)).add (((dAy (cd_berwald hU hF) hx hy).clm_apply
        (dAy (cd_spray hU hF) hx hy)).const_smul (2 : ℝ))).sub (hN_d.clm_comp hN_d)
  rw [show ricciCurvature F x = fun v ↦ ∑ k : Fin n, riemannCurvature F x v (eVec k) k from
    funext fun v ↦ ricciCurvature_eq_sum F x v]
  exact fdSum (fun k ↦ dAC (dAE hR_d (eVec k)) k) w
private lemma two_chi_sum (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0)
    (w : Euc n) : (2 : ℝ) * chiCurvatureWith σ F x y w =
      ∑ k : Fin n, (fderiv ℝ (fun z ↦ berwaldConn F z y w (eVec k) k) x y -
        2 * berwaldCurvature F x y (sprayCoeff F x y) w (eVec k) k -
        fderiv ℝ (fun z ↦ nonlinearConn F z y (eVec k) k) x w) := by
  have hN_cd := cd_conn hU hF; have hB_cd := cd_berwald hU hF
  have hDS_cd := cdFy (oSlit hU) (cd_sprayDiv hU hF)
  rw [chi_eq_sDiv hU hF hσ_cd hσ_pos hx hy, smul_apply, sub_apply, smul_eq_mul,
    show ∀ a : ℝ, (2 : ℝ) * ((1 / 2 : ℝ) * a) = a from fun a ↦ by ring]
  change fderiv ℝ (fun p : Euc n × Euc n ↦ fderiv ℝ (sprayDiv F p.1) p.2) (x, y)
    (y, -(2 : ℝ) • sprayCoeff F x y) w - fderiv ℝ (fun z ↦ sprayDiv F z y) x w = _
  rw [fdSplit (dAp hU hDS_cd hx hy), add_apply]
  have hev_DS : ∀ z ∈ U, ∀ v ≠ (0 : Euc n),
      fderiv ℝ (sprayDiv F z) v w = ∑ k : Fin n, berwaldConn F z v w (eVec k) k :=
    fun z hz v hv ↦ by
      have hNd := dAy hN_cd hz hv
      rw [show sprayDiv F z = fun u ↦ ∑ k : Fin n, nonlinearConn F z u (eVec k) k from
        funext fun u ↦ sprayDiv_apply F z u, fdSum (fun k ↦ dAC (dAE hNd (eVec k)) k) w]
      exact Finset.sum_congr rfl fun k _ ↦ fdEvC hNd (eVec k) k w
  have hP1 : fderiv ℝ (fun z ↦ fderiv ℝ (sprayDiv F z) y) x y w =
      ∑ k : Fin n, fderiv ℝ (fun z ↦ berwaldConn F z y w (eVec k) k) x y := by
    rw [← fdEv (dAx hU hDS_cd hx hy) w y, (evEq_x hU hx fun z hz ↦ hev_DS z hz y hy).fderiv_eq]
    exact fdSum (fun k ↦ dAC (dAE (dAE (dAx hU hB_cd hx hy) w) (eVec k)) k) y
  have hP2 : fderiv ℝ (fun v ↦ fderiv ℝ (sprayDiv F x) v) y (-(2 : ℝ) • sprayCoeff F x y) w =
      -(2 : ℝ) * ∑ k : Fin n, berwaldCurvature F x y (sprayCoeff F x y) w (eVec k) k := by
    have hBy := dAy hB_cd hx hy
    rw [map_smul, smul_apply, smul_eq_mul, ← fdEv (dAy hDS_cd hx hy) w,
      (evEq_y hy fun v hv ↦ hev_DS x hx v hv).fderiv_eq,
      fdSum (fun k ↦ dAC (dAE (dAE hBy w) (eVec k)) k) _]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [fdC (dAE (dAE hBy w) (eVec k)) k, fdEv2 hBy w (eVec k)]; rfl
  have hP3 : fderiv ℝ (fun z ↦ sprayDiv F z y) x w =
      ∑ k : Fin n, fderiv ℝ (fun z ↦ nonlinearConn F z y (eVec k) k) x w := by
    rw [show (fun z ↦ sprayDiv F z y) = fun z ↦ ∑ k : Fin n, nonlinearConn F z y (eVec k) k from
      funext fun z ↦ sprayDiv_apply F z y]
    exact fdSum (fun k ↦ dAC (dAE (dAx hU hN_cd hx hy) _) k) w
  rw [hP1, hP2, hP3]; simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
/-- **Shen's Curvature Identity.** -/
theorem two_smul_chiCurvatureWith_eq_riemannCurvature (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hx : x ∈ U) (hy : y ≠ 0) (w : EuclideanSpace ℝ (Fin n)) :
    (2 : ℝ) * chiCurvatureWith σ F x y w = -(2 / 3 : ℝ) * ∑ k : Fin n,
          fderiv ℝ (fun v ↦ riemannCurvature F x v w k) y (EuclideanSpace.single k 1) -
        (1 / 3 : ℝ) * fderiv ℝ (ricciCurvature F x) y w := by
  have htr : ∑ k : Fin n, berwaldConn F x y (nonlinearConn F x y (eVec k)) w k =
      ∑ k : Fin n, nonlinearConn F x y (berwaldConn F x y (eVec k) w) k :=
    (tr_eq_sum_eVec (((berwaldConn F x y).flip w).comp (nonlinearConn F x y))).symm.trans
      ((LinearMap.trace_mul_comm ℝ ((berwaldConn F x y).flip w).toLinearMap
        (nonlinearConn F x y).toLinearMap).trans
        (tr_eq_sum_eVec ((nonlinearConn F x y).comp ((berwaldConn F x y).flip w))))
  have hsymB : ∀ k : Fin n, fderiv ℝ (fun z ↦ berwaldConn F z y (eVec k) w k) x y =
      fderiv ℝ (fun z ↦ berwaldConn F z y w (eVec k) k) x y := fun k ↦
    DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (evEq_x hU hx fun z hz ↦ by
      rw [hF.berwaldConn_symm hU hz hy])) y
  rw [two_chi_sum hU hF hσ_cd hσ_pos hx hy w, fd_ricci_sum hU hF hx hy w]
  simp_rw [fd_riem_c hU hF hx hy, hsymB,
    fun k ↦ hF.berwaldCurvature_symm_13 hU hx hy (eVec k) (sprayCoeff F x y) w,
    fun k ↦ hF.berwaldCurvature_symm_12 hU hx hy w (sprayCoeff F x y) (eVec k),
    fun k ↦ hF.berwaldConn_symm hU hx hy (eVec k) (nonlinearConn F x y w),
    fun k ↦ hF.berwaldConn_symm hU hx hy w (nonlinearConn F x y (eVec k)),
    fun k ↦ hF.berwaldConn_symm hU hx hy w (eVec k)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htr]; ring
/-- **Vanishing of $\chi$-Curvature for Scalar Flag Curvature Independent of Direction.** -/
theorem IsScalarFlagCurvatureOn.chiCurvatureWith_eq_zero {κ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 2 σ U)
    (hσ_pos : ∀ z ∈ U, 0 < σ z) (hK : IsScalarFlagCurvatureOn F U (fun x _ ↦ κ x))
    (hx : x ∈ U) (hy : y ≠ 0) : chiCurvatureWith σ F x y = 0 := by
  have hFx := hF.2 x hx; have hhalf_d := (hFx.contDiffAt_halfSq hy).differentiableAt (by simp)
  have hvel_d := dAy (cd_velDeriv hU hF) hx hy
  ext w; have h2chi := two_smul_chiCurvatureWith_eq_riemannCurvature hU hF hσ_cd hσ_pos hx hy w
  have hR_sum : ∑ k : Fin n, fderiv ℝ (fun v ↦ riemannCurvature F x v w k) y (eVec k) =
      -((n : ℝ) - 1) * κ x * velDerivHalfSq F x y w := by
    have hterm : ∀ k : Fin n, fderiv ℝ (fun v ↦ riemannCurvature F x v w k) y (eVec k) =
        κ x * (2 * velDerivHalfSq F x y (eVec k) * w k -
          fundamentalTensor (F x) y (eVec k) w * y k - velDerivHalfSq F x y w) := fun k ↦ by
      have hev : (fun v ↦ riemannCurvature F x v w k) =ᶠ[𝓝 y]
          fun v ↦ κ x * (2 * halfSq (F x) v * w k - velDerivHalfSq F x v w * v k) :=
        evEq_y hy fun v hv ↦ by
          dsimp only; rw [hK x hx v hv w, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
            PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, two_mul_halfSq,
            hFx.fundamentalTensor_apply_self_left hv]; rfl
      have hd1 : HasFDerivAt (fun v ↦ 2 * halfSq (F x) v * w k) ((2 * w k) • velDerivHalfSq F x y)
          y := ((hhalf_d.hasFDerivAt.const_mul 2).mul_const (w k)).congr_fderiv
            (by ext u; simp [velDerivHalfSq_apply]; ring)
      have hd2 : HasFDerivAt (fun v ↦ velDerivHalfSq F x v w * v k)
          (y k • fundamentalTensor (F x) y w + velDerivHalfSq F x y w • projK k) y := by
        refine (((clmEval ℝ w).hasFDerivAt.comp y hvel_d.hasFDerivAt).mul
          ((projK k).hasFDerivAt (x := y))).congr_fderiv ?_
        ext u
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, apply_apply, smul_eq_mul]
        change velDerivHalfSq F x y w * u k + y k * fundamentalTensor (F x) y u w =
          y k * fundamentalTensor (F x) y w u + velDerivHalfSq F x y w * u k
        rw [hFx.fundamentalTensor_symm hy]; ring
      rw [hev.fderiv_eq, show fderiv ℝ (fun v ↦ κ x * (2 * halfSq (F x) v * w k -
        velDerivHalfSq F x v w * v k)) y = _ from ((hd1.sub hd2).const_mul (κ x)).fderiv]
      simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
      change κ x * ((2 * w k) * velDerivHalfSq F x y (eVec k) - (y k *
        fundamentalTensor (F x) y w (eVec k) + velDerivHalfSq F x y w * eVec k k)) = _
      rw [eVec_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hFx.fundamentalTensor_symm hy]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hs1 : ∑ k : Fin n, 2 * velDerivHalfSq F x y (eVec k) * w k =
      2 * velDerivHalfSq F x y w := by
      conv_rhs => rw [eq_sum_eVec w]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hs2 : ∑ k : Fin n, fundamentalTensor (F x) y (eVec k) w * y k =
      velDerivHalfSq F x y w := by
      rw [velDerivHalfSq_apply, ← hFx.fundamentalTensor_apply_self_left hy,
        show fundamentalTensor (F x) y y w =
          fundamentalTensor (F x) y (∑ k : Fin n, y k • eVec k) w by rw [← eq_sum_eVec y]]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs1, hs2]; ring
  have hRic : fderiv ℝ (ricciCurvature F x) y w =
    2 * ((n : ℝ) - 1) * κ x * velDerivHalfSq F x y w := by
    have hev : ricciCurvature F x =ᶠ[𝓝 y] fun v ↦ 2 * (((n : ℝ) - 1) * κ x) * halfSq (F x) v :=
      evEq_y hy fun v hv ↦ by rw [hK.ricciCurvature_eq hFx hx hv, ← two_mul_halfSq]; ring
    rw [hev.fderiv_eq, (hhalf_d.hasFDerivAt.const_mul (2 * (((n : ℝ) - 1) * κ x))).fderiv]
    simp only [smul_apply, smul_eq_mul]
    change 2 * (((n : ℝ) - 1) * κ x) * velDerivHalfSq F x y w = _; ring
  rw [hR_sum, hRic] at h2chi; rw [zero_apply]; linarith
/-- **Vanishing of $\chi$-Curvature for Constant Flag Curvature.** -/
theorem IsConstantFlagCurvatureOn.chiCurvatureWith_eq_zero {k : ℝ} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hK : IsConstantFlagCurvatureOn F U k) (hx : x ∈ U) (hy : y ≠ 0) :
    chiCurvatureWith σ F x y = 0 :=
  IsScalarFlagCurvatureOn.chiCurvatureWith_eq_zero hU hF hσ_cd hσ_pos hK hx hy
end
end ChiCurvatureDefsAndIdentities
/-! ### 3. Dynamical Covariant Calculus, $\nabla E = 0$, and Cartan--Landsberg -/

section DynamicalCovariantCalculus
variable {n : ℕ}
section Defs
variable (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
section
variable (α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
/-- Dynamical covariant derivative of a covector field: `(∇α)(w) = G(α)(w) - α(N w)`. -/
@[expose] noncomputable def dynamicalCovDerivCovector (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  geodesicSprayDeriv F α x y - (α x y).comp (nonlinearConn F x y)
theorem dynamicalCovDerivCovector_def : dynamicalCovDerivCovector F α = fun x y ↦
    geodesicSprayDeriv F α x y - (α x y).comp (nonlinearConn F x y) := rfl
@[simp, grind =] theorem dynamicalCovDerivCovector_apply (x y w : EuclideanSpace ℝ (Fin n)) :
    dynamicalCovDerivCovector F α x y w =
      geodesicSprayDeriv F α x y w - α x y (nonlinearConn F x y w) := rfl
end
section
variable (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
/-- Dynamical covariant derivative of a bilinear form:
`(∇B)(u, v) = G(B)(u, v) - B(N u, v) - B(u, N v)`. -/
@[expose] noncomputable def dynamicalCovDerivBilin (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  geodesicSprayDeriv F B x y - (B x y).comp (nonlinearConn F x y) -
    ((B x y).flip.comp (nonlinearConn F x y)).flip
theorem dynamicalCovDerivBilin_def : dynamicalCovDerivBilin F B = fun x y ↦
    geodesicSprayDeriv F B x y - (B x y).comp (nonlinearConn F x y) -
      ((B x y).flip.comp (nonlinearConn F x y)).flip := rfl
@[simp, grind =] theorem dynamicalCovDerivBilin_apply (x y u v : EuclideanSpace ℝ (Fin n)) :
    dynamicalCovDerivBilin F B x y u v = geodesicSprayDeriv F B x y u v -
      B x y (nonlinearConn F x y u) v - B x y u (nonlinearConn F x y v) := rfl
end
section
variable (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
/-- Dynamical covariant derivative of an endomorphism: `(∇A)(u) = G(A)(u) + N(A u) - A(N u)`. -/
@[expose] noncomputable def dynamicalCovDerivEndo (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  geodesicSprayDeriv F A x y + (nonlinearConn F x y).comp (A x y) -
    (A x y).comp (nonlinearConn F x y)
theorem dynamicalCovDerivEndo_def : dynamicalCovDerivEndo F A = fun x y ↦
    geodesicSprayDeriv F A x y + (nonlinearConn F x y).comp (A x y) -
      (A x y).comp (nonlinearConn F x y) := rfl
@[simp, grind =] theorem dynamicalCovDerivEndo_apply (x y u : EuclideanSpace ℝ (Fin n)) :
    dynamicalCovDerivEndo F A x y u = geodesicSprayDeriv F A x y u +
      nonlinearConn F x y (A x y u) - A x y (nonlinearConn F x y u) := rfl
end
/-- The Berwald horizontal covariant derivative `I_{v; u}` of the mean Cartan 1-form. -/
@[expose] noncomputable def berwaldHorizCovDerivCartan (x y u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fun z ↦ cartanOneForm (F z) y v) x u -
    fderiv ℝ (fun w ↦ cartanOneForm (F x) w v) y (nonlinearConn F x y u) -
    cartanOneForm (F x) y (berwaldConn F x y u v)
theorem berwaldHorizCovDerivCartan_def : berwaldHorizCovDerivCartan F = fun x y u v ↦
    fderiv ℝ (fun z ↦ cartanOneForm (F z) y v) x u -
      fderiv ℝ (fun w ↦ cartanOneForm (F x) w v) y (nonlinearConn F x y u) -
      cartanOneForm (F x) y (berwaldConn F x y u v) := rfl
@[simp, grind =] theorem berwaldHorizCovDerivCartan_apply (x y u v : EuclideanSpace ℝ (Fin n)) :
    berwaldHorizCovDerivCartan F x y u v = fderiv ℝ (fun z ↦ cartanOneForm (F z) y v) x u -
      fderiv ℝ (fun w ↦ cartanOneForm (F x) w v) y (nonlinearConn F x y u) -
      cartanOneForm (F x) y (berwaldConn F x y u v) := rfl
end Defs
section DefsWithSigma
variable (σ : EuclideanSpace ℝ (Fin n) → ℝ)
  (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
/-- The semi-basic 2-form `d_h d_J S` relative to volume density `σ`. -/
@[expose] noncomputable def horizVertMixedSCurvature (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  horizFDeriv F (fun z w ↦ fderiv ℝ (sCurvatureWith σ F z) w) x y -
    (horizFDeriv F (fun z w ↦ fderiv ℝ (sCurvatureWith σ F z) w) x y).flip
theorem horizVertMixedSCurvature_def : horizVertMixedSCurvature σ F = fun x y ↦
    horizFDeriv F (fun z w ↦ fderiv ℝ (sCurvatureWith σ F z) w) x y -
      (horizFDeriv F (fun z w ↦ fderiv ℝ (sCurvatureWith σ F z) w) x y).flip := rfl
@[simp, grind =] theorem horizVertMixedSCurvature_apply (x y u v : EuclideanSpace ℝ (Fin n)) :
    horizVertMixedSCurvature σ F x y u v =
      horizFDeriv F (fun z w ↦ fderiv ℝ (sCurvatureWith σ F z) w) x y u v -
        horizFDeriv F (fun z w ↦ fderiv ℝ (sCurvatureWith σ F z) w) x y v u := rfl
/-- Skew-symmetry of `horizVertMixedSCurvature`. -/
theorem horizVertMixedSCurvature_skew (x y u v : EuclideanSpace ℝ (Fin n)) :
    horizVertMixedSCurvature σ F x y u v = -horizVertMixedSCurvature σ F x y v u := by
  simp only [horizVertMixedSCurvature_apply]; ring
/-- The mean Landsberg covector `J = ∇(D_y τ_σ)` relative to volume density `σ`. -/
@[expose] noncomputable def meanLandsbergCovector (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  dynamicalCovDerivCovector F (fun z w ↦ fderiv ℝ (distortionWith σ F z) w) x y
theorem meanLandsbergCovector_def : meanLandsbergCovector σ F =
    dynamicalCovDerivCovector F (fun z w ↦ fderiv ℝ (distortionWith σ F z) w) := rfl
@[simp, grind =] theorem meanLandsbergCovector_apply (x y u : EuclideanSpace ℝ (Fin n)) :
    meanLandsbergCovector σ F x y u =
      dynamicalCovDerivCovector F (fun z w ↦ fderiv ℝ (distortionWith σ F z) w) x y u := rfl
end DefsWithSigma
section
variable {σ : EuclideanSpace ℝ (Fin n) → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {x y : EuclideanSpace ℝ (Fin n)}
/-- **Metric Compatibility:** `∇ g = 0` on `U ×ˢ {0}ᶜ`. -/
theorem dynamicalCovDerivBilin_fundamentalTensor_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠ 0) :
    dynamicalCovDerivBilin F (fun z w ↦ fundamentalTensor (F z) w) x y = 0 := by
  have hS := oSlit hU; have hFx := hF.2 x hx; have hL_cd := cd_halfSq hF
  have hV_cd := cd_velDeriv hU hF; have hg_cd := cd_fundTensor hU hF; have hG_cd := cd_spray hU hF
  have hstep : ∀ u v : Euc n, 2 * fderiv ℝ (fundamentalTensor (F x)) y (sprayCoeff F x y) u v +
      2 * fundamentalTensor (F x) y (nonlinearConn F x y u) v =
      fderiv ℝ (fun z ↦ fundamentalTensor (F z) y u v) x y +
      (fderiv ℝ (fun z ↦ velDerivHalfSq F z y v) x u -
        fderiv ℝ (fun z ↦ velDerivHalfSq F z y u) x v) := fun u v ↦ by
    have hev : (fun w ↦ fundamentalTensor (F x) w ((2 : ℝ) • sprayCoeff F x w) v) =ᶠ[𝓝 y]
        fun w ↦ sprayRHS F x w v :=
          evEq_y hy fun w hw ↦ fundamentalTensor_two_smul_sprayCoeff hFx hw v
    have hL_val : fderiv ℝ (fun w ↦ fundamentalTensor (F x) w ((2 : ℝ) • sprayCoeff F x w) v) y u =
        2 * fderiv ℝ (fundamentalTensor (F x)) y (sprayCoeff F x y) u v +
          2 * fundamentalTensor (F x) y (nonlinearConn F x y u) v := by
      rw [show fderiv ℝ (fun w ↦ fundamentalTensor (F x) w ((2 : ℝ) • sprayCoeff F x w) v) y u = _
        from DFunLike.congr_fun ((clmEval ℝ v).hasFDerivAt.comp y
          ((dAy hg_cd hx hy).hasFDerivAt.clm_apply
            ((dAy hG_cd hx hy).hasFDerivAt.const_smul (2 : ℝ)))).fderiv u]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Pi.smul_apply, flip_apply,
        apply_apply, map_smul, smul_eq_mul]
      have h1 := hFx.cartanTensor_symm_12 hy u (sprayCoeff F x y) v
      simp only [cartanTensor_apply] at h1
      change 2 * fundamentalTensor (F x) y (nonlinearConn F x y u) v +
        2 * fderiv ℝ (fundamentalTensor (F x)) y u (sprayCoeff F x y) v = _; linarith
    have hQ_cd : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ velDerivHalfSq F p.1 p.2 v) (Slit U) :=
      (clmEval ℝ v).contDiff.comp_contDiffOn hV_cd
    have hQx_d := dAy (cdFx hS hQ_cd) hx hy
    have hM_eq : (fun w ↦ fderiv ℝ (fun z ↦ velDerivHalfSq F z w) x w v) =ᶠ[𝓝 y]
        fun w ↦ fderiv ℝ (fun z ↦ velDerivHalfSq F z w v) x w :=
      evEq_y hy fun w hw ↦ (fdEv (dAx hU hV_cd hx hw) v w).symm
    have hevR : (fun z ↦ fderiv ℝ (fun w ↦ velDerivHalfSq F z w v) y u) =ᶠ[𝓝 x]
        fun z ↦ fundamentalTensor (F z) y u v := evEq_x hU hx fun z hz ↦ fdEv (dAy hV_cd hz hy) v u
    have hR_val : fderiv ℝ (fun w ↦ sprayRHS F x w v) y u =
        fderiv ℝ (fun z ↦ fundamentalTensor (F z) y u v) x y +
        (fderiv ℝ (fun z ↦ velDerivHalfSq F z y v) x u -
          fderiv ℝ (fun z ↦ velDerivHalfSq F z y u) x v) := by
      change fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ velDerivHalfSq F z w) x w v -
        posDerivHalfSq F x w v) y u = _
      have hpos_d : DifferentiableAt ℝ (fun w ↦ posDerivHalfSq F x w v) y :=
        dAE (dAy (cdFx hS hL_cd) hx hy) v
      rw [fderiv_fun_sub ((hQx_d.clm_apply dId).congr_of_eventuallyEq hM_eq) hpos_d, sub_apply,
        hM_eq.fderiv_eq, fdApp hQx_d dId u, fderiv_fun_id, id_apply, ← fdEv hQx_d y u,
        fdMix hS (hQ_cd.of_le (by simp)) ⟨hx, hy⟩ y u, hevR.fderiv_eq]
      simp only [posDerivHalfSq_apply]; rw [fdMix hS (hL_cd.of_le (by simp)) ⟨hx, hy⟩ v u]
      change _ + _ - fderiv ℝ (fun z ↦ velDerivHalfSq F z y u) x v = _; ring
    rw [← hL_val, hev.fderiv_eq, hR_val]
  ext u v; rw [dynamicalCovDerivBilin_apply, geodesicSprayDeriv_apply, zero_apply, zero_apply]
  change fderiv ℝ (fun p : Euc n × Euc n ↦ fundamentalTensor (F p.1) p.2) (x, y)
    (y, -(2 : ℝ) • sprayCoeff F x y) u v - _ - _ = 0
  rw [fdSplit (dAp hU hg_cd hx hy), add_apply, add_apply, map_smul, smul_apply, smul_apply,
    smul_eq_mul]; dsimp only
  have h1 := hstep u v; have h2 := hstep v u
  have hgx_sym : fderiv ℝ (fun z ↦ fundamentalTensor (F z) y v u) x y =
      fderiv ℝ (fun z ↦ fundamentalTensor (F z) y u v) x y :=
    DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (evEq_x hU hx fun z hz ↦
      (hF.2 z hz).fundamentalTensor_symm hy v u)) y
  have hgy_sym : fderiv ℝ (fundamentalTensor (F x)) y (sprayCoeff F x y) v u =
      fderiv ℝ (fundamentalTensor (F x)) y (sprayCoeff F x y) u v := by
    have h := hFx.cartanTensor_symm_23 hy (sprayCoeff F x y) v u
    simp only [cartanTensor_apply] at h; linarith
  rw [← fdEv2 (dAx hU hg_cd hx hy) u v y]
  rw [hFx.fundamentalTensor_symm hy (nonlinearConn F x y v) u, hgx_sym, hgy_sym] at h2; linarith
/-- Leibniz rule for `dynamicalCovDerivEndo`. -/
theorem dynamicalCovDerivEndo_comp {A₁ A₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hA₁ : DifferentiableAt ℝ (uncurry A₁) (x, y)) (hA₂ : DifferentiableAt ℝ (uncurry A₂) (x, y)) :
    dynamicalCovDerivEndo F (fun z w ↦ (A₁ z w).comp (A₂ z w)) x y =
      (dynamicalCovDerivEndo F A₁ x y).comp (A₂ x y) +
        (A₁ x y).comp (dynamicalCovDerivEndo F A₂ x y) := by
  have hG : geodesicSprayDeriv F (fun z w ↦ (A₁ z w).comp (A₂ z w)) x y =
      (geodesicSprayDeriv F A₁ x y).comp (A₂ x y) +
        (A₁ x y).comp (geodesicSprayDeriv F A₂ x y) := by
    rw [show geodesicSprayDeriv F (fun z w ↦ (A₁ z w).comp (A₂ z w)) x y = _ from
      DFunLike.congr_fun (((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Euc n) (F := Euc n)
        (G := Euc n)).hasFDerivAt (A₁ x y, A₂ x y)).comp (x, y)
          (hA₁.hasFDerivAt.prodMk hA₂.hasFDerivAt)).fderiv (y, -(2 : ℝ) • sprayCoeff F x y)]
    simp only [geodesicSprayDeriv_apply, ContinuousLinearMap.comp_apply,
      IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.prod_apply, add_comm]
  ext u; simp only [dynamicalCovDerivEndo_apply, hG, add_apply, ContinuousLinearMap.comp_apply,
    map_add, map_sub]; abel_nf
/-- If `B z w u v = g(A z w u, v)` on `U ×ˢ {0}ᶜ` and `∇ B = 0`, then `∇ A = 0`. -/
theorem dynamicalCovDerivEndo_inv_mul_eq_zero_of_eq_zero (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U)
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hx : x ∈ U) (hy : y ≠ 0) (hA : DifferentiableAt ℝ (uncurry A) (x, y))
    (hrep : ∀ z ∈ U, ∀ w ≠ 0, ∀ u v, B z w u v = fundamentalTensor (F z) w (A z w u) v)
    (hB0 : dynamicalCovDerivBilin F B x y = 0) : dynamicalCovDerivEndo F A x y = 0 := by
  have hg_diff := dAp hU (cd_fundTensor hU hF) hx hy
  have hB_diff : DifferentiableAt ℝ (uncurry B) (x, y) :=
    (hg_diff.clm_comp hA).congr_of_eventuallyEq (evEq_slit hU hx hy fun z hz w hw ↦ by
      ext u v; exact hrep z hz w hw u v)
  have hG : ∀ u v, geodesicSprayDeriv F B x y u v =
      geodesicSprayDeriv F (fun z w ↦ fundamentalTensor (F z) w) x y (A x y u) v +
        fundamentalTensor (F x) y (geodesicSprayDeriv F A x y u) v := fun u v ↦ by
    have hev : (fun p : Euc n × Euc n ↦ B p.1 p.2 u v) =ᶠ[𝓝 (x, y)]
        fun p ↦ fundamentalTensor (F p.1) p.2 (A p.1 p.2 u) v :=
      evEq_slit hU hx hy fun z hz w hw ↦ hrep z hz w hw u v
    have hL : fderiv ℝ (fun p : Euc n × Euc n ↦ B p.1 p.2 u v) (x, y)
        (y, -(2 : ℝ) • sprayCoeff F x y) = geodesicSprayDeriv F B x y u v :=
      fdEv2 hB_diff u v (y, -(2 : ℝ) • sprayCoeff F x y)
    rw [← hL, DFunLike.congr_fun hev.fderiv_eq (y, -(2 : ℝ) • sprayCoeff F x y)]
    change fderiv ℝ (fun p ↦ fundamentalTensor (F p.1) p.2 (uncurry A p u) v) (x, y) _ = _
    rw [fdEv (hg_diff.clm_apply (dAE hA u)) v, fdApp hg_diff (dAE hA u), fdEv hA u, add_apply,
      add_comm]; rfl
  refine ContinuousLinearMap.ext fun u ↦ ?_; by_contra hne
  set w := dynamicalCovDerivEndo F A x y u
  have hpos := (hF.2 x hx).fundamentalTensor_pos hy (show w ≠ 0 from hne)
  have hg0 := DFunLike.congr_fun (DFunLike.congr_fun
    (dynamicalCovDerivBilin_fundamentalTensor_eq_zero hU hF hx hy) (A x y u)) w
  have hB0' := DFunLike.congr_fun (DFunLike.congr_fun hB0 u) w
  simp only [dynamicalCovDerivBilin_apply, zero_apply] at hg0 hB0'
  rw [hG, hrep x hx y hy, hrep x hx y hy] at hB0'
  change 0 < fundamentalTensor (F x) y (geodesicSprayDeriv F A x y u +
    nonlinearConn F x y (A x y u) - A x y (nonlinearConn F x y u)) w at hpos
  rw [map_sub, map_add, sub_apply, add_apply] at hpos; linarith
/-- If `∇ A = 0` at `(x, y)`, then `G(tr(A^a)) = 0` at `(x, y)` for every `a : ℕ`. -/
theorem geodesicSprayDeriv_trace_pow_eq_zero_of_dynamicalCovDerivEndo_eq_zero
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hA : DifferentiableAt ℝ (uncurry A) (x, y)) (hA0 : dynamicalCovDerivEndo F A x y = 0)
    (a : ℕ) : geodesicSprayDeriv F (fun z w ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((A z w) ^ a).toLinearMap) x y = 0 := by
  have hpow : ∀ k : ℕ, DifferentiableAt ℝ (uncurry fun z w ↦ (A z w) ^ k) (x, y) ∧
      dynamicalCovDerivEndo F (fun z w ↦ (A z w) ^ k) x y = 0 := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨differentiableAt_const (1 : Euc n →L[ℝ] Euc n), ?_⟩
      ext u; simp only [pow_zero, dynamicalCovDerivEndo_apply, geodesicSprayDeriv_apply,
        show uncurry (fun (_ _ : Euc n) ↦ (1 : Euc n →L[ℝ] Euc n)) = fun _ ↦ 1 from rfl,
        fderiv_const_apply, zero_apply, zero_add]
      change (nonlinearConn F x y u - nonlinearConn F x y u) _ = 0; rw [sub_self]; rfl
    | succ k ih =>
      rw [show (fun z w ↦ (A z w) ^ (k + 1)) = fun z w ↦ ((A z w) ^ k).comp (A z w) from by
        ext z w u; rw [pow_succ]; rfl]
      exact ⟨ih.1.clm_comp hA, by rw [dynamicalCovDerivEndo_comp ih.1 hA, ih.2, hA0,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero]⟩
  obtain ⟨hd_pow, h0_pow⟩ := hpow a
  let trCLM : (Euc n →L[ℝ] Euc n) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ (Euc n)).comp (ContinuousLinearMap.coeLM ℝ))
  have hcomm : geodesicSprayDeriv F (fun z w ↦ (A z w) ^ a) x y =
      ((A x y) ^ a).comp (nonlinearConn F x y) - (nonlinearConn F x y).comp ((A x y) ^ a) :=
    eq_of_sub_eq_zero (by rw [← h0_pow, dynamicalCovDerivEndo_def]; abel_nf)
  rw [show geodesicSprayDeriv F (fun z w ↦ LinearMap.trace ℝ (Euc n) ((A z w) ^ a).toLinearMap) x y
    = LinearMap.trace ℝ (Euc n) (geodesicSprayDeriv F (fun z w ↦ (A z w) ^ a) x y).toLinearMap
    from DFunLike.congr_fun (trCLM.hasFDerivAt.comp (x, y) hd_pow.hasFDerivAt).fderiv _, hcomm]
  change LinearMap.trace ℝ (Euc n) ((((A x y) ^ a).toLinearMap * (nonlinearConn F x y).toLinearMap)
    - ((nonlinearConn F x y).toLinearMap * ((A x y) ^ a).toLinearMap)) = 0
  rw [map_sub, LinearMap.trace_mul_comm ℝ ((A x y) ^ a).toLinearMap, sub_self]
private lemma hvm_eq_sDiv (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    horizVertMixedSCurvature σ F x y = horizFDeriv F (fun z w ↦ fderiv ℝ (sprayDiv F z) w) x y -
      (horizFDeriv F (fun z w ↦ fderiv ℝ (sprayDiv F z) w) x y).flip := by
  have hσ1 : ContDiffOn ℝ 1 σ U := hσ_cd.of_le (by norm_num); let φ : Euc n → ℝ :=
    fun z ↦ Real.log (σ z)
  have hφ_at := (hσ_cd.log fun z hz ↦ (hσ_pos z hz).ne').contDiffAt (hU.mem_nhds hx)
  have hdφ := (hφ_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hDS_cd := cdFy (oSlit hU) (cd_sprayDiv hU hF)
  have hevx : (fun z ↦ fderiv ℝ (sCurvatureWith σ F z) y) =ᶠ[𝓝 x]
      fun z ↦ fderiv ℝ (sprayDiv F z) y - fderiv ℝ φ z :=
    evEq_x hU hx fun z hz ↦ fd_sCurv_sub hU hF hσ1 hσ_pos hz hy
  have hevy : (fun w ↦ fderiv ℝ (sCurvatureWith σ F x) w) =ᶠ[𝓝 y]
      fun w ↦ fderiv ℝ (sprayDiv F x) w - fderiv ℝ φ x :=
    evEq_y hy fun w hw ↦ fd_sCurv_sub hU hF hσ1 hσ_pos hx hw
  ext u v; simp only [horizVertMixedSCurvature_apply, horizFDeriv_apply, sub_apply, flip_apply]
  rw [hevx.fderiv_eq, fderiv_fun_sub (dAx hU hDS_cd hx hy) hdφ, hevy.fderiv_eq, fderiv_sub_const]
  simp only [sub_apply]; linarith [(hφ_at.isSymmSndFDerivAt (by simp)).eq u v]
/-- Contracting `horizVertMixedSCurvature σ F x y` with `y` recovers
`2 • chiCurvatureWith σ F x y`. -/
theorem horizVertMixedSCurvature_apply_self (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    horizVertMixedSCurvature σ F x y y = (2 : ℝ) • chiCurvatureWith σ F x y := by
  have hS_cd := cd_sprayDiv hU hF; have hDS_cd := cdFy (oSlit hU) hS_cd
  have hE_rad : ∀ v, fderiv ℝ (fun w ↦ fderiv ℝ (sprayDiv F x) w) y v y = 0 := fun v ↦ by
    rw [symm2_y hS_cd hx hy v y, eulerSelf (posHom_dS hU hF hx) hy (dAy hDS_cd hx hy), zero_smul,
      zero_apply]
  have hev : (fun z ↦ fderiv ℝ (sprayDiv F z) y y) =ᶠ[𝓝 x] fun z ↦ sprayDiv F z y :=
    evEq_x hU hx fun z hz ↦ by
      simpa only [one_smul] using eulerSelf (hF.isPosHomogeneousOn_sprayDiv hU hz) hy
        (dAy hS_cd hz hy)
  ext v; rw [hvm_eq_sDiv hU hF hσ_cd hσ_pos hx hy, chi_eq_sDiv hU hF hσ_cd hσ_pos hx hy]
  simp only [sub_apply, flip_apply, smul_apply, smul_eq_mul]
  have hDS_diff : DifferentiableAt ℝ (uncurry fun z w ↦ fderiv ℝ (sprayDiv F z) w) (x, y) :=
    dAp hU hDS_cd hx hy
  rw [show ∀ a : ℝ, (2 : ℝ) * ((1 / 2 : ℝ) * a) = a from fun a ↦ by ring,
    geodesicSprayDeriv_eq_horizFDeriv_self hU hF hx hy hDS_diff]
  simp only [horizFDeriv_apply, sub_apply, hE_rad (nonlinearConn F x y v), sub_zero]
  rw [← fdEv (dAx hU hDS_cd hx hy) y v, hev.fderiv_eq]
private lemma two_smul_chi_eq (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    (2 : ℝ) • chiCurvatureWith σ F x y = fderiv ℝ (fun z ↦ fderiv ℝ (sprayDiv F z) y) x y +
      fderiv ℝ (fderiv ℝ (sprayDiv F x)) y (-(2 : ℝ) • sprayCoeff F x y) -
      fderiv ℝ (fun z ↦ sprayDiv F z y) x := by
  rw [chi_eq_sDiv hU hF hσ_cd hσ_pos hx hy, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
    one_smul, geodesicSprayDeriv_apply]
  change fderiv ℝ (fun p : Euc n × Euc n ↦ fderiv ℝ (sprayDiv F p.1) p.2) (x, y)
    (y, -(2 : ℝ) • sprayCoeff F x y) - _ = _
  rw [fdSplit (dAp hU (cdFy (oSlit hU) (cd_sprayDiv hU hF)) hx hy)]
private lemma dA_mBerw (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (hx : x ∈ U) (hy : y ≠
    0) :
    DifferentiableAt ℝ (uncurry (meanBerwaldCurvature F)) (x, y) :=
  ((dAp hU (cdFy (oSlit hU) (cdFy (oSlit hU) (cd_sprayDiv hU hF))) hx hy).const_smul
    (1 / 2 : ℝ)).congr_of_eventuallyEq (evEq_slit hU hx hy fun z hz w hw ↦ by
      ext a b; exact meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hz hw a b)
/-- Fundamental identity `D_y(2 • χ_σ)(u, v) = 2 * (∇ E)(u, v) + (d_h d_J S)(u, v)`. -/
theorem fderiv_two_smul_chiCurvatureWith (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun w ↦ (2 : ℝ) • chiCurvatureWith σ F x w) y u v =
      (2 : ℝ) * dynamicalCovDerivBilin F (meanBerwaldCurvature F) x y u v +
        horizVertMixedSCurvature σ F x y u v := by
  have hS := oSlit hU; have hS_cd := cd_sprayDiv hU hF
  have hDS_cd := cdFy hS hS_cd; have hD2S_cd := cdFy hS hDS_cd
  have hev_chi : (fun w ↦ (2 : ℝ) • chiCurvatureWith σ F x w) =ᶠ[𝓝 y]
      fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ (sprayDiv F z) w) x w +
        fderiv ℝ (fderiv ℝ (sprayDiv F x)) w (-(2 : ℝ) • sprayCoeff F x w) -
        fderiv ℝ (fun z ↦ sprayDiv F z w) x :=
          evEq_y hy fun w hw ↦ two_smul_chi_eq hU hF hσ_cd hσ_pos hx hw
  have hDSx_d := dAy (cdFx hS hDS_cd) hx hy; have hD2S_d := dAy hD2S_cd hx hy
  have hG_d := dAy (cd_spray hU hF) hx hy; have h3_d := dAy (cdFx hS hS_cd) hx hy
  have hP1 : fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ (sprayDiv F z) w) x w) y u v =
      fderiv ℝ (fun z ↦ fderiv ℝ (sprayDiv F z) y) x u v +
        fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ (sprayDiv F z)) y) x y u v := by
    rw [fdApp hDSx_d dId u, fderiv_fun_id, id_apply, add_apply, ← fdEv hDSx_d y u,
      ← fdEv (dAx hU hD2S_cd hx hy) u y]
    exact congrArg _ (congrArg (fun L : Euc n →L[ℝ] ℝ ↦ L v)
      (fdMix hS (hDS_cd.of_le (by simp)) ⟨hx, hy⟩ y u))
  have hP2 : fderiv ℝ (fun w ↦ fderiv ℝ (fderiv ℝ (sprayDiv F x)) w (-(2 : ℝ) • sprayCoeff F x w))
      y u v = -(2 : ℝ) * fderiv ℝ (fderiv ℝ (sprayDiv F x)) y (nonlinearConn F x y u) v +
        fderiv ℝ (fderiv ℝ (fderiv ℝ (sprayDiv F x))) y u (-(2 : ℝ) • sprayCoeff F x y) v := by
    rw [fdApp hD2S_d (hG_d.fun_const_smul (-(2 : ℝ))) u, add_apply,
      show fderiv ℝ (fun w ↦ -(2 : ℝ) • sprayCoeff F x w) y u = -(2 : ℝ) • nonlinearConn F x y u
        from by rw [(hG_d.hasFDerivAt.fun_const_smul (-(2 : ℝ))).fderiv]; rfl,
      map_smul, smul_apply, smul_eq_mul]
  have hP3 : fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ sprayDiv F z w) x) y u v =
      fderiv ℝ (fun z ↦ fderiv ℝ (sprayDiv F z) y) x v u := by
    rw [← fdEv h3_d v u, fdMix hS (hS_cd.of_le (by simp)) ⟨hx, hy⟩ v u,
      fdEv (dAx hU hDS_cd hx hy) u v]
  have hGE : (2 : ℝ) * geodesicSprayDeriv F (meanBerwaldCurvature F) x y u v =
      fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ (sprayDiv F z)) y) x y u v +
        fderiv ℝ (fderiv ℝ (fderiv ℝ (sprayDiv F x))) y (-(2 : ℝ) • sprayCoeff F x y) u v := by
    have h2E_d := dA_mBerw hU hF hx hy; have hD2_d := dAp hU hD2S_cd hx hy
    have hev_uv : (fun p : Euc n × Euc n ↦ (2 : ℝ) * uncurry (meanBerwaldCurvature F) p u v) =ᶠ[𝓝
        (x, y)] fun p ↦ fderiv ℝ (fderiv ℝ (sprayDiv F p.1)) p.2 u v :=
      evEq_slit hU hx hy fun z hz w hw ↦ by
        change (2 : ℝ) * meanBerwaldCurvature F z w u v = _
        rw [meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hz hw u v]; ring
    have h1 := DFunLike.congr_fun
      (((dAE (dAE h2E_d u) v).hasFDerivAt.const_mul (2 : ℝ)).fderiv.symm.trans hev_uv.fderiv_eq)
        (y, -(2 : ℝ) • sprayCoeff F x y)
    rw [smul_apply, smul_eq_mul, fdEv2 h2E_d u v, fdEv2 hD2_d u v, fdSplit hD2_d, add_apply,
      add_apply] at h1; exact h1
  rw [hev_chi.fderiv_eq, show fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ (sprayDiv F z) w) x w +
    fderiv ℝ (fderiv ℝ (sprayDiv F x)) w (-(2 : ℝ) • sprayCoeff F x w) -
    fderiv ℝ (fun z ↦ sprayDiv F z w) x) y = _ from (((hDSx_d.clm_apply dId).hasFDerivAt.add
      (hD2S_d.clm_apply (hG_d.fun_const_smul (-(2 : ℝ)))).hasFDerivAt).sub h3_d.hasFDerivAt).fderiv,
    sub_apply, sub_apply, add_apply, add_apply, hP1, hP2, hP3,
    DFunLike.congr_fun (symm2_y hDS_cd hx hy u (-(2 : ℝ) • sprayCoeff F x y)) v,
    dynamicalCovDerivBilin_apply, mul_sub, mul_sub, hGE,
    meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hx hy (nonlinearConn F x y u) v,
    meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hx hy u (nonlinearConn F x y v),
    hvm_eq_sDiv hU hF hσ_cd hσ_pos hx hy]
  simp only [sub_apply, flip_apply, horizFDeriv_apply]
  rw [symm2_y hS_cd hx hy (nonlinearConn F x y v) u]; ring
private lemma cd_two_smul_chi (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) :
    ContDiffOn ℝ ∞ (fun w ↦ (2 : ℝ) • chiCurvatureWith σ F x w) ({(0 : Euc n)}ᶜ : Set _) := by
  have hS := oSlit hU; have hS_cd := cd_sprayDiv hU hF; have hDS_cd := cdFy hS hS_cd
  exact (((cdOn_y (cdFx hS hDS_cd) hx).clm_apply contDiffOn_id).add
    ((cdOn_y (cdFy hS hDS_cd) hx).clm_apply
      ((contDiffOn_const (c := -(2 : ℝ))).smul (hF.contDiffOn_sprayCoeff hU hx)))
    |>.sub (cdOn_y (cdFx hS hS_cd) hx)).congr fun w hw ↦ two_smul_chi_eq hU hF hσ_cd hσ_pos hx hw
private lemma dA_hvm (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 2 σ U)
    (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    DifferentiableAt ℝ (horizVertMixedSCurvature σ F x) y := by
  have hS := oSlit hU; have hDS_cd := cdFy hS (cd_sprayDiv hU hF)
  have hA_d : DifferentiableAt ℝ (fun w ↦ horizFDeriv F (fun z v ↦ fderiv ℝ (sprayDiv F z) v) x w)
      y := (dAy (cdFx hS hDS_cd) hx hy).sub
        ((dAy (cdFy hS hDS_cd) hx hy).clm_comp (dAy (cd_conn hU hF) hx hy))
  let flipLM : (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) →ₗ[ℝ] (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :=
    { toFun := ContinuousLinearMap.flip, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let flipCLM := flipLM.mkContinuous 1 fun L ↦ le_of_eq (by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_flip L)
  exact (hA_d.sub (flipCLM.differentiableAt.comp y hA_d)).congr_of_eventuallyEq
    (evEq_y hy fun w hw ↦ hvm_eq_sDiv hU hF hσ_cd hσ_pos hx hw)
private lemma tfae_mB_12 (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (h1 : ∀ x ∈ U, ∀ y ≠ 0, dynamicalCovDerivBilin F (meanBerwaldCurvature F) x y = 0)
    (hx : x ∈ U) (hy : y ≠ 0) : fderiv ℝ (horizVertMixedSCurvature σ F x) y = 0 := by
  have hev : (fun w ↦ fderiv ℝ (fun v ↦ (2 : ℝ) • chiCurvatureWith σ F x v) w) =ᶠ[𝓝 y]
      horizVertMixedSCurvature σ F x := evEq_y hy fun w hw ↦ by
    ext u v; rw [fderiv_two_smul_chiCurvatureWith hU hF hσ_cd hσ_pos hx hw u v, h1 x hx w hw,
      zero_apply, zero_apply, mul_zero, zero_add]
  have hchi_cd2 : ContDiffAt ℝ 2 (fun w ↦ (2 : ℝ) • chiCurvatureWith σ F x w) y :=
    ((cd_two_smul_chi hU hF hσ_cd hσ_pos hx).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le
      (by simp)
  have hsym12 : ∀ a b c, fderiv ℝ (horizVertMixedSCurvature σ F x) y a b c =
      fderiv ℝ (horizVertMixedSCurvature σ F x) y b a c := fun a b c ↦ by
    rw [← hev.fderiv_eq]; exact DFunLike.congr_fun ((hchi_cd2.isSymmSndFDerivAt (by simp)).eq a b) c
  have hΩ_d := dA_hvm hU hF hσ_cd hσ_pos hx hy
  have hskew23 : ∀ a b c, fderiv ℝ (horizVertMixedSCurvature σ F x) y a b c =
      -fderiv ℝ (horizVertMixedSCurvature σ F x) y a c b := fun a b c ↦ by
    rw [← fdEv2 hΩ_d b c a, ← fdEv2 hΩ_d c b a, show (fun w ↦ horizVertMixedSCurvature σ F x w b c)
      = fun w ↦ -horizVertMixedSCurvature σ F x w c b from
        funext fun w ↦ horizVertMixedSCurvature_skew σ F x w b c, fderiv_fun_neg, neg_apply]
  ext a b c; rw [zero_apply, zero_apply, zero_apply]
  linarith [hsym12 a b c, hskew23 b a c, hsym12 b c a, hskew23 c b a, hsym12 c a b, hskew23 a c b]
private lemma tfae_mB_31 (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    {η : Euc n → Euc n →L[ℝ] Euc n →L[ℝ] ℝ} (hskew : ∀ x ∈ U, ∀ u v, η x u v = -η x v u)
    (hη : ∀ x ∈ U, ∀ y ≠ 0, (2 : ℝ) • chiCurvatureWith σ F x y = η x y)
    (hx : x ∈ U) (hy : y ≠ 0) : dynamicalCovDerivBilin F (meanBerwaldCurvature F) x y = 0 := by
  have hS_cd := cd_sprayDiv hU hF; have hE_diff := dA_mBerw hU hF hx hy
  have hfd : fderiv ℝ (fun w ↦ (2 : ℝ) • chiCurvatureWith σ F x w) y = η x :=
    (evEq_y hy fun w hw ↦ hη x hx w hw).fderiv_eq.trans (η x).hasFDerivAt.fderiv
  have hsymE : ∀ z ∈ U, ∀ w ≠ (0 : Euc n), ∀ a b,
      meanBerwaldCurvature F z w a b = meanBerwaldCurvature F z w b a := fun z hz w hw a b ↦ by
    rw [meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hz hw a b,
      meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hz hw b a, symm2_y hS_cd hz hw a b]
  ext u v; have h1 := fderiv_two_smul_chiCurvatureWith hU hF hσ_cd hσ_pos hx hy u v
  have h2 := fderiv_two_smul_chiCurvatureWith hU hF hσ_cd hσ_pos hx hy v u; rw [hfd] at h1 h2
  have hGsym : geodesicSprayDeriv F (meanBerwaldCurvature F) x y v u =
      geodesicSprayDeriv F (meanBerwaldCurvature F) x y u v := by
    have hevS : (fun p : Euc n × Euc n ↦ meanBerwaldCurvature F p.1 p.2 v u) =ᶠ[𝓝 (x, y)]
        fun p ↦ meanBerwaldCurvature F p.1 p.2 u v :=
      evEq_slit hU hx hy fun z hz w hw ↦ hsymE z hz w hw v u
    exact (fdEv2 hE_diff v u _).symm.trans
      ((DFunLike.congr_fun hevS.fderiv_eq _).trans (fdEv2 hE_diff u v _))
  have hEsym : dynamicalCovDerivBilin F (meanBerwaldCurvature F) x y v u =
      dynamicalCovDerivBilin F (meanBerwaldCurvature F) x y u v := by
    rw [dynamicalCovDerivBilin_apply, dynamicalCovDerivBilin_apply, hGsym,
      hsymE x hx y hy v (nonlinearConn F x y u), hsymE x hx y hy (nonlinearConn F x y v) u]; ring
  rw [hEsym, horizVertMixedSCurvature_skew σ F x y v u, hskew x hx v u] at h2
  rw [zero_apply, zero_apply]; linarith
/-- **Characterization of Covariantly Constant Mean Berwald Curvature:** `∇ E = 0` iff `d_h d_J S`
is basic iff `2 • χ_σ` is the contraction of a basic skew-symmetric 2-form `η` on `U`. -/
theorem dynamicalCovDerivMeanBerwald_tfae (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) :
    List.TFAE [ ∀ x ∈ U, ∀ y ≠ 0, dynamicalCovDerivBilin F (meanBerwaldCurvature F) x y = 0,
        ∀ x ∈ U, ∀ y ≠ 0, fderiv ℝ (horizVertMixedSCurvature σ F x) y = 0,
        ∃ η : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
          (∀ x ∈ U, ∀ u v, η x u v = -η x v u) ∧
          (∀ x ∈ U, ∀ y ≠ 0, (2 : ℝ) • chiCurvatureWith σ F x y = η x y) ] := by
  tfae_have 1 → 2 := fun h1 _ hx _ hy ↦ tfae_mB_12 hU hF hσ_cd hσ_pos h1 hx hy
  tfae_have 2 → 3 := fun h2 ↦ by
    by_cases hn : 2 ≤ n
    · let y₀ : Euc n := eVec ⟨0, by omega⟩
      have hy₀ : y₀ ≠ 0 := fun h ↦ by
        have := congrFun (congrArg WithLp.ofLp h) ⟨0, by omega⟩; simp [y₀, eVec] at this
      have hconn : IsPreconnected ({(0 : Euc n)}ᶜ : Set _) :=
        (isConnected_compl_singleton_of_one_lt_rank (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          exact_mod_cast (by omega : 1 < n)) 0).isPreconnected
      refine ⟨fun x ↦ horizVertMixedSCurvature σ F x y₀,
        fun x _ u v ↦ horizVertMixedSCurvature_skew σ F x y₀ u v, fun x hx y hy ↦ ?_⟩
      have hconst : horizVertMixedSCurvature σ F x y = horizVertMixedSCurvature σ F x y₀ :=
        isOpen_compl_singleton.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hconn
          (fun w hw ↦ (dA_hvm hU hF hσ_cd hσ_pos hx hw).differentiableWithinAt)
          (fun w hw ↦ h2 x hx w hw) hy hy₀
      rw [← horizVertMixedSCurvature_apply_self hU hF hσ_cd hσ_pos hx hy, hconst]
    · refine ⟨0, fun _ _ _ _ ↦ by simp, fun x hx y hy ↦ ?_⟩
      rw [← horizVertMixedSCurvature_apply_self hU hF hσ_cd hσ_pos hx hy]
      ext v; simp only [Pi.zero_apply, zero_apply]
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · exact (hy (Subsingleton.elim y 0)).elim
      · let L := horizVertMixedSCurvature σ F x y
        have h0 : L (eVec 0) (eVec 0) = 0 :=
          (by linarith [horizVertMixedSCurvature_skew σ F x y (eVec 0) (eVec 0)])
        change L y v = 0
        rw [show y = y 0 • eVec 0 by simpa [Fin.sum_univ_one] using eq_sum_eVec y,
          show v = v 0 • eVec 0 by simpa [Fin.sum_univ_one] using eq_sum_eVec v,
          map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, h0, mul_zero, mul_zero]
  tfae_have 3 → 1 := fun ⟨_, hskew, hη⟩ _ hx _ hy ↦ tfae_mB_31 hU hF hσ_cd hσ_pos hskew hη hx hy
  tfae_finish
/-- For positive density `σ` on open `U`, `meanLandsbergCovector σ F` equals `∇(cartanOneForm)`. -/
theorem meanLandsbergCovector_eq_cartanOneForm (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0) :
    meanLandsbergCovector σ F x y =
      dynamicalCovDerivCovector F (fun z w ↦ cartanOneForm (F z) w) x y := by
  have hev : (fun p : Euc n × Euc n ↦ fderiv ℝ (distortionWith σ F p.1) p.2) =ᶠ[𝓝 (x, y)]
      fun p ↦ cartanOneForm (F p.1) p.2 := evEq_slit hU hx hy fun z hz w hw ↦
    (hF.2 z hz).fderiv_distortionWith_eq_cartanOneForm (hσ_pos z hz) hw
  rw [meanLandsbergCovector_def, dynamicalCovDerivCovector_def, dynamicalCovDerivCovector_def]
  simp only [geodesicSprayDeriv_apply, (hF.2 x hx).fderiv_distortionWith_eq_cartanOneForm
    (hσ_pos x hx) hy]
  change fderiv ℝ (fun p : Euc n × Euc n ↦ fderiv ℝ (distortionWith σ F p.1) p.2) (x, y) _ - _ =
    fderiv ℝ (fun p : Euc n × Euc n ↦ cartanOneForm (F p.1) p.2) (x, y) _ - _
  rw [hev.fderiv_eq]
/-- **Cartan--Landsberg Decomposition:** `E_{uv} = (1 / 2) * (I_{v; u} + J_{u · v})`. -/
theorem meanBerwaldCurvature_eq_half_cartan_landsberg (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hx : x ∈ U) (hy : y ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) : meanBerwaldCurvature F x y u v = (1 / 2 : ℝ) *
      (berwaldHorizCovDerivCartan F x y u v + fderiv ℝ (meanLandsbergCovector σ F x) y v u) := by
  have hS := oSlit hU
  let h : Euc n → Euc n → ℝ := fun z w ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F z) w).det
  have hh_cd : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ h p.1 p.2) (Slit U) := cd_halfLogDet hU hF
  have hI_cd := cd_cartanOneForm hU hF; have hG_cd := cd_spray hU hF
  have hN_cd := cd_conn hU hF; have hhx_cd := cdFx hS hh_cd
  have hstep1 : ∀ w ≠ (0 : Euc n), fderiv ℝ (sprayDiv F x) w u =
      meanLandsbergCovector σ F x w u + horizFDeriv F h x w u := fun w hw ↦ by
    have hevS : sprayDiv F x =ᶠ[𝓝 w] fun w' ↦
        fderiv ℝ (fun z ↦ h z w') x w' - cartanOneForm (F x) w' ((2 : ℝ) • sprayCoeff F x w') :=
      evEq_y hw fun w' hw' ↦ by
        have h1 := sCurvatureWith_eq_sprayDiv_sub (σ := fun _ ↦ (1 : ℝ)) hU hF contDiffOn_const
          (fun _ _ ↦ zero_lt_one) hx hw'
        rw [show (fun _ : Euc n ↦ Real.log (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ Real.log_one,
          fderiv_const_apply, zero_apply, sub_zero] at h1
        have hev_d : uncurry (distortionWith (fun _ ↦ 1) F) =ᶠ[𝓝 (x, w')]
            fun p : Euc n × Euc n ↦ h p.1 p.2 := evEq_slit hU hx hw' fun z hz v' hv' ↦ by
          change distortionWith (fun _ ↦ 1) F z v' = h z v'
          rw [(hF.2 z hz).distortionWith_eq_sub (σ :=
            fun _ ↦ 1) zero_lt_one hv', Real.log_one, sub_zero]
        rw [← h1, sCurvatureWith_apply, hev_d.fderiv_eq, fdSplit (dAp hU hh_cd hx hw')]; dsimp only
        rw [neg_smul, map_neg]; simp only [sub_eq_add_neg]; rfl
    have hhx_d := dAy hhx_cd hx hw; have hI_d := dAy hI_cd hx hw; have hG_d := dAy hG_cd hx hw
    rw [hevS.fderiv_eq, fderiv_fun_sub (hhx_d.clm_apply dId)
        (hI_d.clm_apply (hG_d.fun_const_smul (2 : ℝ))), sub_apply, fdApp hhx_d dId u,
      fderiv_fun_id, id_apply, fdApp hI_d (hG_d.fun_const_smul (2 : ℝ)) u,
      show fderiv ℝ (fun w' ↦ (2 : ℝ) • sprayCoeff F x w') w u = (2 : ℝ) • nonlinearConn F x w u
        from by rw [(hG_d.hasFDerivAt.fun_const_smul (2 : ℝ)).fderiv]; rfl,
      map_smul, smul_eq_mul, ← fdEv hhx_d w u, fdMix hS (hh_cd.of_le (by simp)) ⟨hx, hw⟩ w u,
      show fderiv ℝ (fun w' ↦ cartanOneForm (F (x, w').1) (x, w').2) w u ((2 : ℝ) •
        sprayCoeff F (x, w).1 (x, w).2) = fderiv ℝ (cartanOneForm (F x)) w
          ((2 : ℝ) • sprayCoeff F x w) u from symm2_y hh_cd hx hw u ((2 : ℝ) • sprayCoeff F x w),
      meanLandsbergCovector_eq_cartanOneForm hU hF hσ_pos hx hw, dynamicalCovDerivCovector_apply,
      geodesicSprayDeriv_apply]
    change _ = fderiv ℝ (fun p : Euc n × Euc n ↦ cartanOneForm (F p.1) p.2) (x, w)
      (w, -(2 : ℝ) • sprayCoeff F x w) u - _ + _
    rw [fdSplit (dAp hU hI_cd hx hw), add_apply, neg_smul, map_neg, neg_apply, horizFDeriv_apply]
    dsimp only; rw [← fdEv (dAx hU hI_cd hx hw) u w]
    change _ + fderiv ℝ (fun z ↦ cartanOneForm (F z) w u) x w - _ =
      _ - _ - _ + (_ - cartanOneForm (F x) w (nonlinearConn F x w u)); ring
  have hJ_d : DifferentiableAt ℝ (meanLandsbergCovector σ F x) y :=
    ((((dAy (cdFx hS hI_cd) hx hy).clm_apply dId).add ((dAy (cdFy hS hI_cd) hx hy).clm_apply
        ((dAy hG_cd hx hy).fun_const_smul (-(2 : ℝ))))).sub
      ((dAy hI_cd hx hy).clm_comp (dAy hN_cd hx hy))).congr_of_eventuallyEq (evEq_y hy fun w hw ↦ by
        rw [meanLandsbergCovector_eq_cartanOneForm hU hF hσ_pos hx hw,
          dynamicalCovDerivCovector_def]; dsimp only; rw [geodesicSprayDeriv_apply]
        change fderiv ℝ (fun p : Euc n × Euc n ↦ cartanOneForm (F p.1) p.2) (x, w)
          (w, -(2 : ℝ) • sprayCoeff F x w) - _ = _
        rw [fdSplit (dAp hU hI_cd hx hw)]; rfl)
  have hI_d : DifferentiableAt ℝ (fun w ↦ cartanOneForm (F x) w) y := dAy hI_cd hx hy
  have hNu_d : DifferentiableAt ℝ (fun w ↦ nonlinearConn F x w u) y := dAE (dAy hN_cd hx hy) u
  have hdh_d1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ (fun z ↦ h z w) x u) y :=
    dAE (dAy hhx_cd hx hy) u
  have hdh_val : fderiv ℝ (fun w ↦ horizFDeriv F h x w u) y v =
      berwaldHorizCovDerivCartan F x y u v := by
    have hI_sym : fderiv ℝ (cartanOneForm (F x)) y v (nonlinearConn F x y u) =
        fderiv ℝ (fun w ↦ cartanOneForm (F x) w v) y (nonlinearConn F x y u) := by
      rw [fdEv hI_d v]; exact symm2_y hh_cd hx hy v (nonlinearConn F x y u)
    rw [show (fun w ↦ horizFDeriv F h x w u) = fun w ↦
      fderiv ℝ (fun z ↦ h z w) x u - cartanOneForm (F x) w (nonlinearConn F x w u) from
        funext fun w ↦ by rw [horizFDeriv_apply]; rfl,
      fderiv_fun_sub hdh_d1 (hI_d.clm_apply hNu_d), sub_apply,
      fdMix hS (hh_cd.of_le (by simp)) ⟨hx, hy⟩ u v, fdApp hI_d hNu_d v,
      fdEv (dAy hN_cd hx hy) u v, ← berwaldConn_apply, hF.berwaldConn_symm hU hx hy v u, hI_sym,
      berwaldHorizCovDerivCartan_apply]
    change fderiv ℝ (fun z ↦ cartanOneForm (F z) y v) x u - _ = _; ring
  have hS_cd := cd_sprayDiv hU hF
  have hev_step : (fun w ↦ fderiv ℝ (sprayDiv F x) w u) =ᶠ[𝓝 y]
      fun w ↦ meanLandsbergCovector σ F x w u + horizFDeriv F h x w u := evEq_y hy hstep1
  have hdh_du : DifferentiableAt ℝ (fun w ↦ horizFDeriv F h x w u) y :=
    hdh_d1.sub (hI_d.clm_apply hNu_d)
  rw [meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hx hy u v, symm2_y hS_cd hx hy u v,
    ← fdEv (dAy (cdFy hS hS_cd) hx hy) u v, hev_step.fderiv_eq,
    fderiv_fun_add (dAE hJ_d u) hdh_du, add_apply, fdEv hJ_d u v, hdh_val, add_comm]
end
end DynamicalCovariantCalculus

/-! ### 4. Manifold-Level $\chi$-Curvature and Witnesses -/
section ManifoldChiCurvature
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
section
variable (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
/-- Manifold-level Shen $\chi$-curvature of a Finsler structure `F` via `chartFinsler`. -/
@[expose] noncomputable def manifoldChiCurvature (x : M) (y : TangentSpace (𝓡 n) x) :
    TangentSpace (𝓡 n) x →L[ℝ] ℝ := (chiCurvature (chartFinsler n F x) (extChartAt (𝓡 n) x x)
    (tangentSpaceCastModel (𝓡 n) x y)).comp (tangentSpaceCastModel (𝓡 n) x).toContinuousLinearMap
theorem manifoldChiCurvature_def (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldChiCurvature n F x y = (chiCurvature (chartFinsler n F x) (extChartAt (𝓡 n) x x)
      (tangentSpaceCastModel (𝓡 n) x y)).comp
      (tangentSpaceCastModel (𝓡 n) x).toContinuousLinearMap := rfl
@[simp, grind =] theorem manifoldChiCurvature_apply (x : M) (y w : TangentSpace (𝓡 n) x) :
    manifoldChiCurvature n F x y w = chiCurvature (chartFinsler n F x) (extChartAt (𝓡 n) x x)
      (tangentSpaceCastModel (𝓡 n) x y) (tangentSpaceCastModel (𝓡 n) x w) := rfl
/-- A Finsler structure `F` has vanishing $\chi$-curvature if `manifoldChiCurvature = 0` on
nonzero tangent vectors. -/
@[expose] def HasVanishingChiCurvature : Prop :=
  ∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 → manifoldChiCurvature n F x y = 0
theorem hasVanishingChiCurvature_def : HasVanishingChiCurvature n F =
    (∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 → manifoldChiCurvature n F x y = 0) := rfl
end
end ManifoldChiCurvature
@[simp, grind =] theorem hasVanishingChiCurvature_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} :
    HasVanishingChiCurvature n F ↔
      ∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 → manifoldChiCurvature n F x y = 0 := Iff.rfl
section Witnesses
private lemma chi_of_sCurv0 {n : ℕ} {σ : Euc n → ℝ} {F : Euc n → Euc n → ℝ} (x y : Euc n)
    (hS0 : sCurvatureWith σ F = fun _ _ ↦ 0) : chiCurvatureWith σ F x y = 0 := by
  ext w; rw [chiCurvatureWith_apply, hS0, geodesicSprayDeriv_apply]
  simp only [fderiv_const_apply,
    show uncurry (fun (_ _ : Euc n) ↦ (0 : Euc n →L[ℝ] ℝ)) = fun _ ↦ 0 from rfl,
    zero_apply, sub_self, mul_zero]
/-- Euclidean metric has `chiCurvatureWith (fun _ ↦ 1) = 0`. -/
theorem chiCurvatureWith_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    chiCurvatureWith (fun _ ↦ (1 : ℝ)) (fun (_ w : EuclideanSpace ℝ (Fin n)) ↦ ‖w‖) x y = 0 :=
  chi_of_sCurv0 x y (funext fun z ↦ funext fun w ↦ sCurvatureWith_euclidean z w)
/-- Euclidean metric has Busemann--Hausdorff `chiCurvature = 0`. -/
theorem chiCurvature_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    chiCurvature (fun (_ w : EuclideanSpace ℝ (Fin n)) ↦ ‖w‖) x y = 0 := by
  rw [chiCurvature_def, show (fun _ : Euc n ↦ busemannHausdorffSigma (fun w : Euc n ↦ ‖w‖)) =
    fun _ ↦ (1 : ℝ) from funext fun _ ↦ busemannHausdorffSigma_norm]
  exact chiCurvatureWith_euclidean x y
/-- The Euclidean Finsler structure has vanishing manifold $\chi$-curvature. -/
theorem hasVanishingChiCurvature_euclideanFinsler {n : ℕ} : HasVanishingChiCurvature n
    (euclideanFinsler (fun (_ w : EuclideanSpace ℝ (Fin n)) ↦ ‖w‖)) := fun x y _ ↦ by
  have hchart : chartFinsler n (euclideanFinsler (fun (_ w : Euc n) ↦ ‖w‖)) x = fun _ w ↦ ‖w‖ := by
    ext u v; rw [chartFinsler_apply, euclideanFinsler_apply, NormedSpace.fromTangentSpace_apply]
    have htriv := (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x).symm_apply_apply_mk
      (mem_univ u) v
    rw [trivializationAt_model_space_apply] at htriv; exact congrArg norm htriv
  ext w; rw [manifoldChiCurvature_apply, hchart, chiCurvature_euclidean, zero_apply, zero_apply]
private noncomputable abbrev rF (z w : Euc 2) : ℝ := ‖w‖ + z 0 * w 0
private abbrev rU : Set (Euc 2) := {z : Euc 2 | |z 0| < (1 / 2 : ℝ)}
private lemma rU_open : IsOpen rU :=
  isOpen_lt (continuous_abs.comp (projK (0 : Fin 2)).continuous) continuous_const
private lemma rEq (z : Euc 2) : rF z =
    randersNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (z 0 • eVec 0) := by
  ext w; rw [randersNorm_apply, riemannianNorm_one, real_inner_smul_left]
  simp [rF, eVec, EuclideanSpace.inner_single_left]
private lemma rCov (z : Euc 2) :
    covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (z 0 • eVec 0) = z 0 ^ 2 := by
  rw [covectorNormSq_one, norm_smul, Real.norm_eq_abs,
    show ‖(eVec (0 : Fin 2) : Euc 2)‖ = 1 by simp [eVec, PiLp.norm_single], mul_one, sq_abs]
private lemma rSmooth : IsSmoothFinslerMetricOn rF rU := by
  have hmul : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 ↦ p.1 0 * p.2 0) :=
    ((projK (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).contDiff.mul
      ((projK (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).contDiff
  refine ⟨(contDiffOn_snd.norm ℝ fun (p : Euc 2 × Euc 2) (hp : p ∈ Slit rU) ↦ hp.2).add
    hmul.contDiffOn, fun z hz ↦ ?_⟩
  rw [rEq]; refine isMinkowskiNorm_randersNorm Matrix.PosDef.one ?_
  rw [rCov]; have habs : |z 0| < 1 / 2 := hz; nlinarith [sq_abs (z 0), abs_nonneg (z 0)]
private lemma rBH_cd : ContDiffOn ℝ 2 (fun z : Euc 2 ↦ busemannHausdorffSigma (rF z)) rU := by
  let g : Euc 2 → ℝ := fun z ↦ 1 - z 0 ^ 2
  have hg_pos : ∀ z ∈ rU, 0 < g z := fun z hz ↦ by
    have habs : |z 0| < 1 / 2 := hz
    change 0 < 1 - z 0 ^ 2; nlinarith [sq_abs (z 0), abs_nonneg (z 0)]
  have hg_cd : ContDiffOn ℝ 2 g rU :=
    contDiffOn_const.sub (((projK (0 : Fin 2)).contDiff.contDiffOn).pow 2)
  refine (hg_cd.mul (hg_cd.sqrt fun z hz ↦ (hg_pos z hz).ne')).congr fun z hz ↦ ?_
  have hlt : covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (z 0 • eVec 0) < 1 := by
    rw [rCov]; linarith [hg_pos z hz]
  rw [rEq, busemannHausdorffSigma_randersNorm le_rfl Matrix.PosDef.one hlt, rCov, Matrix.det_one,
    Real.sqrt_one, mul_one, show ((2 : ℕ) + 1 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num,
    Real.rpow_add (hg_pos z hz), Real.rpow_one, ← Real.sqrt_eq_rpow]
private lemma rSpray {z w : Euc 2} (hz : z ∈ rU) (hw : w ≠ 0) :
    sprayCoeff rF z w = (w 0 ^ 2 / (2 * rF z w)) • w := by
  have hFz := rSmooth.2 z hz; have hFp : 0 < rF z w := hFz.pos_of_ne_zero hw
  have hFy : ∀ a, HasFDerivAt (rF a) ((‖w‖⁻¹ • innerSL ℝ w) + a 0 • projK 0) w := fun a ↦
    (TauCeti.hasFDerivAt_norm_of_ne hw).add ((projK (0 : Fin 2)).hasFDerivAt.const_mul (a 0))
  have hFx : HasFDerivAt (fun a : Euc 2 ↦ rF a w) (w 0 • projK 0) z :=
    ((hasFDerivAt_const ‖w‖ z).add (((projK (0 : Fin 2)).hasFDerivAt (x := z)).mul_const (w 0))
      ).congr_fderiv (by ext u; simp [projK, smul_eq_mul])
  have hvel : ∀ a, velDerivHalfSq rF a w =
      rF a w • ((‖w‖⁻¹ • innerSL ℝ w) + a 0 • projK 0) := fun a ↦ by
    rw [show velDerivHalfSq rF a w = _ from (((hFy a).pow 2).const_mul (1 / 2 : ℝ)).fderiv]
    ext u; simp only [smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring
  have hrhs : ∀ u, sprayRHS rF z w u = w 0 ^ 2 * (‖w‖⁻¹ * ⟪w, u⟫ + z 0 * u 0) := fun u ↦ by
    rw [sprayRHS_apply, posDerivHalfSq_apply]
    have hV : HasFDerivAt (fun a ↦ velDerivHalfSq rF a w) ((w 0 • projK 0).smulRight
        ((‖w‖⁻¹ • innerSL ℝ w) + z 0 • projK 0) + rF z w • ((projK 0).smulRight (projK 0))) z :=
      ((hFx.smul ((hasFDerivAt_const (‖w‖⁻¹ • innerSL ℝ w) z).add
        ((projK (0 : Fin 2)).hasFDerivAt.smul_const (projK 0)))).congr_fderiv
          (by ext a b; simp [projK, smul_eq_mul]; ring)).congr_of_eventuallyEq
            (evEq_x rU_open hz fun a _ ↦ hvel a)
    have hP : HasFDerivAt (fun a ↦ halfSq (rF a) w) ((rF z w * w 0) • projK 0) z :=
      ((hFx.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv (by ext a; simp only [smul_apply,
        smul_eq_mul, nsmul_eq_mul, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
    rw [hV.fderiv, hP.fderiv]
    simp only [add_apply, smul_apply, smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    change w 0 * w 0 * (‖w‖⁻¹ * ⟪w, u⟫ + z 0 * u 0) + rF z w * (w 0 * u 0) - rF z w * w 0 * u 0 = _
    ring
  set d := (2 : ℝ) • sprayCoeff rF z w - (w 0 ^ 2 / rF z w) • w
  have hd0 : d = 0 := by
    by_contra hne; have hpos := hFz.fundamentalTensor_pos hw hne
    have h0 : ∀ u, fundamentalTensor (rF z) w
        ((2 : ℝ) • sprayCoeff rF z w - (w 0 ^ 2 / rF z w) • w) u = 0 := fun u ↦ by
      rw [map_sub, sub_apply, fundamentalTensor_two_smul_sprayCoeff hFz hw u, map_smul, smul_apply,
        smul_eq_mul, hFz.fundamentalTensor_apply_self_left hw, hrhs u]
      change w 0 ^ 2 * (‖w‖⁻¹ * ⟪w, u⟫ + z 0 * u 0) - w 0 ^ 2 / rF z w * velDerivHalfSq rF z w u = 0
      rw [hvel z]; simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]
      change w 0 ^ 2 * (‖w‖⁻¹ * ⟪w, u⟫ + z 0 * u 0) -
        w 0 ^ 2 / rF z w * (rF z w * (‖w‖⁻¹ * ⟪w, u⟫ + z 0 * u 0)) = 0
      rw [← mul_assoc, div_mul_cancel₀ _ hFp.ne', sub_self]
    linarith [h0 d]
  have h2 := sub_eq_zero.mp hd0
  calc sprayCoeff rF z w = (1 / 2 : ℝ) • ((2 : ℝ) • sprayCoeff rF z w) := by
        rw [smul_smul]; norm_num
    _ = (w 0 ^ 2 / (2 * rF z w)) • w := by rw [h2, smul_smul]; congr 1; field_simp [hFp.ne']
private lemma rSDiv {z w : Euc 2} (hz : z ∈ rU) (hw : w ≠ 0) :
    sprayDiv rF z w = (3 / 2 : ℝ) * (w 0 ^ 2 / rF z w) := by
  let P : Euc 2 → ℝ := fun v ↦ v 0 ^ 2 * (2 * rF z v)⁻¹
  have hFp : 0 < rF z w := (rSmooth.2 z hz).pos_of_ne_zero hw
  have hP_d : DifferentiableAt ℝ P w := (((projK (0 : Fin 2)).hasFDerivAt.pow 2).mul
    ((hasDerivAt_inv (mul_ne_zero two_ne_zero hFp.ne')).comp_hasFDerivAt w
      (((TauCeti.hasFDerivAt_norm_of_ne hw).add
        ((projK (0 : Fin 2)).hasFDerivAt.const_mul (z 0))).const_mul 2))).differentiableAt
  have hP_hom : LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : Euc 2)}ᶜ : Set _) P := fun v hv t ht ↦ by
    simp only [P, Real.rpow_one, smul_eq_mul, PiLp.smul_apply]; rw [(rSmooth.2 z hz).smul_pos ht v]
    field_simp [ht.ne', ((rSmooth.2 z hz).pos_of_ne_zero hv).ne']
  have hev : sprayCoeff rF z =ᶠ[𝓝 w] fun v ↦ P v • v := evEq_y hw fun v hv ↦ by
    rw [rSpray hz hv]; simp only [P, div_eq_mul_inv]
  rw [sprayDiv_apply, nonlinearConn_def, hev.fderiv_eq,
    show fderiv ℝ (fun v ↦ P v • v) w = _ from (hP_d.hasFDerivAt.smul (hasFDerivAt_id w)).fderiv]
  simp only [add_apply, smulRight_apply, smul_apply, id_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, eVec_apply, ↓reduceIte, mul_one, id_eq, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have heul : ∑ m : Fin 2, fderiv ℝ P w (eVec m) * w m = P w := by
    have h1 : fderiv ℝ P w w = ∑ m : Fin 2, fderiv ℝ P w (eVec m) * w m := by
      nth_rw 2 [eq_sum_eVec w]; simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [← h1, eulerSelf hP_hom hw hP_d, one_smul]
  rw [show (∑ x : Fin 2, fderiv ℝ P w (EuclideanSpace.single x 1) * w x) = P w from heul]
  simp only [P, div_eq_mul_inv, mul_inv]; push_cast; ring
/-- Sharpness witness: on `U = {x : ℝ² | |x 0| < 1 / 2}`, the smooth 2D Randers metric
`F(x, y) = ‖y‖ +
  x 0 * y 0` has non-vanishing Busemann--Hausdorff `chiCurvature` at `(0, !₂[1, 1])`. -/
theorem exists_chiCurvature_ne_zero : ∃ (U : Set (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)),
    IsOpen U ∧ IsSmoothFinslerMetricOn F U ∧ x ∈ U ∧ y ≠ 0 ∧ chiCurvature F x y ≠ 0 := by
  let e₀ : Euc 2 := eVec 0; let y₀ : Euc 2 := !₂[(1 : ℝ), 1]
  have h0U : (0 : Euc 2) ∈ rU := by change |(0 : Euc 2) 0| < 1 / 2; norm_num
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ by have := congrFun (congrArg WithLp.ofLp h) 0; simp [y₀] at this
  refine ⟨rU, rF, 0, y₀, rU_open, rSmooth, h0U, hy₀_ne, fun hzero ↦ ?_⟩
  have hchi1 : chiCurvatureWith (fun _ ↦ 1) rF 0 y₀ e₀ = 0 := by
    rw [← chiCurvatureWith_eq_chiCurvatureWith_one rU_open rSmooth rBH_cd
      (fun z hz ↦ (rSmooth.2 z hz).busemannHausdorffSigma_pos) h0U hy₀_ne]
    exact DFunLike.congr_fun hzero e₀
  rw [chi_eq_sDiv rU_open rSmooth contDiffOn_const (fun _ _ ↦ zero_lt_one) h0U hy₀_ne,
    smul_apply, sub_apply, smul_eq_mul] at hchi1
  have hS_cd := cd_sprayDiv rU_open rSmooth; have hDS_cd := cdFy (oSlit rU_open) hS_cd
  have hvert : fderiv ℝ (fun w ↦ fderiv ℝ (sprayDiv rF 0) w) y₀ (-(2 : ℝ) • sprayCoeff rF 0 y₀)
      e₀ = 0 := by
    rw [rSpray h0U hy₀_ne, smul_smul, map_smul, smul_apply,
      eulerSelf (posHom_dS rU_open rSmooth h0U) hy₀_ne (dAy hDS_cd h0U hy₀_ne), zero_smul,
      zero_apply, smul_zero]
  have hDz_S : ∀ w ≠ (0 : Euc 2), ∀ v : Euc 2,
      fderiv ℝ (fun z ↦ sprayDiv rF z w) 0 v = -(3 / 2 : ℝ) * (w 0 ^ 3 / ‖w‖ ^ 2) * v 0 :=
    fun w hw v ↦ by
      have hev : (fun z ↦ sprayDiv rF z w) =ᶠ[𝓝 (0 : Euc 2)]
          fun z ↦ (3 / 2 : ℝ) * (w 0 ^ 2 * (rF z w)⁻¹) := evEq_x rU_open h0U fun z hz ↦ by
        rw [rSDiv hz hw]; simp only [div_eq_mul_inv]
      have hlin : HasFDerivAt (fun z : Euc 2 ↦ rF z w) (w 0 • projK 0) 0 :=
        ((hasFDerivAt_const ‖w‖ 0).add (((projK (0 : Fin 2)).hasFDerivAt (x := 0)).mul_const (w 0))
          ).congr_fderiv (by ext u; simp [projK, smul_eq_mul])
      have h0w : rF 0 w = ‖w‖ := by simp [rF]
      have hinv := (hasDerivAt_inv (by rw [h0w]; exact norm_ne_zero_iff.mpr hw)).comp_hasFDerivAt 0
        hlin
      rw [hev.fderiv_eq, show fderiv ℝ (fun z ↦ (3 / 2 : ℝ) * (w 0 ^ 2 * (rF z w)⁻¹)) 0 = _ from
        ((hinv.const_mul (w 0 ^ 2)).const_mul (3 / 2 : ℝ)).fderiv]
      simp only [smul_apply, smul_eq_mul, h0w]
      change (3 / 2 : ℝ) * (w 0 ^ 2 * (-(‖w‖ ^ 2)⁻¹ * (w 0 * v 0))) = _; ring
  have hy0_0 : y₀ 0 = 1 := by simp [y₀]
  have he0_0 : e₀ 0 = 1 := by simp [e₀]
  have hy0_nsq : ‖y₀‖ ^ 2 = 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [y₀]
  have hy0_inner : ⟪y₀, e₀⟫ = 1 := by simp [e₀, eVec, EuclideanSpace.inner_single_right, y₀]
  have hterm2 : fderiv ℝ (fun z ↦ sprayDiv rF z y₀) 0 e₀ = -(3 / 4 : ℝ) := by
    rw [hDz_S y₀ hy₀_ne e₀, hy0_0, he0_0, hy0_nsq]; norm_num
  have hterm1 : fderiv ℝ (fun z ↦ fderiv ℝ (sprayDiv rF z) y₀) 0 y₀ e₀ = -(3 / 2 : ℝ) := by
    rw [← fdEv (dAx rU_open hDS_cd h0U hy₀_ne) e₀ y₀,
      ← fdMix (oSlit rU_open) (hS_cd.of_le (by simp)) ⟨h0U, hy₀_ne⟩ y₀ e₀]
    have hev : (fun w ↦ fderiv ℝ (fun z ↦ sprayDiv rF z w) 0 y₀) =ᶠ[𝓝 y₀]
        fun w ↦ -(3 / 2 : ℝ) * (w 0 ^ 3 * (‖w‖ ^ 2)⁻¹) := evEq_y hy₀_ne fun w hw ↦ by
      rw [hDz_S w hw y₀, hy0_0, mul_one, div_eq_mul_inv (w 0 ^ 3)]
    have hnum : HasFDerivAt (fun w : Euc 2 ↦ w 0 ^ 3) ((3 * y₀ 0 ^ 2) • projK 0) y₀ :=
      ((projK (0 : Fin 2)).hasFDerivAt.pow 3).congr_fderiv (by ext u; simp [projK, nsmul_eq_mul])
    have hden : HasFDerivAt (fun w : Euc 2 ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ y₀) y₀ :=
      (((hasFDerivAt_id y₀).inner ℝ (hasFDerivAt_id y₀)).congr_fderiv (by
        ext u; simp [real_inner_comm, two_mul])).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ (real_inner_self_eq_norm_sq w).symm)
    have hinv := (hasDerivAt_inv (by rw [hy0_nsq]; norm_num : ‖y₀‖ ^ 2 ≠
      0)).comp_hasFDerivAt y₀ hden
    rw [hev.fderiv_eq, show fderiv ℝ (fun w ↦ -(3 / 2 : ℝ) * (w 0 ^ 3 * (‖w‖ ^ 2)⁻¹)) y₀ = _ from
      ((hnum.mul hinv).const_mul (-(3 / 2 : ℝ))).fderiv]
    simp only [smul_apply, add_apply, innerSL_apply_apply, Function.comp_apply, smul_eq_mul,
      hy0_0, hy0_nsq, hy0_inner]
    change -(3 / 2 : ℝ) * (1 ^ 3 * (-(2 ^ 2)⁻¹ * (2 * 1)) + 2⁻¹ * (3 * 1 ^ 2 * e₀ 0)) = _
    rw [he0_0]; norm_num
  change (1 / 2 : ℝ) * (fderiv ℝ (fun p : Euc 2 × Euc 2 ↦ fderiv ℝ (sprayDiv rF p.1) p.2)
    (0, y₀) (y₀, -(2 : ℝ) • sprayCoeff rF 0 y₀) e₀ - fderiv ℝ (fun z ↦ sprayDiv rF z y₀) 0 e₀) = 0
    at hchi1
  rw [fdSplit (dAp rU_open hDS_cd h0U hy₀_ne), add_apply, hvert, add_zero, hterm1, hterm2] at hchi1
  norm_num at hchi1
/-- Totalized-value guard witness: when `σ ≡ 0`, `chiCurvatureWith (fun _ ↦ 0) F x y = 0`. -/
theorem chiCurvatureWith_zero_sigma {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : chiCurvatureWith (fun _ ↦ (0 : ℝ)) F x y = 0 :=
  chi_of_sCurv0 x y (by
    ext z w; rw [sCurvatureWith_apply, show uncurry (distortionWith (fun _ ↦ (0 : ℝ)) F) =
      fun _ ↦ 0 from funext fun p ↦ distortionWith_zero_sigma F p.1 p.2, fderiv_const_apply]; rfl)
end Witnesses
end FinslerGeometry
