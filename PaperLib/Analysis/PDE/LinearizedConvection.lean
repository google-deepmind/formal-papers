module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.IncompressibleFluid

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Linearized Convection, Space-Time Commutation, and Pressure-Poisson Identities

General $d$-dimensional linearized Navier–Stokes convection calculus, space-time Schwarz
commutation, and divergence-diffusion / pressure-Poisson compatibility identities on
`EuclideanSpace ℝ (Fin d)` built directly on `PaperLib.Analysis.PDE.Biharmonic` (`partialDeriv`,
`spatialGrad`, `spatialDiv`, `gradMatrix`, `spatialDiv_spatialGrad`, `spatialDiv_laplacian`) and
`PaperLib.Analysis.PDE.IncompressibleFluid` (`pointwiseDiv`, `directionalConvection`,
`IsClassicalDivergenceFreeOn`).

## Main declarations

* Bridges & regularity: `TauCeti.PDE.spatialDiv_eq_pointwiseDiv`,
  `TauCeti.PDE.IsClassicalDivergenceFreeOn.spatialDiv_eq_zero`,
  `TauCeti.PDE.IsClassicalDivergenceFreeOn.spatialDiv_eventuallyEq_zero`,
  `TauCeti.PDE.spatialDiv_zero`, `TauCeti.PDE.spatialDiv_const`,
  `TauCeti.PDE.spatialDiv_congr_nhds`, `TauCeti.PDE.spatialDiv_neg`, `TauCeti.PDE.spatialDiv_add`,
  `TauCeti.PDE.spatialDiv_sub`, `TauCeti.PDE.spatialDiv_const_smul`,
  `TauCeti.PDE.spatialGrad_const`, `TauCeti.PDE.spatialGrad_congr_nhds`,
  `TauCeti.PDE.contDiffAt_spatialGrad`, `TauCeti.PDE.differentiableAt_spatialGrad_of_contDiffAt`,
  `TauCeti.PDE.differentiableAt_laplacian_of_contDiffAt`,
  `TauCeti.PDE.directionalConvection_coord_apply`,
  `TauCeti.PDE.differentiableAt_directionalConvection`.
* Space-time commutation: `TauCeti.PDE.timeDerivVec`, `TauCeti.PDE.timeDerivVec_coord_apply`,
  `TauCeti.PDE.timeDerivVec_eq_zero_of_eq_zero_nhds`,
  `TauCeti.PDE.timeDerivVec_eq_zero_of_eq_zero_Ioi`,
  `TauCeti.PDE.differentiableAt_timeDerivVec_space`, `TauCeti.PDE.partialDeriv_deriv_time_comm`,
  `TauCeti.PDE.spatialDiv_timeDerivVec_eq_deriv_spatialDiv`.
* Linearized convection & cross-gradient: `TauCeti.PDE.linearizedConvection`,
  `TauCeti.PDE.crossGradSum`, `TauCeti.PDE.crossGradSum_eq_trace_gradMatrix_mul`,
  `TauCeti.PDE.spatialDiv_directionalConvection_eq_sum`,
  `TauCeti.PDE.spatialDiv_directionalConvection_eq`,
  `TauCeti.PDE.spatialDiv_linearizedConvection_eq`,
  `TauCeti.PDE.spatialDiv_linearizedConvection_eq_two_mul_crossGradSum`,
  `TauCeti.PDE.spatialDiv_linearizedConvection_eq_two_mul_crossGradSum_of_solenoidal`.
* Pressure-Poisson & divergence-diffusion:
  `TauCeti.PDE.deriv_spatialDiv_add_spatialDiv_linearizedConvection_viscous`,
  `TauCeti.PDE.deriv_spatialDiv_add_spatialDiv_linearizedConvection`,
  `TauCeti.PDE.laplacian_eq_neg_spatialDiv_linearizedConvection`,
  `TauCeti.PDE.laplacian_eq_neg_two_mul_crossGradSum`,
  `TauCeti.PDE.laplacian_eq_neg_two_mul_crossGradSum_on`,
  `TauCeti.PDE.deriv_spatialDiv_eq_mul_laplacian_spatialDiv`,
  `TauCeti.PDE.deriv_spatialDiv_eq_inv_mul_laplacian_spatialDiv`.
* Witnesses: `TauCeti.PDE.couetteShear3D`, `TauCeti.PDE.couettePerturbation3D`,
  `TauCeti.PDE.couettePressure3D`, `TauCeti.PDE.crossGradSum_couetteShear3D_couettePerturbation3D`,
  `TauCeti.PDE.spatialDiv_linearizedConvection_couette3D`,
  `TauCeti.PDE.couette3D_linearizedMomentum_and_pressurePoisson`,
  `TauCeti.PDE.nonSolenoidalWitnessU3D`, `TauCeti.PDE.nonSolenoidalWitnessV3D`,
  `TauCeti.PDE.spatialDiv_directionalConvection_ne_crossGradSum_witness`,
  `TauCeti.PDE.spatialDiv_linearizedConvection_ne_two_mul_crossGradSum_witness`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian PaperLib.Analysis.PDE Set TopologicalSpace
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Operator Bridges, Linearity, and Regularity -/

section OperatorBridges

variable {d : ℕ} {u v U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
  {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- At a Fréchet differentiability point `x`, `spatialDiv u x` equals the coordinate-free trace
divergence `pointwiseDiv u x`. -/
theorem spatialDiv_eq_pointwiseDiv (hu : DifferentiableAt ℝ u x) :
    spatialDiv u x = pointwiseDiv u x := by
  rw [pointwiseDiv_apply, spatialDiv_eq_trace_fderiv hu]

/-- On an open set `Ω`, a classically divergence-free field has vanishing `spatialDiv` on `Ω`. -/
theorem IsClassicalDivergenceFreeOn.spatialDiv_eq_zero (hΩ : IsOpen Ω)
    (hu : IsClassicalDivergenceFreeOn Ω u) (hx : x ∈ Ω) : spatialDiv u x = 0 := by
  rw [spatialDiv_eq_pointwiseDiv (hu.differentiableOn.differentiableAt (hΩ.mem_nhds hx)),
    hu.pointwiseDiv_eq_zero hx]

/-- On an open set `Ω`, a classically divergence-free field satisfies `spatialDiv u =ᶠ[𝓝 x] 0`. -/
theorem IsClassicalDivergenceFreeOn.spatialDiv_eventuallyEq_zero (hΩ : IsOpen Ω)
    (hu : IsClassicalDivergenceFreeOn Ω u) (hx : x ∈ Ω) : spatialDiv u =ᶠ[𝓝 x] 0 := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact hu.spatialDiv_eq_zero hΩ hy

/-- The zero vector field has vanishing spatial divergence everywhere. -/
theorem spatialDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [spatialDiv_apply]

/-- Every constant vector field has vanishing spatial divergence everywhere. -/
theorem spatialDiv_const (c x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  simp [spatialDiv_apply]

/-- Spatial divergence depends only on the germ of the vector field at `x`. -/
theorem spatialDiv_congr_nhds (h : u =ᶠ[𝓝 x] v) : spatialDiv u x = spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ partialDeriv_congr_nhds i ?_
  filter_upwards [h] with y hy; exact congrArg (fun w ↦ w i) hy

/-- Negation pulls out of `spatialDiv` unconditionally. -/
theorem spatialDiv_neg (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : spatialDiv (fun y ↦ -u y) x = -spatialDiv u x := by
  rw [spatialDiv_apply, spatialDiv_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa only [PiLp.neg_apply] using partialDeriv_neg i (fun y ↦ u y i) x

/-- Additivity of `spatialDiv` at a common differentiability point. -/
theorem spatialDiv_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ u y + v y) x = spatialDiv u x + spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv
  simpa only [PiLp.add_apply] using partialDeriv_add i hui hvi

/-- Subtractivity of `spatialDiv` at a common differentiability point. -/
theorem spatialDiv_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ u y - v y) x = spatialDiv u x - spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv
  simpa only [PiLp.sub_apply] using partialDeriv_sub i hui hvi

/-- Constant scalar homogeneity of `spatialDiv` at a differentiability point. -/
theorem spatialDiv_const_smul (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ c • u y) x = c * spatialDiv u x := by
  rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  simpa only [PiLp.smul_apply, smul_eq_mul] using partialDeriv_const_smul i c hui

/-- Every constant scalar function has vanishing spatial gradient everywhere. -/
theorem spatialGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  ext i; simp [spatialGrad_apply]

/-- Spatial gradient depends only on the germ of the scalar function at `x`. -/
theorem spatialGrad_congr_nhds (h : f =ᶠ[𝓝 x] g) : spatialGrad f x = spatialGrad g x := by
  ext i; exact partialDeriv_congr_nhds i h

/-- Taking `spatialGrad` lowers `ContDiffAt` regularity by one order. -/
theorem contDiffAt_spatialGrad {n m : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (spatialGrad f) x := by
  have hEq : spatialGrad f =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
        fderiv ℝ f := funext fun y ↦ spatialGrad_eq_gradient f y
  rw [hEq]
  exact ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.contDiff).contDiffAt.comp x
      (hf.fderiv_right hm)

/-- The spatial gradient of a `C²` scalar function is Fréchet differentiable at `x`. -/
theorem differentiableAt_spatialGrad_of_contDiffAt (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (spatialGrad f) x :=
  (contDiffAt_spatialGrad hf (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- The Laplacian of a `C³` Banach-space-valued function on `EuclideanSpace ℝ (Fin d)` is
Fréchet differentiable at `x`. -/
theorem differentiableAt_laplacian_of_contDiffAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : EuclideanSpace ℝ (Fin d) → F} (hh : ContDiffAt ℝ 3 h x) :
    DifferentiableAt ℝ (Δ h) x := by
  have hEq : Δ h =ᶠ[𝓝 x] fun y ↦ ∑ j : Fin d, partialDeriv j (partialDeriv j h) y := by
    filter_upwards [hh.eventually (by simp)] with y hy
    exact laplacian_eq_sum_partialDeriv_of_contDiffAt (hy.of_le (by norm_num))
  refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).congr_of_eventuallyEq hEq
  exact (ContDiffAt.partialDeriv (ContDiffAt.partialDeriv hh (m := 2) (by norm_num) j)
    (m := 1) (by norm_num) j).differentiableAt one_ne_zero

/-- Coordinate formula for directional convection on `EuclideanSpace ℝ (Fin d)`: when `v` is
Fréchet differentiable at `x`, `(directionalConvection U v x) i = ∑ j, U x j * ∂_j (v_i) x`. -/
theorem directionalConvection_coord_apply (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    directionalConvection U v x i = ∑ j : Fin d, U x j * partialDeriv j (fun y ↦ v y i) x := by
  have hrepr : U x = ∑ j : Fin d, U x j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (U x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (directionalConvection U v x) = _
  rw [directionalConvection_apply]
  conv_lhs => rw [hrepr]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul]
  congr 1
  change (fderiv ℝ v x (EuclideanSpace.single j 1)) i = partialDeriv j (fun y ↦ v y i) x
  rw [← partialDeriv_apply, partialDeriv_proj j i hv]

/-- Fréchet differentiability of `directionalConvection U v` at `x` on any real inner product
space whenever `U` is differentiable at `x` and `v` is `C²` at `x`. -/
theorem differentiableAt_directionalConvection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U v : E → E} {x : E}
    (hU : DifferentiableAt ℝ U x) (hv : ContDiffAt ℝ 2 v x) :
    DifferentiableAt ℝ (directionalConvection U v) x := by
  have hv' : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfn : directionalConvection U v = fun y ↦ (fderiv ℝ v y) (U y) :=
    funext fun y ↦ directionalConvection_apply U v y
  rw [hfn]; exact hv'.clm_apply hU

end OperatorBridges

/-! ### Space-Time Differentiation and Schwarz Commutation -/

section TimeDerivative

variable {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Temporal partial derivative $\partial_t u(t, x)$ of a space-time field
$u : \mathbb{R} \times X \to F$ at $(t, x)$. -/
def timeDerivVec (u : ℝ × X → F) (t : ℝ) (x : X) : F := deriv (fun s ↦ u (s, x)) t

theorem timeDerivVec_def (u : ℝ × X → F) (t : ℝ) (x : X) :
    timeDerivVec u t x = deriv (fun s ↦ u (s, x)) t := rfl

@[simp, grind =]
theorem timeDerivVec_apply (u : ℝ × X → F) (t : ℝ) (x : X) :
    timeDerivVec u t x = deriv (fun s ↦ u (s, x)) t := rfl

/-- Coordinate projection of `timeDerivVec` for a vector field differentiable in time at `t`. -/
theorem timeDerivVec_coord_apply {m : ℕ} {u : ℝ × X → EuclideanSpace ℝ (Fin m)} {t : ℝ} {x : X}
    (hu : DifferentiableAt ℝ (fun s ↦ u (s, x)) t) (i : Fin m) :
    timeDerivVec u t x i = deriv (fun s ↦ u (s, x) i) t := by
  rw [timeDerivVec_apply]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv).symm

/-- The temporal derivative of the zero field vanishes everywhere. -/
theorem timeDerivVec_zero (t : ℝ) (x : X) : timeDerivVec (0 : ℝ × X → F) t x = 0 := by
  simp [timeDerivVec_apply]

/-- The temporal derivative of a time-independent field vanishes everywhere. -/
theorem timeDerivVec_const_time (v : X → F) (t : ℝ) (x : X) :
    timeDerivVec (fun q : ℝ × X ↦ v q.2) t x = 0 := by
  simp [timeDerivVec_apply]

/-- Congruence of `timeDerivVec` for fields agreeing on a time neighborhood of `t`. -/
theorem timeDerivVec_congr_nhds_time {u v : ℝ × X → F} {t : ℝ} {x : X}
    (h : (fun s ↦ u (s, x)) =ᶠ[𝓝 t] fun s ↦ v (s, x)) :
    timeDerivVec u t x = timeDerivVec v t x := by
  rw [timeDerivVec_apply, timeDerivVec_apply, h.deriv_eq]

/-- If `u (·, x)` vanishes on a neighborhood of `t`, then `timeDerivVec u t x = 0`. -/
theorem timeDerivVec_eq_zero_of_eq_zero_nhds {u : ℝ × X → F} {t : ℝ} {x : X}
    (h : (fun s ↦ u (s, x)) =ᶠ[𝓝 t] 0) : timeDerivVec u t x = 0 := by
  rw [timeDerivVec_apply, h.deriv_eq]; exact deriv_const t (0 : F)

/-- If `u (s, x) = 0` for all `s > 0` and `t > 0`, then `timeDerivVec u t x = 0`. -/
theorem timeDerivVec_eq_zero_of_eq_zero_Ioi {u : ℝ × X → F} {t : ℝ} {x : X}
    (ht : 0 < t) (h : ∀ s > 0, u (s, x) = 0) : timeDerivVec u t x = 0 :=
  timeDerivVec_eq_zero_of_eq_zero_nhds (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) h)

private lemma partialDeriv_timeSlice_eventuallyEq_fderiv {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → F} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f (t, x)) (i : Fin d) :
    (fun s ↦ partialDeriv i (fun y ↦ f (s, y)) x) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ f (s, x) (0, EuclideanSpace.single i 1) := by
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
      (hf.eventually (by simp))] with s hs
  have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (s, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  rw [partialDeriv_apply]
  exact congrArg (· (EuclideanSpace.single i 1))
    (((hs.differentiableAt (by norm_num)).hasFDerivAt.comp x hinr).fderiv)

private lemma deriv_spaceSlice_eventuallyEq_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → F} {t : ℝ} {x : E} (hf : ContDiffAt ℝ 2 f (t, x)) :
    (fun y ↦ deriv (fun s ↦ f (s, y)) t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f (t, y) (1, 0) := by
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
      (hf.eventually (by simp))] with y hy
  exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv

private lemma differentiableAt_time_partialDeriv {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → F} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f (t, x)) (i : Fin d) :
    DifferentiableAt ℝ (fun s ↦ partialDeriv i (fun y ↦ f (s, y)) x) t := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (t, x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((hdf.comp t (differentiableAt_id.prodMk (differentiableAt_const x))).clm_apply
    (differentiableAt_const _)).congr_of_eventuallyEq
    (partialDeriv_timeSlice_eventuallyEq_fderiv hf i)

/-- Spatial differentiability of `y ↦ timeDerivVec u t y` at `x` for a jointly `C²` field `u`. -/
theorem differentiableAt_timeDerivVec_space
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → F} {t : ℝ} {x : E} (hu : ContDiffAt ℝ 2 u (t, x)) :
    DifferentiableAt ℝ (fun y ↦ timeDerivVec u t y) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) (t, x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : (fun y ↦ timeDerivVec u t y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u (t, y) (1, 0) := by
    simpa only [timeDerivVec_apply] using deriv_spaceSlice_eventuallyEq_fderiv hu
  exact ((hdf.comp x ((differentiableAt_const t).prodMk differentiableAt_id)).clm_apply
    (differentiableAt_const _)).congr_of_eventuallyEq hev

/-- **Space-time Schwarz commutation.** For a jointly `C²` space-time field `f` at `(t, x)`,
spatial partial differentiation `∂_i` commutes with temporal differentiation `∂_t`. -/
theorem partialDeriv_deriv_time_comm {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → F} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f (t, x)) (i : Fin d) :
    partialDeriv i (fun y ↦ deriv (fun s ↦ f (s, y)) t) x =
      deriv (fun s ↦ partialDeriv i (fun y ↦ f (s, y)) x) t := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (t, x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [partialDeriv_congr_nhds i (deriv_spaceSlice_eventuallyEq_fderiv hf),
    (partialDeriv_timeSlice_eventuallyEq_fderiv hf i).deriv_eq, partialDeriv_apply]
  have hs_inr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hx0 : HasFDerivAt (fun y ↦ fderiv ℝ f (t, y))
      ((fderiv ℝ (fderiv ℝ f) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    hdf.hasFDerivAt.comp x hs_inr
  have ht0 : HasDerivAt (fun s ↦ fderiv ℝ f (s, x)) (fderiv ℝ (fderiv ℝ f) (t, x) (1, 0)) t :=
    hdf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  rw [(hx0.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) x)).fderiv,
    (ht0.clm_apply (hasDerivAt_const t ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))).deriv]
  simpa using (hf.isSymmSndFDerivAt (by simp)).eq (0, EuclideanSpace.single i 1) (1, 0)

/-- **Commutation of spatial divergence and temporal differentiation.** For a jointly `C²`
space-time vector field `u` at `(t, x)`, `div (∂_t u(t, ·))(x) = ∂_t (div u(·, x))(t)`. -/
theorem spatialDiv_timeDerivVec_eq_deriv_spatialDiv {d : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u (t, x)) :
    spatialDiv (fun y ↦ timeDerivVec u t y) x =
      deriv (fun s ↦ spatialDiv (fun y ↦ u (s, y)) x) t := by
  have hcoord : ∀ i : Fin d,
      ContDiffAt ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q i) (t, x) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (t, x) hu
  have hsum_eq : (fun s ↦ spatialDiv (fun y ↦ u (s, y)) x) =
      ∑ i : Fin d, fun s ↦ partialDeriv i (fun y ↦ u (s, y) i) x := by
    ext s; rw [Finset.sum_apply, spatialDiv_apply]
  have hd_sum := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    (differentiableAt_time_partialDeriv (hcoord i) i).hasDerivAt).deriv
  rw [spatialDiv_apply, hsum_eq, hd_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun y ↦ timeDerivVec u t y i) =ᶠ[𝓝 x] fun y ↦ deriv (fun s ↦ u (s, y) i) t := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
      (hu.eventually (by simp))] with y hy
    exact timeDerivVec_coord_apply ((hy.differentiableAt (by norm_num)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const y))) i
  rw [partialDeriv_congr_nhds i hev]
  exact partialDeriv_deriv_time_comm (hcoord i) i

end TimeDerivative

/-! ### Linearized Convection and Cross-Gradient Contraction -/

section LinearizedConvection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linearized Navier–Stokes convective operator `(U · ∇) v + (v · ∇) U` at `x`. -/
def linearizedConvection (U v : E → E) (x : E) : E :=
  directionalConvection U v x + directionalConvection v U x

theorem linearizedConvection_def (U v : E → E) (x : E) :
    linearizedConvection U v x = directionalConvection U v x + directionalConvection v U x := rfl

@[simp, grind =]
theorem linearizedConvection_apply (U v : E → E) (x : E) :
    linearizedConvection U v x = directionalConvection U v x + directionalConvection v U x := rfl

/-- Symmetry of the linearized convective operator in its two vector-field arguments. -/
theorem linearizedConvection_comm (U v : E → E) (x : E) :
    linearizedConvection U v x = linearizedConvection v U x := by
  rw [linearizedConvection_apply, linearizedConvection_apply, add_comm]

/-- Linearized convection vanishes when its first argument is identically zero. -/
theorem linearizedConvection_zero_left (v : E → E) (x : E) :
    linearizedConvection 0 v x = 0 := by simp [linearizedConvection_apply]

/-- Linearized convection vanishes when its second argument is identically zero. -/
theorem linearizedConvection_zero_right (U : E → E) (x : E) :
    linearizedConvection U 0 x = 0 := by simp [linearizedConvection_apply]

/-- On the diagonal `U = v`, linearized convection equals twice the quadratic convection. -/
theorem linearizedConvection_self (u : E → E) (x : E) :
    linearizedConvection u u x = (2 : ℝ) • directionalConvection u u x := by
  rw [linearizedConvection_apply, two_smul]

/-- Fréchet differentiability of `linearizedConvection U v` at `x` when `U` and `v` are `C²`. -/
theorem differentiableAt_linearizedConvection {U v : E → E} {x : E}
    (hU : ContDiffAt ℝ 2 U x) (hv : ContDiffAt ℝ 2 v x) :
    DifferentiableAt ℝ (linearizedConvection U v) x := by
  have hfn : linearizedConvection U v =
      fun y ↦ directionalConvection U v y + directionalConvection v U y :=
    funext fun y ↦ linearizedConvection_apply U v y
  rw [hfn]
  exact (differentiableAt_directionalConvection (hU.differentiableAt (by norm_num)) hv).add
    (differentiableAt_directionalConvection (hv.differentiableAt (by norm_num)) hU)

end LinearizedConvection

section CrossGradSum

variable {d : ℕ} {U v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x : EuclideanSpace ℝ (Fin d)} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Cross-gradient Jacobian contraction
`∑ j, ∑ k, ∂_k U_j (x) * ∂_j v_k (x) = tr(∇U(x) ∇v(x))`. -/
def crossGradSum (U v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, ∑ k : Fin d,
    partialDeriv k (fun y ↦ U y j) x * partialDeriv j (fun y ↦ v y k) x

theorem crossGradSum_def (U v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    crossGradSum U v x = ∑ j : Fin d, ∑ k : Fin d,
      partialDeriv k (fun y ↦ U y j) x * partialDeriv j (fun y ↦ v y k) x := rfl

@[simp, grind =]
theorem crossGradSum_apply (U v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    crossGradSum U v x = ∑ j : Fin d, ∑ k : Fin d,
      partialDeriv k (fun y ↦ U y j) x * partialDeriv j (fun y ↦ v y k) x := rfl

/-- Symmetry of the cross-gradient contraction: `crossGradSum U v x = crossGradSum v U x`. -/
theorem crossGradSum_comm (U v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : crossGradSum U v x = crossGradSum v U x := by
  rw [crossGradSum_apply, crossGradSum_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- `crossGradSum` vanishes when its first argument is the zero field. -/
theorem crossGradSum_zero_left (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : crossGradSum 0 v x = 0 := by simp [crossGradSum_apply]

/-- `crossGradSum` vanishes when its second argument is the zero field. -/
theorem crossGradSum_zero_right (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : crossGradSum U 0 x = 0 := by simp [crossGradSum_apply]

/-- `crossGradSum` vanishes when its first argument is a constant field. -/
theorem crossGradSum_const_left (c : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    crossGradSum (fun _ ↦ c) v x = 0 := by simp [crossGradSum_apply]

/-- `crossGradSum` vanishes when its second argument is a constant field. -/
theorem crossGradSum_const_right (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    crossGradSum U (fun _ ↦ c) x = 0 := by simp [crossGradSum_apply]

/-- Matrix-trace identity: `crossGradSum U v x = (gradMatrix U x * gradMatrix v x).trace`. -/
theorem crossGradSum_eq_trace_gradMatrix_mul
    (U v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    crossGradSum U v x = (gradMatrix U x * gradMatrix v x).trace := by
  rw [crossGradSum_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [gradMatrix_apply, gradMatrix_apply]

/-- Coordinate-sum divergence formula for directional convection:
`div ((U · ∇) v) x = crossGradSum U v x + ∑ j, U x j * ∂_j (div v) x`. -/
theorem spatialDiv_directionalConvection_eq_sum (hU : DifferentiableAt ℝ U x)
    (hv : ContDiffAt ℝ 2 v x) :
    spatialDiv (directionalConvection U v) x =
      crossGradSum U v x + ∑ j : Fin d, U x j * partialDeriv j (spatialDiv v) x := by
  have hUj : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ U y j) x := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hU
  have hvi : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ v y i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hv
  have hpd_diff : ∀ i j : Fin d, DifferentiableAt ℝ (partialDeriv j (fun y ↦ v y i)) x :=
    fun i j ↦ (ContDiffAt.partialDeriv (hvi i) (m := 1) (by norm_num) j).differentiableAt
      one_ne_zero
  have hlhs : spatialDiv (directionalConvection U v) x =
      ∑ i : Fin d, ∑ j : Fin d,
        (partialDeriv i (fun y ↦ U y j) x * partialDeriv j (fun y ↦ v y i) x +
          U x j * partialDeriv i (partialDeriv j (fun y ↦ v y i)) x) := by
    rw [spatialDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : (fun y ↦ directionalConvection U v y i) =ᶠ[𝓝 x]
        fun y ↦ ∑ j : Fin d, U y j * partialDeriv j (fun z ↦ v z i) y := by
      filter_upwards [hv.eventually (by simp)] with y hy
      exact directionalConvection_coord_apply (hy.differentiableAt (by norm_num)) i
    rw [partialDeriv_congr_nhds i hev,
      partialDeriv_sum Finset.univ i (fun j _ ↦ (hUj j).fun_mul (hpd_diff i j))]
    exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_fun_mul i (hUj j) (hpd_diff i j)
  have hcross_eq : crossGradSum U v x = ∑ i : Fin d, ∑ j : Fin d,
      partialDeriv i (fun y ↦ U y j) x * partialDeriv j (fun y ↦ v y i) x := by
    rw [crossGradSum_apply, Finset.sum_comm]
  have hsum_adv : (∑ j : Fin d, U x j * partialDeriv j (spatialDiv v) x) =
      ∑ i : Fin d, ∑ j : Fin d, U x j * partialDeriv i (partialDeriv j (fun y ↦ v y i)) x := by
    have hdiv_fn : spatialDiv v = fun y ↦ ∑ i : Fin d, partialDeriv i (fun z ↦ v z i) y :=
      funext fun y ↦ spatialDiv_apply v y
    have hstep : ∀ j : Fin d, U x j * partialDeriv j (spatialDiv v) x =
        ∑ i : Fin d, U x j * partialDeriv i (partialDeriv j (fun y ↦ v y i)) x := fun j ↦ by
      rw [hdiv_fn, partialDeriv_sum Finset.univ j (fun i _ ↦ hpd_diff i i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [partialDeriv_comm (hvi i) j i]
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_comm]
  rw [hlhs, hcross_eq, hsum_adv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib

/-- Inner-product divergence formula for directional convection:
`div ((U · ∇) v) x = crossGradSum U v x + ⟪U x, spatialGrad (spatialDiv v) x⟫_ℝ`. -/
theorem spatialDiv_directionalConvection_eq (hU : DifferentiableAt ℝ U x)
    (hv : ContDiffAt ℝ 2 v x) :
    spatialDiv (directionalConvection U v) x =
      crossGradSum U v x + ⟪U x, spatialGrad (spatialDiv v) x⟫_ℝ := by
  rw [spatialDiv_directionalConvection_eq_sum hU hv]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, spatialGrad_apply, mul_comm]

/-- Pointwise divergence formula for linearized convection:
`div ((U · ∇) v + (v · ∇) U) x = 2 * crossGradSum U v x + ⟪U x, ∇(div v) x⟫ + ⟪v x, ∇(div U) x⟫`. -/
theorem spatialDiv_linearizedConvection_eq (hU : ContDiffAt ℝ 2 U x) (hv : ContDiffAt ℝ 2 v x) :
    spatialDiv (linearizedConvection U v) x =
      2 * crossGradSum U v x + ⟪U x, spatialGrad (spatialDiv v) x⟫_ℝ +
        ⟪v x, spatialGrad (spatialDiv U) x⟫_ℝ := by
  have hU_diff := hU.differentiableAt (by norm_num)
  have hv_diff := hv.differentiableAt (by norm_num)
  have hfn : linearizedConvection U v =
      fun y ↦ directionalConvection U v y + directionalConvection v U y :=
    funext fun y ↦ linearizedConvection_apply U v y
  rw [hfn, spatialDiv_add (differentiableAt_directionalConvection hU_diff hv)
      (differentiableAt_directionalConvection hv_diff hU),
    spatialDiv_directionalConvection_eq hU_diff hv,
    spatialDiv_directionalConvection_eq hv_diff hU, crossGradSum_comm v U x]
  ring

/-- Solenoidal cross-gradient identity (germ form): when `spatialDiv U =ᶠ[𝓝 x] 0` and
`spatialDiv v =ᶠ[𝓝 x] 0`, `spatialDiv (linearizedConvection U v) x = 2 * crossGradSum U v x`. -/
theorem spatialDiv_linearizedConvection_eq_two_mul_crossGradSum
    (hU : ContDiffAt ℝ 2 U x) (hv : ContDiffAt ℝ 2 v x)
    (hU_div : spatialDiv U =ᶠ[𝓝 x] 0) (hv_div : spatialDiv v =ᶠ[𝓝 x] 0) :
    spatialDiv (linearizedConvection U v) x = 2 * crossGradSum U v x := by
  have hgrad_U : spatialGrad (spatialDiv U) x = 0 := by
    rw [spatialGrad_congr_nhds hU_div]; exact spatialGrad_const 0 x
  have hgrad_v : spatialGrad (spatialDiv v) x = 0 := by
    rw [spatialGrad_congr_nhds hv_div]; exact spatialGrad_const 0 x
  rw [spatialDiv_linearizedConvection_eq hU hv, hgrad_U, hgrad_v,
    inner_zero_right, inner_zero_right, add_zero, add_zero]

/-- Solenoidal cross-gradient identity on an open domain `Ω` using `IsClassicalDivergenceFreeOn`. -/
theorem spatialDiv_linearizedConvection_eq_two_mul_crossGradSum_of_solenoidal (hΩ : IsOpen Ω)
    (hx : x ∈ Ω) (hU : ContDiffAt ℝ 2 U x) (hv : ContDiffAt ℝ 2 v x)
    (hU_div : IsClassicalDivergenceFreeOn Ω U) (hv_div : IsClassicalDivergenceFreeOn Ω v) :
    spatialDiv (linearizedConvection U v) x = 2 * crossGradSum U v x :=
  spatialDiv_linearizedConvection_eq_two_mul_crossGradSum hU hv
    (hU_div.spatialDiv_eventuallyEq_zero hΩ hx) (hv_div.spatialDiv_eventuallyEq_zero hΩ hx)

end CrossGradSum

/-! ### Divergence-Diffusion Compatibility and Pressure-Poisson Identities -/

section PressurePoisson

variable {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {p : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}

/-- **Divergence of the linearized Navier–Stokes momentum equation (general viscosity `ν`).** -/
theorem deriv_spatialDiv_add_spatialDiv_linearizedConvection_viscous {ν : ℝ}
    (hmom : (fun y ↦ timeDerivVec u t y + linearizedConvection U (fun z ↦ u (t, z)) y) =ᶠ[𝓝 x]
      fun y ↦ -spatialGrad (fun z ↦ p (t, z)) y + ν • Δ (fun z ↦ u (t, z)) y)
    (hU : ContDiffAt ℝ 2 U x) (hu_joint : ContDiffAt ℝ 2 u (t, x))
    (hu_space : ContDiffAt ℝ 3 (fun y ↦ u (t, y)) x) (hp : ContDiffAt ℝ 2 (fun y ↦ p (t, y)) x) :
    deriv (fun s ↦ spatialDiv (fun y ↦ u (s, y)) x) t +
        spatialDiv (linearizedConvection U (fun y ↦ u (t, y))) x =
      -Δ (fun y ↦ p (t, y)) x + ν * Δ (spatialDiv (fun y ↦ u (t, y))) x := by
  have hdiv_eq := spatialDiv_congr_nhds hmom
  have hdt := differentiableAt_timeDerivVec_space hu_joint
  have hconv := differentiableAt_linearizedConvection hU (hu_space.of_le (by norm_num))
  have hgp := differentiableAt_spatialGrad_of_contDiffAt hp
  have hlap := differentiableAt_laplacian_of_contDiffAt hu_space
  have hrhs := spatialDiv_add
    (u := fun y ↦ -spatialGrad (fun z ↦ p (t, z)) y)
    (v := fun y ↦ ν • Δ (fun z ↦ u (t, z)) y) hgp.fun_neg (hlap.const_smul ν)
  rw [spatialDiv_add hdt hconv, hrhs, spatialDiv_neg, spatialDiv_const_smul ν hlap,
    spatialDiv_timeDerivVec_eq_deriv_spatialDiv hu_joint,
    spatialDiv_spatialGrad hp, spatialDiv_laplacian hu_space] at hdiv_eq
  exact hdiv_eq

/-- **Divergence of the linearized momentum equation (Reynolds-number form `ν = Re⁻¹`).**
Holds for every `Re : ℝ` (`Re = 0` yields `0⁻¹ = 0`, matching the inviscid Euler limit on both
sides). -/
theorem deriv_spatialDiv_add_spatialDiv_linearizedConvection {Re : ℝ}
    (hmom : (fun y ↦ timeDerivVec u t y + linearizedConvection U (fun z ↦ u (t, z)) y) =ᶠ[𝓝 x]
      fun y ↦ -spatialGrad (fun z ↦ p (t, z)) y + Re⁻¹ • Δ (fun z ↦ u (t, z)) y)
    (hU : ContDiffAt ℝ 2 U x) (hu_joint : ContDiffAt ℝ 2 u (t, x))
    (hu_space : ContDiffAt ℝ 3 (fun y ↦ u (t, y)) x) (hp : ContDiffAt ℝ 2 (fun y ↦ p (t, y)) x) :
    deriv (fun s ↦ spatialDiv (fun y ↦ u (s, y)) x) t +
        spatialDiv (linearizedConvection U (fun y ↦ u (t, y))) x =
      -Δ (fun y ↦ p (t, y)) x + Re⁻¹ * Δ (spatialDiv (fun y ↦ u (t, y))) x :=
  deriv_spatialDiv_add_spatialDiv_linearizedConvection_viscous hmom hU hu_joint hu_space hp

/-- **Pressure-Poisson identity (general linearized convection form).** If `div u = 0` near `t`
(at `x`) and near `x` (at `t`), then
`Δ (p (t, ·)) x = -div (linearizedConvection U (u (t, ·))) x`. -/
theorem laplacian_eq_neg_spatialDiv_linearizedConvection {ν : ℝ}
    (hmom : (fun y ↦ timeDerivVec u t y + linearizedConvection U (fun z ↦ u (t, z)) y) =ᶠ[𝓝 x]
      fun y ↦ -spatialGrad (fun z ↦ p (t, z)) y + ν • Δ (fun z ↦ u (t, z)) y)
    (hU : ContDiffAt ℝ 2 U x) (hu_joint : ContDiffAt ℝ 2 u (t, x))
    (hu_space : ContDiffAt ℝ 3 (fun y ↦ u (t, y)) x) (hp : ContDiffAt ℝ 2 (fun y ↦ p (t, y)) x)
    (hu_div_time : (fun s ↦ spatialDiv (fun y ↦ u (s, y)) x) =ᶠ[𝓝 t] 0)
    (hu_div_space : spatialDiv (fun y ↦ u (t, y)) =ᶠ[𝓝 x] 0) :
    Δ (fun y ↦ p (t, y)) x = -spatialDiv (linearizedConvection U (fun y ↦ u (t, y))) x := by
  have hrel := deriv_spatialDiv_add_spatialDiv_linearizedConvection_viscous
    hmom hU hu_joint hu_space hp
  have hdt : deriv (fun s ↦ spatialDiv (fun y ↦ u (s, y)) x) t = 0 := by
    rw [hu_div_time.deriv_eq]; exact deriv_const t (0 : ℝ)
  have hlap : Δ (spatialDiv (fun y ↦ u (t, y))) x = 0 := by
    rw [(laplacian_congr_nhds hu_div_space).self_of_nhds]
    exact congrFun (laplacian_const (c := (0 : ℝ))) x
  rw [hdt, hlap, mul_zero, add_zero, zero_add] at hrel; linarith

/-- **Pressure-Poisson identity (solenoidal cross-gradient form).** When in addition
`spatialDiv U =ᶠ[𝓝 x] 0`, `Δ (p (t, ·)) x = -2 * crossGradSum U (u (t, ·)) x`. -/
theorem laplacian_eq_neg_two_mul_crossGradSum {ν : ℝ}
    (hmom : (fun y ↦ timeDerivVec u t y + linearizedConvection U (fun z ↦ u (t, z)) y) =ᶠ[𝓝 x]
      fun y ↦ -spatialGrad (fun z ↦ p (t, z)) y + ν • Δ (fun z ↦ u (t, z)) y)
    (hU : ContDiffAt ℝ 2 U x) (hu_joint : ContDiffAt ℝ 2 u (t, x))
    (hu_space : ContDiffAt ℝ 3 (fun y ↦ u (t, y)) x) (hp : ContDiffAt ℝ 2 (fun y ↦ p (t, y)) x)
    (hU_div : spatialDiv U =ᶠ[𝓝 x] 0)
    (hu_div_time : (fun s ↦ spatialDiv (fun y ↦ u (s, y)) x) =ᶠ[𝓝 t] 0)
    (hu_div_space : spatialDiv (fun y ↦ u (t, y)) =ᶠ[𝓝 x] 0) :
    Δ (fun y ↦ p (t, y)) x = -2 * crossGradSum U (fun y ↦ u (t, y)) x := by
  have hp_eq := laplacian_eq_neg_spatialDiv_linearizedConvection
    hmom hU hu_joint hu_space hp hu_div_time hu_div_space
  have hconv := spatialDiv_linearizedConvection_eq_two_mul_crossGradSum
    hU (hu_space.of_le (by norm_num)) hU_div hu_div_space
  linarith

/-- Open-domain form of the solenoidal pressure-Poisson identity using `IsClassicalDivergenceFreeOn`
for both the base flow `U` and the perturbation `u` on `I × Ω`. -/
theorem laplacian_eq_neg_two_mul_crossGradSum_on {ν : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (ht : t ∈ I) (hx : x ∈ Ω)
    (hmom : ∀ y ∈ Ω, timeDerivVec u t y + linearizedConvection U (fun z ↦ u (t, z)) y =
      -spatialGrad (fun z ↦ p (t, z)) y + ν • Δ (fun z ↦ u (t, z)) y)
    (hU : ContDiffAt ℝ 2 U x) (hu_joint : ContDiffAt ℝ 2 u (t, x))
    (hu_space : ContDiffAt ℝ 3 (fun y ↦ u (t, y)) x) (hp : ContDiffAt ℝ 2 (fun y ↦ p (t, y)) x)
    (hU_div : IsClassicalDivergenceFreeOn Ω U)
    (hu_div : ∀ s ∈ I, IsClassicalDivergenceFreeOn Ω (fun y ↦ u (s, y))) :
    Δ (fun y ↦ p (t, y)) x = -2 * crossGradSum U (fun y ↦ u (t, y)) x := by
  refine laplacian_eq_neg_two_mul_crossGradSum (Filter.eventually_of_mem (hΩ.mem_nhds hx) hmom)
    hU hu_joint hu_space hp (hU_div.spatialDiv_eventuallyEq_zero hΩ hx) ?_
    ((hu_div t ht).spatialDiv_eventuallyEq_zero hΩ hx)
  filter_upwards [hI.mem_nhds ht] with s hs
  exact (hu_div s hs).spatialDiv_eq_zero hΩ hx

/-- **Divergence-diffusion compatibility equation (general viscosity `ν`).** If `(u, p)` satisfies
both the linearized momentum equation near `x` and the pressure-Poisson equation
`Δ (p (t, ·)) x = -spatialDiv (linearizedConvection U (u (t, ·))) x`, then
`∂_t (div u) = ν Δ (div u)` at `(t, x)`. -/
theorem deriv_spatialDiv_eq_mul_laplacian_spatialDiv {ν : ℝ}
    (hmom : (fun y ↦ timeDerivVec u t y + linearizedConvection U (fun z ↦ u (t, z)) y) =ᶠ[𝓝 x]
      fun y ↦ -spatialGrad (fun z ↦ p (t, z)) y + ν • Δ (fun z ↦ u (t, z)) y)
    (hpoiss : Δ (fun y ↦ p (t, y)) x =
      -spatialDiv (linearizedConvection U (fun y ↦ u (t, y))) x)
    (hU : ContDiffAt ℝ 2 U x) (hu_joint : ContDiffAt ℝ 2 u (t, x))
    (hu_space : ContDiffAt ℝ 3 (fun y ↦ u (t, y)) x) (hp : ContDiffAt ℝ 2 (fun y ↦ p (t, y)) x) :
    deriv (fun s ↦ spatialDiv (fun y ↦ u (s, y)) x) t =
      ν * Δ (spatialDiv (fun y ↦ u (t, y))) x := by
  have hrel := deriv_spatialDiv_add_spatialDiv_linearizedConvection_viscous
    hmom hU hu_joint hu_space hp
  linarith

/-- **Divergence-diffusion compatibility equation (Reynolds-number form `ν = Re⁻¹`).** -/
theorem deriv_spatialDiv_eq_inv_mul_laplacian_spatialDiv {Re : ℝ}
    (hmom : (fun y ↦ timeDerivVec u t y + linearizedConvection U (fun z ↦ u (t, z)) y) =ᶠ[𝓝 x]
      fun y ↦ -spatialGrad (fun z ↦ p (t, z)) y + Re⁻¹ • Δ (fun z ↦ u (t, z)) y)
    (hpoiss : Δ (fun y ↦ p (t, y)) x =
      -spatialDiv (linearizedConvection U (fun y ↦ u (t, y))) x)
    (hU : ContDiffAt ℝ 2 U x) (hu_joint : ContDiffAt ℝ 2 u (t, x))
    (hu_space : ContDiffAt ℝ 3 (fun y ↦ u (t, y)) x) (hp : ContDiffAt ℝ 2 (fun y ↦ p (t, y)) x) :
    deriv (fun s ↦ spatialDiv (fun y ↦ u (s, y)) x) t =
      Re⁻¹ * Δ (spatialDiv (fun y ↦ u (t, y))) x :=
  deriv_spatialDiv_eq_mul_laplacian_spatialDiv hmom hpoiss hU hu_joint hu_space hp

end PressurePoisson

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

private lemma partialDeriv_coord {d : ℕ} (k j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) x = if j = k then 1 else 0 := by
  have h := partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) j) k x
  change partialDeriv k (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) x =
    (EuclideanSpace.single k (1 : ℝ)) j at h
  rw [h]; simp [PiLp.single_apply]

/-- Stationary 3D Couette shear base flow `U(x) = (x₁, 0, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
def couetteShear3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x 1 • EuclideanSpace.single 0 1

/-- Linear 3D divergence-free perturbation `v(x) = (0, x₀, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
def couettePerturbation3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x 0 • EuclideanSpace.single 1 1

/-- Balancing quadratic pressure `p(x) = -½ (x₀² + x₁²)` for
`(couetteShear3D, couettePerturbation3D)`. -/
def couettePressure3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)

private def couetteShear3DCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) 1)

private def couettePerturbation3DCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) 1)

private lemma couetteShear3D_eq_clm : couetteShear3D = ⇑couetteShear3DCLM := by ext x i; rfl

private lemma couettePerturbation3D_eq_clm :
    couettePerturbation3D = ⇑couettePerturbation3DCLM := by ext x i; rfl

theorem couetteShear3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    couetteShear3D x = x 1 • EuclideanSpace.single 0 1 := rfl

theorem couettePerturbation3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    couettePerturbation3D x = x 0 • EuclideanSpace.single 1 1 := rfl

theorem couettePressure3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    couettePressure3D x = -(1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := rfl

@[simp, grind =]
theorem couettePressure3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    couettePressure3D x = -(1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := rfl

@[simp, grind =]
theorem couetteShear3D_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    couetteShear3D x i = if i = 0 then x 1 else 0 := by fin_cases i <;> simp [couetteShear3D]

@[simp, grind =]
theorem couettePerturbation3D_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    couettePerturbation3D x i = if i = 1 then x 0 else 0 := by
  fin_cases i <;> simp [couettePerturbation3D]

/-- The 3D Couette shear base flow is smooth and classically divergence-free on `ℝ³`. -/
theorem isClassicalDivergenceFreeOn_couetteShear3D :
    IsClassicalDivergenceFreeOn Set.univ couetteShear3D := by
  refine ⟨by rw [couetteShear3D_eq_clm]; exact couetteShear3DCLM.differentiable.differentiableOn,
    fun x _ ↦ ?_⟩
  rw [← spatialDiv_eq_pointwiseDiv
      (by rw [couetteShear3D_eq_clm]; exact couetteShear3DCLM.differentiableAt),
    spatialDiv_apply, Fin.sum_univ_three]
  simp [partialDeriv_coord]

/-- The 3D linear perturbation `couettePerturbation3D` is smooth and classically divergence-free
on `ℝ³`. -/
theorem isClassicalDivergenceFreeOn_couettePerturbation3D :
    IsClassicalDivergenceFreeOn Set.univ couettePerturbation3D := by
  refine ⟨by rw [couettePerturbation3D_eq_clm]
             exact couettePerturbation3DCLM.differentiable.differentiableOn,
    fun x _ ↦ ?_⟩
  rw [← spatialDiv_eq_pointwiseDiv
      (by rw [couettePerturbation3D_eq_clm]; exact couettePerturbation3DCLM.differentiableAt),
    spatialDiv_apply, Fin.sum_univ_three]
  simp [partialDeriv_coord]

/-- Exact nonzero cross-gradient invariant
`crossGradSum couetteShear3D couettePerturbation3D x = 1`. -/
theorem crossGradSum_couetteShear3D_couettePerturbation3D (x : EuclideanSpace ℝ (Fin 3)) :
    crossGradSum couetteShear3D couettePerturbation3D x = 1 := by
  rw [crossGradSum_apply, Fin.sum_univ_three]
  simp [partialDeriv_coord]

/-- Exact divergence `spatialDiv (linearizedConvection couetteShear3D couettePerturbation3D) x = 2`
witnessing `2 * crossGradSum = 2 ≠ 0` on `ℝ³`. -/
theorem spatialDiv_linearizedConvection_couette3D (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (linearizedConvection couetteShear3D couettePerturbation3D) x = 2 := by
  rw [spatialDiv_linearizedConvection_eq_two_mul_crossGradSum_of_solenoidal isOpen_univ
    (mem_univ x) (by rw [couetteShear3D_eq_clm]; exact couetteShear3DCLM.contDiff.contDiffAt)
    (by rw [couettePerturbation3D_eq_clm]; exact couettePerturbation3DCLM.contDiff.contDiffAt)
    isClassicalDivergenceFreeOn_couetteShear3D isClassicalDivergenceFreeOn_couettePerturbation3D,
    crossGradSum_couetteShear3D_couettePerturbation3D, mul_one]

/-- Positive non-vacuity witness: `(couettePerturbation3D, couettePressure3D)` around
`couetteShear3D` solves the linearized Navier–Stokes momentum equation for every viscosity `ν ∈ ℝ`,
is classically divergence-free, has cross-gradient invariant `1`, and satisfies `Δ p = -2 ≠ 0`. -/
theorem couette3D_linearizedMomentum_and_pressurePoisson
    (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    timeDerivVec (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ couettePerturbation3D q.2) t x +
        linearizedConvection couetteShear3D couettePerturbation3D x =
      -spatialGrad couettePressure3D x + ν • Δ couettePerturbation3D x ∧
    Δ couettePressure3D x = -2 ∧
    crossGradSum couetteShear3D couettePerturbation3D x = 1 := by
  have hlap_v : ∀ y : EuclideanSpace ℝ (Fin 3), Δ couettePerturbation3D y = 0 := fun y ↦ by
    rw [couettePerturbation3D_eq_clm, couettePerturbation3DCLM.laplacian, Pi.zero_apply]
  have hp_cd : ContDiff ℝ ∞ couettePressure3D :=
    contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2))
  have hgrad_p : ∀ y : EuclideanSpace ℝ (Fin 3), ∀ i : Fin 3,
      spatialGrad couettePressure3D y i = -(if i = 0 then y 0 else if i = 1 then y 1 else 0) := by
    intro y i
    have h0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
    have h1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
    have hfun : couettePressure3D =
        fun z : EuclideanSpace ℝ (Fin 3) ↦ -(1 / 2 : ℝ) • (z 0 * z 0 + z 1 * z 1) := by
      ext z; simp [pow_two]
    rw [spatialGrad_apply, hfun,
      partialDeriv_const_smul i (-(1 / 2 : ℝ)) ((h0.fun_mul h0).fun_add (h1.fun_mul h1)),
      partialDeriv_add i (h0.fun_mul h0) (h1.fun_mul h1),
      partialDeriv_fun_mul i h0 h0, partialDeriv_fun_mul i h1 h1,
      partialDeriv_coord, partialDeriv_coord]
    fin_cases i <;> norm_num <;> ring
  have hmom_all : ∀ y : EuclideanSpace ℝ (Fin 3),
      timeDerivVec (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ couettePerturbation3D q.2) t y +
        linearizedConvection couetteShear3D couettePerturbation3D y =
      -spatialGrad couettePressure3D y + ν • Δ couettePerturbation3D y := by
    intro y
    rw [timeDerivVec_const_time, zero_add, hlap_v y, smul_zero, add_zero]
    ext i
    rw [linearizedConvection_apply, PiLp.add_apply, PiLp.neg_apply, hgrad_p y i,
      directionalConvection_coord_apply
        (by rw [couettePerturbation3D_eq_clm]; exact couettePerturbation3DCLM.differentiableAt) i,
      directionalConvection_coord_apply
        (by rw [couetteShear3D_eq_clm]; exact couetteShear3DCLM.differentiableAt) i]
    fin_cases i <;> simp [partialDeriv_coord]
  have hu_joint : ContDiffAt ℝ 2
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ couettePerturbation3D q.2) (t, x) :=
    (couettePerturbation3DCLM.comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).contDiff.contDiffAt
  have hpoiss := laplacian_eq_neg_two_mul_crossGradSum_on (ν := ν)
    (u := fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ couettePerturbation3D q.2)
    (p := fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ couettePressure3D q.2)
    isOpen_univ isOpen_univ (mem_univ t) (mem_univ x) (fun y _ ↦ hmom_all y)
    (by rw [couetteShear3D_eq_clm]; exact couetteShear3DCLM.contDiff.contDiffAt) hu_joint
    (by rw [couettePerturbation3D_eq_clm]; exact couettePerturbation3DCLM.contDiff.contDiffAt)
    (hp_cd.of_le (by simp)).contDiffAt isClassicalDivergenceFreeOn_couetteShear3D
    (fun _ _ ↦ isClassicalDivergenceFreeOn_couettePerturbation3D)
  rw [crossGradSum_couetteShear3D_couettePerturbation3D, mul_one] at hpoiss
  exact ⟨hmom_all x, hpoiss, crossGradSum_couetteShear3D_couettePerturbation3D x⟩

/-- Constant unit vector field `U(x) = (1, 0, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
def nonSolenoidalWitnessU3D (_ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

/-- Quadratic non-solenoidal vector field `v(x) = (x₀², 0, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
def nonSolenoidalWitnessV3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (x 0 ^ 2) • EuclideanSpace.single 0 1

theorem nonSolenoidalWitnessU3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    nonSolenoidalWitnessU3D x = EuclideanSpace.single 0 1 := rfl

theorem nonSolenoidalWitnessV3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    nonSolenoidalWitnessV3D x = (x 0 ^ 2) • EuclideanSpace.single 0 1 := rfl

@[simp, grind =]
theorem nonSolenoidalWitnessU3D_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    nonSolenoidalWitnessU3D x i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [nonSolenoidalWitnessU3D]

@[simp, grind =]
theorem nonSolenoidalWitnessV3D_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    nonSolenoidalWitnessV3D x i = if i = 0 then x 0 ^ 2 else 0 := by
  fin_cases i <;> simp [nonSolenoidalWitnessV3D]

/-- Sharpness witness for `spatialDiv_directionalConvection_eq`: when `v` is not solenoidal
(`div v(x) = 2 x₀`), `div ((U · ∇) v) x = 2 ≠ 0 = crossGradSum U v x`. -/
theorem spatialDiv_directionalConvection_ne_crossGradSum_witness
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (directionalConvection nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D) x = 2 ∧
    crossGradSum nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D x = 0 ∧
    spatialDiv (directionalConvection nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D) x ≠
      crossGradSum nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D x := by
  have hU_diff : DifferentiableAt ℝ nonSolenoidalWitnessU3D x := differentiableAt_const _
  have hv_cd : ContDiff ℝ ∞ nonSolenoidalWitnessV3D :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).smul contDiff_const
  have hcross : crossGradSum nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D x = 0 :=
    crossGradSum_const_left (EuclideanSpace.single 0 1) nonSolenoidalWitnessV3D x
  have hdiv_v : spatialDiv nonSolenoidalWitnessV3D = fun y ↦ (2 : ℝ) * y 0 := by
    ext y
    rw [spatialDiv_apply, Fin.sum_univ_three]
    have h0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
    have hfn0 : (fun z ↦ nonSolenoidalWitnessV3D z 0) = fun z ↦ z 0 * z 0 := by
      ext z; simp [pow_two]
    have hfn1 : (fun z ↦ nonSolenoidalWitnessV3D z 1) = fun _ ↦ (0 : ℝ) := by ext z; simp
    have hfn2 : (fun z ↦ nonSolenoidalWitnessV3D z 2) = fun _ ↦ (0 : ℝ) := by ext z; simp
    rw [hfn0, hfn1, hfn2, partialDeriv_fun_mul 0 h0 h0, partialDeriv_coord,
      partialDeriv_const, partialDeriv_const]
    norm_num; ring
  have hval :
      spatialDiv (directionalConvection nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D) x = 2 := by
    rw [spatialDiv_directionalConvection_eq_sum hU_diff (hv_cd.of_le (by simp)).contDiffAt,
      hcross, zero_add, hdiv_v, Fin.sum_univ_three]
    have h0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
    have hsm : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * y 0) = fun y ↦ (2 : ℝ) • y 0 := rfl
    rw [hsm, partialDeriv_const_smul 0 (2 : ℝ) h0, partialDeriv_coord]
    simp
  exact ⟨hval, hcross, by rw [hval, hcross]; norm_num⟩

/-- Sharpness witness for `spatialDiv_linearizedConvection_eq_two_mul_crossGradSum`: dropping the
divergence-free hypothesis on `v` gives `div ((U · ∇) v + (v · ∇) U) x = 2 ≠ 0`. -/
theorem spatialDiv_linearizedConvection_ne_two_mul_crossGradSum_witness
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (linearizedConvection nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D) x = 2 ∧
    2 * crossGradSum nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D x = 0 ∧
    spatialDiv (linearizedConvection nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D) x ≠
      2 * crossGradSum nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D x := by
  have hw := spatialDiv_directionalConvection_ne_crossGradSum_witness x
  have hzero : directionalConvection nonSolenoidalWitnessV3D nonSolenoidalWitnessU3D = 0 := by
    ext y i
    exact congrArg (fun w ↦ w i)
      (directionalConvection_const_right nonSolenoidalWitnessV3D (EuclideanSpace.single 0 1) y)
  have hlin : linearizedConvection nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D =
      directionalConvection nonSolenoidalWitnessU3D nonSolenoidalWitnessV3D := by
    ext y i
    rw [linearizedConvection_apply, PiLp.add_apply, hzero, Pi.zero_apply, PiLp.zero_apply,
      add_zero]
  rw [hlin, hw.1, hw.2.1]; norm_num

end Witnesses

end TauCeti.PDE
