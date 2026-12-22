module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Three-Dimensional Incompressible Vorticity Calculus and Iterated Curl Evolution

Coordinate and antisymmetry lemmas for `TauCeti.euclideanCrossProduct`, the Lamb vector
decomposition of self-convection, the general and incompressible curl-of-convection identities,
a density-guarded classical 3D incompressible Navier–Stokes predicate bridged to
`IsClassicalNavierStokesOn`, the 3D vorticity transport equation, the higher-order iterated-curl
evolution hierarchy, and exact 3D shear-flow solutions with positive and negative witnesses.

## Main declarations
* `euclideanCrossProduct_apply_zero`, `euclideanCrossProduct_apply_one`,
  `euclideanCrossProduct_apply_two`, `euclideanCrossProduct_self`,
  `euclideanCrossProduct_anticomm`
* `spatialConvection_self_eq_half_gradient_norm_sq_sub_cross`,
  `spatialConvection_self_eq_half_gradient_norm_sq_sub_cross_of_differentiableAt`
* `vecCurl_spatialConvection_self_general`, `vecCurl_spatialConvection_self`
* `IsClassicalNavierStokes3D`, `isClassicalNavierStokes3D_iff_isClassicalNavierStokesOn`
* `neg_timeDeriv_vecCurl_eq_vecCurl_convectiveViscous`, `vorticity_equation_three`,
  `iteratedVecCurl_evolution`
* `shearVel3D`, `isClassicalNavierStokes3D_shearVel3D`, `couetteShearVel3D`,
  `viscousSinShearVel3D`, `spatialDiv_id_vec3`, `exists_nontrivial_isClassicalNavierStokes3D`,
  `not_isClassicalNavierStokes3D_radial`, `not_isClassicalNavierStokes3D_of_nonpos_rho`
-/

public section
noncomputable section
namespace PaperLib.PDE

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace Set TauCeti.PDE
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### 1. Coordinate and antisymmetry API for `TauCeti.euclideanCrossProduct` -/

section CrossProduct
@[grind =] lemma euclideanCrossProduct_apply_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.euclideanCrossProduct a b 0 = a 1 * b 2 - a 2 * b 1 := by
  rw [TauCeti.euclideanCrossProduct_apply]; rfl

@[grind =] lemma euclideanCrossProduct_apply_one (a b : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.euclideanCrossProduct a b 1 = a 2 * b 0 - a 0 * b 2 := by
  rw [TauCeti.euclideanCrossProduct_apply]; rfl

@[grind =] lemma euclideanCrossProduct_apply_two (a b : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.euclideanCrossProduct a b 2 = a 0 * b 1 - a 1 * b 0 := by
  rw [TauCeti.euclideanCrossProduct_apply]; rfl

@[grind =] lemma euclideanCrossProduct_self (a : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.euclideanCrossProduct a a = 0 := by
  simp

@[grind =] lemma euclideanCrossProduct_anticomm (a b : EuclideanSpace ℝ (Fin 3)) :
    -TauCeti.euclideanCrossProduct a b = TauCeti.euclideanCrossProduct b a := by
  rw [TauCeti.euclideanCrossProduct_apply, TauCeti.euclideanCrossProduct_apply,
    ← WithLp.toLp_neg, cross_anticomm]
end CrossProduct

/-! ### Private vector-calculus helpers (avoiding clashes with `HelmholtzDecomposition`) -/

private lemma grad_apply_eq_fderiv_single_aux (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  have h : ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]

private lemma spatialConvection_coord_sum_aux (a b : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    spatialConvection a b x i =
      ∑ j : Fin 3, a x j * fderiv ℝ (fun y ↦ b y i) x (single j 1) := by
  rw [spatialConvection_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single_aux, mul_comm]

private lemma fderiv_coord_single_aux {w : Vec3 → Vec3} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) (i : Fin 3) (v : Vec3) :
    fderiv ℝ (fun y ↦ w y i) x v = (fderiv ℝ w x v) i := by
  have hcomp : (fun y ↦ w y i) = (proj i : Vec3 →L[ℝ] ℝ) ∘ w := rfl
  rw [hcomp, fderiv_comp x (proj i : Vec3 →L[ℝ] ℝ).differentiableAt hw,
    (proj i : Vec3 →L[ℝ] ℝ).fderiv]; rfl

private lemma spatialDiv_eq_pointwiseDiv_aux {w : Vec3 → Vec3} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) : spatialDiv w x = pointwiseDiv w x := by
  rw [spatialDiv_apply, pointwiseDiv_apply]
  let b := basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show b.toBasis i = single i (1 : ℝ) by simp [b], fderiv_coord_single_aux hw]; simp [b]

private lemma spatialConvection_eq_directionalConvection_aux {a b : Vec3 → Vec3} {x : Vec3}
    (hb : DifferentiableAt ℝ b x) : spatialConvection a b x = directionalConvection a b x := by
  ext i; rw [spatialConvection_apply, directionalConvection_apply, real_inner_comm,
    inner_gradient_left, fderiv_coord_single_aux hb]

private lemma coord_diffAt_aux {w : Vec3 → Vec3} {x : Vec3} (hw : DifferentiableAt ℝ w x)
    (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ w y i) x :=
  (proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hw

private lemma vecCurl_add_aux {f g : Vec3 → Vec3} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    vecCurl (fun y ↦ f y + g y) x = vecCurl f x + vecCurl g x := by
  ext m; simp only [vecCurl_apply, PiLp.add_apply]
  rw [fderiv_fun_add (coord_diffAt_aux hf _) (coord_diffAt_aux hg _),
    fderiv_fun_add (coord_diffAt_aux hf _) (coord_diffAt_aux hg _)]
  simp only [add_apply]; ring

private lemma vecCurl_neg_aux (f : Vec3 → Vec3) (x : Vec3) :
    vecCurl (fun y ↦ -f y) x = -vecCurl f x := by
  ext m; simp only [vecCurl_apply, PiLp.neg_apply]
  rw [fderiv_fun_neg, fderiv_fun_neg]; simp only [neg_apply]; ring

private lemma vecCurl_sub_aux {f g : Vec3 → Vec3} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    vecCurl (fun y ↦ f y - g y) x = vecCurl f x - vecCurl g x := by
  ext m; simp only [vecCurl_apply, PiLp.sub_apply]
  rw [fderiv_fun_sub (coord_diffAt_aux hf _) (coord_diffAt_aux hg _),
    fderiv_fun_sub (coord_diffAt_aux hf _) (coord_diffAt_aux hg _)]
  simp only [sub_apply]; ring

private lemma vecCurl_smul_aux (c : ℝ) (f : Vec3 → Vec3) (x : Vec3) :
    vecCurl (fun y ↦ c • f y) x = c • vecCurl f x := by
  ext m; simp only [vecCurl_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (fun y ↦ c * f y (curlIndexPair m).2) = c • (fun y ↦ f y (curlIndexPair m).2) := rfl
  have h2 : (fun y ↦ c * f y (curlIndexPair m).1) = c • (fun y ↦ f y (curlIndexPair m).1) := rfl
  rw [h1, h2, fderiv_const_smul_field, fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]; ring

private lemma snd_fderiv_symm_aux {φ : Vec3 → ℝ} {x : Vec3} (hφ : ContDiffAt ℝ 2 φ x)
    (i j : Fin 3) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (single j 1)) x (single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (single i 1)) x (single j 1) := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hf' (differentiableAt_const _),
    fderiv_clm_apply hf' (differentiableAt_const _)]
  simpa using hφ.isSymmSndFDerivAt (by simp) (single i 1) (single j 1)

private lemma vecCurl_gradient_zero_aux {φ : Vec3 → ℝ} {x : Vec3} (hφ : ContDiffAt ℝ 2 φ x) :
    vecCurl (∇ φ) x = 0 := by
  ext m; rw [vecCurl_apply, PiLp.zero_apply]; simp_rw [grad_apply_eq_fderiv_single_aux]
  rw [snd_fderiv_symm_aux hφ (curlIndexPair m).1 (curlIndexPair m).2, sub_self]

private lemma fderiv_laplacian_comm_aux {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 3 φ)
    (i : Fin 3) (x : Vec3) :
    fderiv ℝ (Δ φ) x (single i 1) = Δ (fun y ↦ fderiv ℝ φ y (single i 1)) x := by
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ j : Fin 3, b j = single j (1 : ℝ) := fun j ↦ by simp [b]
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hlap_eq : Δ φ = fun y ↦ ∑ j : Fin 3,
      fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) y (single j 1) := funext fun y ↦ by
    simpa [hb] using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
  have hd_j : ∀ j : Fin 3, ContDiff ℝ 2 (fun y ↦ fderiv ℝ φ y (single j 1)) := fun j ↦
    (hφ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hd_jj : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) y (single j 1)) x :=
    fun j ↦ (((hd_j j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero x
  rw [hlap_eq, fderiv_fun_sum fun j _ ↦ hd_jj j, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    (((hd_j i).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
  simp only [FunLike.coe_sum, Finset.sum_apply, hb]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hswap : (fun y : Vec3 ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (single i 1)) y (single j 1)) =
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) y (single i 1) :=
    funext fun y ↦ snd_fderiv_symm_aux hφ2.contDiffAt j i
  rw [hswap]; exact snd_fderiv_symm_aux (hd_j j).contDiffAt i j

private lemma vecCurl_laplacian_aux {F : Vec3 → Vec3} (hF : ContDiff ℝ 3 F) (x : Vec3) :
    vecCurl (Δ F) x = Δ (vecCurl F) x := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hFi : ∀ k : Fin 3, ContDiff ℝ 3 (fun y ↦ F y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hcurl2 : ContDiff ℝ 2 (vecCurl F) := hF.vecCurl (by norm_num)
  have hlap_c : ∀ (k : Fin 3) (y : Vec3), Δ F y k = Δ (fun z ↦ F z k) y := fun k y ↦
    ((hF2.contDiffAt (x := y)).laplacian_CLM_comp_left (l := (proj k : Vec3 →L[ℝ] ℝ))).symm
  have hd_c : ∀ k j : Fin 3, ContDiff ℝ 2 (fun y ↦ fderiv ℝ (fun z ↦ F z k) y (single j 1)) :=
    fun k j ↦ ((hFi k).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  ext m
  have hlap_curl : Δ (vecCurl F) x m = Δ (fun y ↦ vecCurl F y m) x :=
    ((hcurl2.contDiffAt (x := x)).laplacian_CLM_comp_left (l := (proj m : Vec3 →L[ℝ] ℝ))).symm
  rw [vecCurl_apply, hlap_curl,
    show (fun y : Vec3 ↦ Δ F y (curlIndexPair m).2) =
      fun y ↦ Δ (fun z ↦ F z (curlIndexPair m).2) y from funext fun y ↦ hlap_c _ y,
    show (fun y : Vec3 ↦ Δ F y (curlIndexPair m).1) =
      fun y ↦ Δ (fun z ↦ F z (curlIndexPair m).1) y from funext fun y ↦ hlap_c _ y,
    fderiv_laplacian_comm_aux (hFi _) _, fderiv_laplacian_comm_aux (hFi _) _]
  have hfn_m : (fun y : Vec3 ↦ vecCurl F y m) =
      (fun y ↦ fderiv ℝ (fun z ↦ F z (curlIndexPair m).2) y (single (curlIndexPair m).1 1)) -
      (fun y ↦ fderiv ℝ (fun z ↦ F z (curlIndexPair m).1) y (single (curlIndexPair m).2 1)) :=
    funext fun y ↦ vecCurl_apply F y m
  have hsub_lap : ∀ {g₁ g₂ : Vec3 → ℝ}, ContDiff ℝ 2 g₁ → ContDiff ℝ 2 g₂ →
      Δ (g₁ - g₂) x = Δ g₁ x - Δ g₂ x := fun {g₁ g₂} hg₁ hg₂ ↦ by
    have hf_sub : fderiv ℝ (g₁ - g₂) = fderiv ℝ g₁ - fderiv ℝ g₂ := funext fun y ↦
      fderiv_sub (hg₁.differentiable (by norm_num) y) (hg₂.differentiable (by norm_num) y)
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
      hf_sub, fderiv_sub ((hg₁.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        ((hg₂.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x), map_sub]
  rw [hfn_m, hsub_lap (hd_c _ _) (hd_c _ _)]

private lemma contDiff_spatialConvection_aux {m n : WithTop ℕ∞} {a b : Vec3 → Vec3}
    (ha : ContDiff ℝ m a) (hb : ContDiff ℝ n b) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (spatialConvection a b) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
    ha.inner ℝ (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hb).gradient_right hmn))

private lemma contDiff_uncurry_vecCurl_aux {m n : WithTop ℕ∞} {u : Vec3 → ℝ → Vec3}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry fun y s ↦ vecCurl (fun z ↦ u z s) y) := by
  have heq : (Function.uncurry fun y s ↦ vecCurl (fun z ↦ u z s) y) =
      fun w : Vec3 × ℝ ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        fderiv ℝ (fun z : Vec3 × ℝ ↦ Function.uncurry u z (curlIndexPair j).2) w
          (single (curlIndexPair j).1 1, 0) -
        fderiv ℝ (fun z : Vec3 × ℝ ↦ Function.uncurry u z (curlIndexPair j).1) w
          (single (curlIndexPair j).2 1, 0) := by
    ext ⟨y₀, s₀⟩ j
    have hn1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hmn
    have hdiff : DifferentiableAt ℝ (Function.uncurry u) (y₀, s₀) :=
      hu.differentiable (by intro h0; rw [h0] at hn1; exact absurd hn1 (by decide)) (y₀, s₀)
    have hslice : ∀ k i : Fin 3, fderiv ℝ (fun y : Vec3 ↦ u y s₀ k) y₀ (single i 1) =
        fderiv ℝ (fun z : Vec3 × ℝ ↦ Function.uncurry u z k) (y₀, s₀) (single i 1, 0) := by
      intro k i
      have hf : HasFDerivAt (fun z : Vec3 × ℝ ↦ Function.uncurry u z k)
          (fderiv ℝ (fun z : Vec3 × ℝ ↦ Function.uncurry u z k) (y₀, s₀)) (y₀, s₀) :=
        ((proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp (y₀, s₀) hdiff).hasFDerivAt
      have hcomp := hf.comp y₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) y₀ s₀)
      have hfn : (fun z : Vec3 × ℝ ↦ Function.uncurry u z k) ∘ (fun y : Vec3 ↦ (y, s₀)) =
          fun y : Vec3 ↦ u y s₀ k := rfl
      rw [hfn] at hcomp; rw [hcomp.fderiv]; rfl
    simp only [Function.uncurry_apply_pair, vecCurl_apply,
      hslice (curlIndexPair j).2 (curlIndexPair j).1,
      hslice (curlIndexPair j).1 (curlIndexPair j).2]
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr
    fun j ↦ ((((proj (curlIndexPair j).2 : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right
      hmn).clm_apply contDiff_const).sub
      ((((proj (curlIndexPair j).1 : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right
      hmn).clm_apply contDiff_const))

private lemma contDiff_uncurry_iterated_vecCurl_aux {k j : ℕ} {u : Vec3 → ℝ → Vec3}
    (hu : ContDiff ℝ ((k : WithTop ℕ∞) + 2) (Function.uncurry u)) (hj : j ≤ k) :
    ContDiff ℝ (((k - j : ℕ) : WithTop ℕ∞) + 2)
      (Function.uncurry fun y s ↦ vecCurl^[j] (fun z ↦ u z s) y) := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    have hstep : (((k - (j + 1) : ℕ) : WithTop ℕ∞) + 2) + 1 ≤
        (((k - j : ℕ) : WithTop ℕ∞) + 2) := by
      have hnat : (k - (j + 1)) + 2 + 1 = (k - j) + 2 := by omega
      exact_mod_cast hnat.le
    have hcd := contDiff_uncurry_vecCurl_aux (ih (Nat.le_of_succ_le hj)) hstep
    have heq : (Function.uncurry fun y s ↦ vecCurl^[j + 1] (fun z ↦ u z s) y) =
        (Function.uncurry fun y s ↦ vecCurl (fun z ↦ vecCurl^[j] (fun w ↦ u w s) z) y) := by
      ext ⟨y, s⟩ m; simp [Function.iterate_succ_apply']
    rwa [heq]

private lemma deriv_fderiv_comm_aux {u : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) (k i : Fin 3) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ u y s k) x (single i 1))
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t k) x (single i 1)) t := by
  let g : Vec3 × ℝ → ℝ := fun w ↦ Function.uncurry u w k
  let ei : Vec3 × ℝ := (single i (1 : ℝ), (0 : ℝ))
  let et : Vec3 × ℝ := ((0 : Vec3), (1 : ℝ))
  have hg : ContDiffAt ℝ 2 g (x, t) := (proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (x, t) hu
  have hg_ev : ∀ᶠ w in 𝓝 (x, t), DifferentiableAt ℝ (Function.uncurry u) w :=
    (hu.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hgs_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ g (x, s) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hg_ev).mono fun s hs ↦
      (proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp (x, s) hs
  have hgy_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (Function.uncurry u) (y, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hg_ev
  have hfg' : DifferentiableAt ℝ (fderiv ℝ g) (x, t) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have htime_eq : (fun s ↦ fderiv ℝ (fun y ↦ u y s k) x (single i 1)) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ g (x, s) ei :=
    hgs_ev.mono fun s hs ↦ by
      have hcomp := hs.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
      have hfn : g ∘ (fun y : Vec3 ↦ (y, s)) = fun y : Vec3 ↦ u y s k := rfl
      rw [hfn] at hcomp; dsimp only; rw [hcomp.fderiv]; rfl
  have hhd_rhs : HasDerivAt (fun s ↦ fderiv ℝ g (x, s) ei)
      (fderiv ℝ (fderiv ℝ g) (x, t) et ei) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ (x, s)) et t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h3 := (hfg'.hasFDerivAt.clm_apply (hasFDerivAt_const ei (x, t))).comp_hasDerivAt t h2
    have hfn : (fun w ↦ fderiv ℝ g w ei) ∘ (fun s : ℝ ↦ (x, s)) =
        fun s ↦ fderiv ℝ g (x, s) ei := rfl
    rw [hfn] at h3; simpa using h3
  have hspace_eq : (fun y ↦ deriv (fun s ↦ u y s) t k) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g (y, t) et :=
    hgy_ev.mono fun y hy ↦ by
      dsimp only
      have hcurve : HasDerivAt (fun s : ℝ ↦ (y, s)) et t :=
        (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
      have hu_y : HasDerivAt (fun s ↦ u y s) (fderiv ℝ (Function.uncurry u) (y, t) et) t :=
        hy.hasFDerivAt.comp_hasDerivAt t hcurve
      have hg_y : HasDerivAt (fun s ↦ g (y, s)) (fderiv ℝ g (y, t) et) t :=
        ((proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp (y, t) hy).hasFDerivAt.comp_hasDerivAt
          t hcurve
      have hproj : HasDerivAt (fun s ↦ u y s k)
          ((proj k : Vec3 →L[ℝ] ℝ) (fderiv ℝ (Function.uncurry u) (y, t) et)) t :=
        (proj k : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu_y
      rw [hu_y.deriv]; exact hproj.unique hg_y
  have hfderiv_y : fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t k) x (single i 1) =
      fderiv ℝ (fderiv ℝ g) (x, t) ei et := by
    rw [hspace_eq.fderiv_eq]
    have hcomp := (hfg'.hasFDerivAt.clm_apply (hasFDerivAt_const et (x, t))).comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    have hfn : (fun w ↦ fderiv ℝ g w et) ∘ (fun y : Vec3 ↦ (y, t)) =
        fun y : Vec3 ↦ fderiv ℝ g (y, t) et := rfl
    rw [hfn] at hcomp; rw [hcomp.fderiv]; simp [ei, et]
  rw [hfderiv_y, ← hg.isSymmSndFDerivAt (by simp) et ei]
  exact hhd_rhs.congr_of_eventuallyEq htime_eq

private lemma deriv_vecCurl_comm_aux {u : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ vecCurl (fun y ↦ u y s) x) t =
      vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x := by
  have hcomp : ∀ m : Fin 3, HasDerivAt (fun s ↦ vecCurl (fun y ↦ u y s) x m)
      (vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x m) t := fun m ↦ by
    simpa only [vecCurl_apply] using
      (deriv_fderiv_comm_aux hu (curlIndexPair m).2 (curlIndexPair m).1).fun_sub
        (deriv_fderiv_comm_aux hu (curlIndexPair m).1 (curlIndexPair m).2)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    (hcomp m).smul_const (single m (1 : ℝ))
  have hlhs : (fun s ↦ ∑ m : Fin 3, vecCurl (fun y ↦ u y s) x m • single m (1 : ℝ)) =
      fun s ↦ vecCurl (fun y ↦ u y s) x := by ext s i; simp [Pi.single_apply]
  have hrhs : (∑ m : Fin 3, vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x m • single m (1 : ℝ)) =
      vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x := by ext i; simp [Pi.single_apply]
  rw [hlhs, hrhs] at hsum; exact hsum.deriv

/-! ### 2. Lamb vector identity -/

section LambIdentity
/-- **Lamb vector identity (pointwise differentiable form).** If $u : \mathbb{R}^3 \to \mathbb{R}^3$
is Fréchet differentiable at $x \in \mathbb{R}^3$, then
$(u \cdot \nabla) u(x) = \frac{1}{2} \nabla (\|u\|^2)(x) - u(x) \times (\nabla \times u)(x)$. -/
theorem spatialConvection_self_eq_half_gradient_norm_sq_sub_cross_of_differentiableAt
    {u : Vec3 → Vec3} {x : Vec3} (hu : DifferentiableAt ℝ u x) :
    spatialConvection u u x =
      (1 / 2 : ℝ) • ∇ (fun y ↦ ‖u y‖ ^ 2) x -
        TauCeti.euclideanCrossProduct (u x) (vecCurl u x) := by
  have hnorm_sq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ ∑ k : Fin 3, (u y k) ^ 2 := funext fun y ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hgrad_norm : ∀ i : Fin 3, ∇ (fun y ↦ ‖u y‖ ^ 2) x i =
      2 * ∑ k : Fin 3, u x k * fderiv ℝ (fun y ↦ u y k) x (single i 1) := fun i ↦ by
    have hhd := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (coord_diffAt_aux hu k).hasFDerivAt.pow 2
    rw [grad_apply_eq_fderiv_single_aux, hnorm_sq, hhd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum, smul_apply, smul_eq_mul,
      nsmul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by norm_num; ring
  ext m
  rw [spatialConvection_coord_sum_aux, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    hgrad_norm m, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    euclideanCrossProduct_apply_zero, euclideanCrossProduct_apply_one,
    euclideanCrossProduct_apply_two, vecCurl_apply, curlIndexPair_zero,
    curlIndexPair_one, curlIndexPair_two] <;> ring

/-- **Lamb vector identity.** For every continuously differentiable vector field
$u : \mathbb{R}^3 \to \mathbb{R}^3$ and every $x \in \mathbb{R}^3$,
$(u \cdot \nabla) u(x) = \frac{1}{2} \nabla (\|u\|^2)(x) - u(x) \times (\nabla \times u)(x)$. -/
theorem spatialConvection_self_eq_half_gradient_norm_sq_sub_cross
    {u : Vec3 → Vec3} (hu : ContDiff ℝ 1 u) (x : Vec3) :
    spatialConvection u u x =
      (1 / 2 : ℝ) • ∇ (fun y ↦ ‖u y‖ ^ 2) x -
        TauCeti.euclideanCrossProduct (u x) (vecCurl u x) :=
  spatialConvection_self_eq_half_gradient_norm_sq_sub_cross_of_differentiableAt
    (hu.differentiable one_ne_zero x)
end LambIdentity

/-! ### 3. Curl of self-convection (vortex-stretching / advection) identity -/

section CurlConvection
/-- **General curl of self-convection identity.** For every $C^2$ vector field
$u : \mathbb{R}^3 \to \mathbb{R}^3$ and every $x \in \mathbb{R}^3$,
$\nabla \times ((u \cdot \nabla) u)(x) = (u \cdot \nabla)(\nabla \times u)(x) -
((\nabla \times u) \cdot \nabla) u(x) + (\mathrm{div}\, u)(x) (\nabla \times u)(x)$. -/
theorem vecCurl_spatialConvection_self_general {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 2 u) (x : Vec3) :
    vecCurl (spatialConvection u u) x =
      spatialConvection u (vecCurl u) x - spatialConvection (vecCurl u) u x +
        spatialDiv u x • vecCurl u x := by
  have hcoord : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ u y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hu
  have hdu : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) x :=
    fun k ↦ (hcoord k).differentiable (by norm_num) x
  have hD : ∀ k j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z k) y (single j 1)) x := fun k j ↦
    (((hcoord k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero x
  have hsymm : ∀ k i j : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z k) y (single j 1)) x (single i 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z k) y (single i 1)) x (single j 1) :=
    fun k i j ↦ snd_fderiv_symm_aux (hcoord k).contDiffAt i j
  have hconv_d : ∀ k i : Fin 3, fderiv ℝ (fun y ↦ spatialConvection u u y k) x (single i 1) =
      ∑ j : Fin 3, (fderiv ℝ (fun y ↦ u y j) x (single i 1) *
          fderiv ℝ (fun z ↦ u z k) x (single j 1) +
        u x j * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z k) y (single j 1)) x (single i 1)) := by
    intro k i
    have hfun : (fun y ↦ spatialConvection u u y k) =
        fun y ↦ ∑ j : Fin 3, u y j * fderiv ℝ (fun z ↦ u z k) y (single j 1) :=
      funext fun y ↦ spatialConvection_coord_sum_aux u u y k
    have hhd : HasFDerivAt (fun y ↦ spatialConvection u u y k)
        (∑ j : Fin 3, (u x j • fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z k) y (single j 1)) x +
          fderiv ℝ (fun z ↦ u z k) x (single j 1) • fderiv ℝ (fun y ↦ u y j) x)) x := by
      rw [hfun]; exact HasFDerivAt.fun_sum fun j _ ↦ (hdu j).hasFDerivAt.mul (hD k j).hasFDerivAt
    rw [hhd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcurl_d : ∀ m j : Fin 3, fderiv ℝ (fun y ↦ vecCurl u y m) x (single j 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z (curlIndexPair m).2) y
          (single (curlIndexPair m).1 1)) x (single j 1) -
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z (curlIndexPair m).1) y
          (single (curlIndexPair m).2 1)) x (single j 1) := fun m j ↦ by
    rw [show (fun y ↦ vecCurl u y m) = fun y ↦
        fderiv ℝ (fun z ↦ u z (curlIndexPair m).2) y (single (curlIndexPair m).1 1) -
        fderiv ℝ (fun z ↦ u z (curlIndexPair m).1) y (single (curlIndexPair m).2 1) from
      funext fun y ↦ vecCurl_apply u y m,
      fderiv_fun_sub (hD (curlIndexPair m).2 (curlIndexPair m).1)
        (hD (curlIndexPair m).1 (curlIndexPair m).2)]; rfl
  ext m
  rw [vecCurl_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    hconv_d, hconv_d, spatialConvection_coord_sum_aux, spatialConvection_coord_sum_aux,
    spatialDiv_apply]
  simp_rw [hcurl_d]
  fin_cases m
  · simp only [Fin.zero_eta, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
      Fin.sum_univ_three, vecCurl_apply]
    rw [hsymm 2 1 0, hsymm 2 1 1, hsymm 2 1 2, hsymm 1 2 0, hsymm 1 2 1, hsymm 1 2 2]; ring
  · simp only [Fin.mk_one, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
      Fin.sum_univ_three, vecCurl_apply]
    rw [hsymm 0 2 0, hsymm 0 2 1, hsymm 0 2 2, hsymm 2 0 0, hsymm 2 0 1, hsymm 2 0 2]; ring
  · simp only [Fin.reduceFinMk, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
      Fin.sum_univ_three, vecCurl_apply]
    rw [hsymm 1 0 0, hsymm 1 0 1, hsymm 1 0 2, hsymm 0 1 0, hsymm 0 1 1, hsymm 0 1 2]; ring

/-- **Incompressible curl of self-convection identity.** If $u : \mathbb{R}^3 \to \mathbb{R}^3$ is
$C^2$ and $\mathrm{div}\, u(x) = 0$, then
$\nabla \times ((u \cdot \nabla) u)(x) = (u \cdot \nabla)(\nabla \times u)(x) -
((\nabla \times u) \cdot \nabla) u(x)$. -/
theorem vecCurl_spatialConvection_self {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 2 u) {x : Vec3} (hdiv : spatialDiv u x = 0) :
    vecCurl (spatialConvection u u) x =
      spatialConvection u (vecCurl u) x - spatialConvection (vecCurl u) u x := by
  rw [vecCurl_spatialConvection_self_general hu x, hdiv, zero_smul, add_zero]
end CurlConvection

/-! ### 4. Classical 3D incompressible Navier–Stokes predicate and bridge -/

section ClassicalNS3D
/-- Classical 3D incompressible Navier–Stokes solution $(u, p)$ on $\mathbb{R}^3 \times I$ with
strictly positive density $\rho > 0$ and kinematic viscosity $\nu \in \mathbb{R}$, satisfying
$\mathrm{div}\, u(\cdot, t) = 0$ and
$\partial_t u + (u \cdot \nabla) u - \nu \Delta u = -\rho^{-1} \nabla p$ pointwise on
$\mathbb{R}^3 \times I$. The strict positivity guard $0 < \rho$ prevents degeneration of
`ρ⁻¹` via `0⁻¹ = 0`. -/
@[expose] def IsClassicalNavierStokes3D (ρ ν : ℝ) (I : Set ℝ)
    (u : Vec3 → ℝ → Vec3) (p : Vec3 → ℝ → ℝ) : Prop :=
  0 < ρ ∧ (∀ t ∈ I, ContDiff ℝ 2 (fun x ↦ u x t) ∧ (∀ x, spatialDiv (fun y ↦ u y t) x = 0) ∧
      Differentiable ℝ (fun x ↦ p x t)) ∧
    ∀ x, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      deriv (fun s ↦ u x s) t + spatialConvection (fun y ↦ u y t) (fun y ↦ u y t) x -
        ν • Δ (fun y ↦ u y t) x = -(ρ⁻¹ • ∇ (fun y ↦ p y t) x)

lemma isClassicalNavierStokes3D_def (ρ ν : ℝ) (I : Set ℝ)
    (u : Vec3 → ℝ → Vec3) (p : Vec3 → ℝ → ℝ) :
    IsClassicalNavierStokes3D ρ ν I u p =
      (0 < ρ ∧ (∀ t ∈ I, ContDiff ℝ 2 (fun x ↦ u x t) ∧
          (∀ x, spatialDiv (fun y ↦ u y t) x = 0) ∧ Differentiable ℝ (fun x ↦ p x t)) ∧
        ∀ x, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          deriv (fun s ↦ u x s) t + spatialConvection (fun y ↦ u y t) (fun y ↦ u y t) x -
            ν • Δ (fun y ↦ u y t) x = -(ρ⁻¹ • ∇ (fun y ↦ p y t) x)) := rfl

@[grind =] lemma isClassicalNavierStokes3D_iff {ρ ν : ℝ} {I : Set ℝ}
    {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} :
    IsClassicalNavierStokes3D ρ ν I u p ↔
      0 < ρ ∧ (∀ t ∈ I, ContDiff ℝ 2 (fun x ↦ u x t) ∧
          (∀ x, spatialDiv (fun y ↦ u y t) x = 0) ∧ Differentiable ℝ (fun x ↦ p x t)) ∧
        ∀ x, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          deriv (fun s ↦ u x s) t + spatialConvection (fun y ↦ u y t) (fun y ↦ u y t) x -
            ν • Δ (fun y ↦ u y t) x = -(ρ⁻¹ • ∇ (fun y ↦ p y t) x) := Iff.rfl

section Projections
variable {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
/-- Positivity of the fluid density $\rho > 0$ from `IsClassicalNavierStokes3D`. -/
theorem IsClassicalNavierStokes3D.pos_rho (h : IsClassicalNavierStokes3D ρ ν I u p) : 0 < ρ := h.1

/-- Spatial $C^2$ regularity of each time slice $u(\cdot, t)$ for $t \in I$. -/
theorem IsClassicalNavierStokes3D.contDiff_space (h : IsClassicalNavierStokes3D ρ ν I u p)
    {t : ℝ} (ht : t ∈ I) : ContDiff ℝ 2 (fun x ↦ u x t) := (h.2.1 t ht).1

/-- Pointwise divergence-freeness $\mathrm{div}\, u(\cdot, t)(x) = 0$ for $t \in I$. -/
theorem IsClassicalNavierStokes3D.spatialDiv_eq_zero (h : IsClassicalNavierStokes3D ρ ν I u p)
    {t : ℝ} (ht : t ∈ I) (x : Vec3) : spatialDiv (fun y ↦ u y t) x = 0 := (h.2.1 t ht).2.1 x

/-- Spatial differentiability of the pressure slice $p(\cdot, t)$ for $t \in I$. -/
theorem IsClassicalNavierStokes3D.differentiable_pressure (h : IsClassicalNavierStokes3D ρ ν I u p)
    {t : ℝ} (ht : t ∈ I) : Differentiable ℝ (fun x ↦ p x t) := (h.2.1 t ht).2.2

/-- Temporal differentiability of $s \mapsto u(x, s)$ at $t \in I$. -/
theorem IsClassicalNavierStokes3D.differentiableAt_time (h : IsClassicalNavierStokes3D ρ ν I u p)
    (x : Vec3) {t : ℝ} (ht : t ∈ I) : DifferentiableAt ℝ (fun s ↦ u x s) t := (h.2.2 x t ht).1

/-- Pointwise momentum balance equation at $(x, t)$ for $t \in I$. -/
theorem IsClassicalNavierStokes3D.momentum_eq (h : IsClassicalNavierStokes3D ρ ν I u p)
    (x : Vec3) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ u x s) t + spatialConvection (fun y ↦ u y t) (fun y ↦ u y t) x -
      ν • Δ (fun y ↦ u y t) x = -(ρ⁻¹ • ∇ (fun y ↦ p y t) x) := (h.2.2 x t ht).2
end Projections

/-- Restriction of a classical 3D incompressible Navier–Stokes solution from $I_2$ to a subset
$I_1 \subseteq I_2$. -/
theorem IsClassicalNavierStokes3D.mono {ρ ν : ℝ} {I₁ I₂ : Set ℝ}
    {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (h : IsClassicalNavierStokes3D ρ ν I₂ u p) (hsub : I₁ ⊆ I₂) :
    IsClassicalNavierStokes3D ρ ν I₁ u p :=
  ⟨h.1, fun t ht ↦ h.2.1 t (hsub ht), fun x t ht ↦ h.2.2 x t (hsub ht)⟩

/-- Equivalence between `IsClassicalNavierStokes3D` with density $\rho > 0$ and the coordinate-free
`IsClassicalNavierStokesOn` on $I \times \mathbb{R}^3$ with zero body force and kinematic pressure
$\pi(t, x) = \rho^{-1} p(x, t)$. -/
theorem isClassicalNavierStokes3D_iff_isClassicalNavierStokesOn {ρ ν : ℝ} (hρ : 0 < ρ)
    (I : Set ℝ) (u : Vec3 → ℝ → Vec3) (p : Vec3 → ℝ → ℝ) :
    IsClassicalNavierStokes3D ρ ν I u p ↔
      IsClassicalNavierStokesOn ν 0 I Set.univ (fun z ↦ u z.2 z.1) (fun z ↦ ρ⁻¹ * p z.2 z.1) := by
  rw [isClassicalNavierStokes3D_iff, isClassicalNavierStokesOn_iff]
  have hgrad : ∀ (t : ℝ) (x : Vec3), ∇ (fun y ↦ ρ⁻¹ * p y t) x = ρ⁻¹ • ∇ (fun y ↦ p y t) x :=
    fun t x ↦ by
      simpa [Pi.smul_def, smul_eq_mul] using
        TauCeti.gradient_const_smul (f := fun y ↦ p y t) (x := x) ρ⁻¹
  constructor
  · rintro ⟨_, hspace, hmom⟩ t ht
    obtain ⟨hcd, hdiv, hp⟩ := hspace t ht
    have hdiff : Differentiable ℝ (fun x ↦ u x t) := hcd.differentiable (by norm_num)
    refine ⟨hcd.contDiffOn, ?_, ((differentiable_const ρ⁻¹).mul hp).differentiableOn, ?_⟩
    · rw [isClassicalDivergenceFreeOn_iff]
      exact ⟨hdiff.differentiableOn, fun x _ ↦
        (spatialDiv_eq_pointwiseDiv_aux (hdiff x)).symm.trans (hdiv x)⟩
    · intro x _; obtain ⟨hdt, heq⟩ := hmom x t ht; refine ⟨hdt, ?_⟩
      change deriv (fun s ↦ u x s) t +
          directionalConvection (fun y ↦ u y t) (fun y ↦ u y t) x -
          ν • Δ (fun y ↦ u y t) x + ∇ (fun y ↦ ρ⁻¹ * p y t) x = 0
      rw [← spatialConvection_eq_directionalConvection_aux (hdiff x), hgrad t x,
        add_eq_zero_iff_eq_neg]; exact heq
  · intro h; refine ⟨hρ, fun t ht ↦ ?_, fun x t ht ↦ ?_⟩
    · obtain ⟨hcdOn, hdivOn, hpOn, _⟩ := h t ht
      have hcd : ContDiff ℝ 2 (fun x ↦ u x t) := contDiffOn_univ.mp hcdOn
      have hdiff : Differentiable ℝ (fun x ↦ u x t) := hcd.differentiable (by norm_num)
      refine ⟨hcd, fun x ↦ (spatialDiv_eq_pointwiseDiv_aux (hdiff x)).trans
        ((isClassicalDivergenceFreeOn_iff.mp hdivOn).2 x (mem_univ x)), ?_⟩
      rw [show (fun x ↦ p x t) = fun x ↦ ρ * (ρ⁻¹ * p x t) from funext fun x ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]]
      exact (differentiable_const ρ).mul (differentiableOn_univ.mp hpOn)
    · obtain ⟨hcdOn, _, _, hmom⟩ := h t ht
      have hdiff : Differentiable ℝ (fun x ↦ u x t) :=
        (contDiffOn_univ.mp hcdOn).differentiable (by norm_num)
      obtain ⟨hdt, heq⟩ := hmom x (mem_univ x); refine ⟨hdt, ?_⟩
      change deriv (fun s ↦ u x s) t +
          directionalConvection (fun y ↦ u y t) (fun y ↦ u y t) x -
          ν • Δ (fun y ↦ u y t) x + ∇ (fun y ↦ ρ⁻¹ * p y t) x = 0 at heq
      rw [← spatialConvection_eq_directionalConvection_aux (hdiff x), hgrad t x,
        add_eq_zero_iff_eq_neg] at heq; exact heq
end ClassicalNS3D

/-! ### 5. Vorticity equation and higher-order iterated-curl evolution -/

section VorticityEvolution
/-- **Pressure elimination under spatial curl.** Taking the curl of the 3D incompressible
Navier–Stokes momentum equation annihilates the pressure gradient $-\rho^{-1} \nabla p$, yielding
$-\partial_t (\nabla \times u)(x, t) = \nabla \times ((u \cdot \nabla) u - \nu \Delta u)(x, t)$. -/
theorem neg_timeDeriv_vecCurl_eq_vecCurl_convectiveViscous
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    -deriv (fun s ↦ vecCurl (fun y ↦ u y s) x) t =
      vecCurl (fun y ↦ spatialConvection (fun z ↦ u z t) (fun z ↦ u z t) y -
        ν • Δ (fun z ↦ u z t) y) x := by
  have hdt_eq : (fun y ↦ -deriv (fun s ↦ u y s) t) = fun y ↦
      (spatialConvection (fun z ↦ u z t) (fun z ↦ u z t) y -
        ν • Δ (fun z ↦ u z t) y) + ρ⁻¹ • ∇ (fun z ↦ p z t) y := by
    ext y i
    have hmom := congr_arg (fun v : Vec3 ↦ v i) (hns.momentum_eq y ht)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul] at hmom ⊢; linarith
  have hcd : DifferentiableAt ℝ (fun y ↦ spatialConvection (fun z ↦ u z t) (fun z ↦ u z t) y) x :=
    (contDiff_spatialConvection_aux (hu_space.of_le (by norm_num)) hu_space
      (m := 2) (by norm_num)).differentiable (by norm_num) x
  have hld : DifferentiableAt ℝ (fun y ↦ ν • Δ (fun z ↦ u z t) y) x :=
    ((hu_space.laplacian (m := 1) (by norm_num)).differentiable one_ne_zero x).const_smul ν
  have hgd : DifferentiableAt ℝ (fun y ↦ ρ⁻¹ • ∇ (fun z ↦ p z t) y) x :=
    ((hp_space.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x).const_smul ρ⁻¹
  calc -deriv (fun s ↦ vecCurl (fun y ↦ u y s) x) t
      = -vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x := by rw [deriv_vecCurl_comm_aux hu_joint]
    _ = vecCurl (fun y ↦ -deriv (fun s ↦ u y s) t) x := (vecCurl_neg_aux _ x).symm
    _ = vecCurl (fun y ↦ (spatialConvection (fun z ↦ u z t) (fun z ↦ u z t) y -
          ν • Δ (fun z ↦ u z t) y) + ρ⁻¹ • ∇ (fun z ↦ p z t) y) x := by rw [hdt_eq]
    _ = vecCurl (fun y ↦ spatialConvection (fun z ↦ u z t) (fun z ↦ u z t) y -
          ν • Δ (fun z ↦ u z t) y) x + vecCurl (fun y ↦ ρ⁻¹ • ∇ (fun z ↦ p z t) y) x :=
        vecCurl_add_aux (hcd.sub hld) hgd
    _ = vecCurl (fun y ↦ spatialConvection (fun z ↦ u z t) (fun z ↦ u z t) y -
          ν • Δ (fun z ↦ u z t) y) x := by
        rw [vecCurl_smul_aux, vecCurl_gradient_zero_aux hp_space.contDiffAt, smul_zero, add_zero]

private lemma vorticity_eq_curl_conv_aux
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ vecCurl (fun y ↦ u y s) x) t +
      vecCurl (fun y ↦ spatialConvection (fun z ↦ u z t) (fun z ↦ u z t) y) x =
      ν • Δ (vecCurl (fun y ↦ u y t)) x := by
  have hneg := neg_timeDeriv_vecCurl_eq_vecCurl_convectiveViscous hns ht hu_space hp_space hu_joint
  have hcd : DifferentiableAt ℝ (fun y ↦ spatialConvection (fun z ↦ u z t) (fun z ↦ u z t) y) x :=
    (contDiff_spatialConvection_aux (hu_space.of_le (by norm_num)) hu_space
      (m := 2) (by norm_num)).differentiable (by norm_num) x
  have hld : DifferentiableAt ℝ (fun y ↦ ν • Δ (fun z ↦ u z t) y) x :=
    ((hu_space.laplacian (m := 1) (by norm_num)).differentiable one_ne_zero x).const_smul ν
  rw [vecCurl_sub_aux hcd hld, vecCurl_smul_aux, vecCurl_laplacian_aux hu_space x] at hneg
  ext i; have hi := congr_arg (fun v : Vec3 ↦ v i) hneg
  simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hi ⊢; linarith

/-- **Three-dimensional incompressible vorticity equation.** Under `IsClassicalNavierStokes3D`
with $C^3$ spatial velocity slice, $C^2$ pressure slice, and joint $C^2$ regularity of $u$ at
$(x, t)$, the vorticity $\omega = \nabla \times u$ satisfies
$\partial_t \omega + (u \cdot \nabla)\omega - (\omega \cdot \nabla) u = \nu \Delta \omega$. -/
theorem vorticity_equation_three
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ vecCurl (fun y ↦ u y s) x) t +
      spatialConvection (fun y ↦ u y t) (vecCurl (fun y ↦ u y t)) x -
      spatialConvection (vecCurl (fun y ↦ u y t)) (fun y ↦ u y t) x =
      ν • Δ (vecCurl (fun y ↦ u y t)) x := by
  have hbase := vorticity_eq_curl_conv_aux hns ht hu_space hp_space hu_joint
  rw [vecCurl_spatialConvection_self (hu_space.of_le (by norm_num))
    (hns.spatialDiv_eq_zero ht x)] at hbase
  simpa only [add_sub_assoc] using hbase

/-- **Iterated-curl evolution equation.** For every $k \ge 1$ and classical 3D incompressible
Navier–Stokes solution $(u, p)$ with $u \in C^{k+2}(\mathbb{R}^3 \times \mathbb{R})$ and
$p(\cdot, t) \in C^{k+1}(\mathbb{R}^3)$, the $k$-fold spatial curl $(\nabla \times)^k u$ satisfies
$\partial_t ((\nabla \times)^k u) + (\nabla \times)^k ((u \cdot \nabla) u) =
\nu \Delta ((\nabla \times)^k u)$. -/
theorem iteratedVecCurl_evolution {k : ℕ} (hk : 1 ≤ k)
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {t : ℝ} (ht : t ∈ I)
    (hu : ContDiff ℝ ((k : WithTop ℕ∞) + 2) (Function.uncurry u))
    (hp : ContDiff ℝ ((k : WithTop ℕ∞) + 1) (fun x ↦ p x t)) (x : Vec3) :
    deriv (fun s ↦ vecCurl^[k] (fun y ↦ u y s) x) t +
      vecCurl^[k] (fun y ↦ spatialConvection (fun z ↦ u z t) (fun z ↦ u z t) y) x =
      ν • Δ (vecCurl^[k] (fun y ↦ u y t)) x := by
  have hu_space : ContDiff ℝ ((k : WithTop ℕ∞) + 2) (fun y ↦ u y t) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  have hconv_cd : ContDiff ℝ ((k : WithTop ℕ∞) + 1)
      (fun y ↦ spatialConvection (fun z ↦ u z t) (fun z ↦ u z t) y) :=
    contDiff_spatialConvection_aux
      (hu_space.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2))) hu_space
      (by exact_mod_cast (by omega : k + 1 + 1 ≤ k + 2))
  have hiter_conv : ∀ m : ℕ, m ≤ k → ContDiff ℝ (((k - m : ℕ) : WithTop ℕ∞) + 1)
      (vecCurl^[m] (fun z ↦ spatialConvection (fun w ↦ u w t) (fun w ↦ u w t) z)) := by
    intro m hm; induction m with
    | zero => simpa using hconv_cd
    | succ m ihm =>
      have hle : (((k - (m + 1) : ℕ) : WithTop ℕ∞) + 1) + 1 ≤
          (((k - m : ℕ) : WithTop ℕ∞) + 1) := by norm_cast; omega
      simpa only [Function.iterate_succ_apply'] using (ihm (Nat.le_of_succ_le hm)).vecCurl hle
  have hstep : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ y : Vec3,
      deriv (fun s ↦ vecCurl^[j] (fun z ↦ u z s) y) t +
        vecCurl^[j] (fun z ↦ spatialConvection (fun w ↦ u w t) (fun w ↦ u w t) z) y =
        ν • Δ (vecCurl^[j] (fun z ↦ u z t)) y := by
    intro j hj; induction j with
    | zero => omega
    | succ j ih =>
      intro hjk y; by_cases hj0 : j = 0
      · subst hj0; simp only [zero_add, Function.iterate_one]
        exact vorticity_eq_curl_conv_aux hns ht (hu_space.of_le (by norm_cast; omega))
          (hp.of_le (by norm_cast; omega)) (hu.of_le (by norm_cast; omega)).contDiffAt
      · have hih := ih (Nat.pos_of_ne_zero hj0) (Nat.le_of_succ_le hjk)
        have hUj_cd := contDiff_uncurry_iterated_vecCurl_aux hu (Nat.le_of_succ_le hjk)
        have hUj_joint : ContDiffAt ℝ 2
            (Function.uncurry fun z s ↦ vecCurl^[j] (fun w ↦ u w s) z) (y, t) :=
          (hUj_cd.of_le (by norm_cast; omega)).contDiffAt
        have hUj_space : ContDiff ℝ 3 (vecCurl^[j] (fun w ↦ u w t)) :=
          (hUj_cd.comp (contDiff_id.prodMk (contDiff_const (c := t)))).of_le
            (by norm_cast; omega)
        have hconv_j : ContDiff ℝ 1 (vecCurl^[j]
            (fun z ↦ spatialConvection (fun w ↦ u w t) (fun w ↦ u w t) z)) :=
          (hiter_conv j (Nat.le_of_succ_le hjk)).of_le (by norm_cast; omega)
        have hdt_fn : (fun z ↦ deriv (fun s ↦ vecCurl^[j] (fun w ↦ u w s) z) t) = fun z ↦
            ν • Δ (vecCurl^[j] (fun w ↦ u w t)) z -
              vecCurl^[j] (fun w ↦ spatialConvection (fun r ↦ u r t) (fun r ↦ u r t) w) z := by
          ext z i; have hz := congr_arg (fun v : Vec3 ↦ v i) (hih z)
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hz ⊢; linarith
        have hlap_d : DifferentiableAt ℝ (fun z ↦ ν • Δ (vecCurl^[j] (fun w ↦ u w t)) z) y :=
          ((hUj_space.laplacian (m := 1) (by norm_num)).differentiable one_ne_zero y).const_smul ν
        have hcomm : deriv (fun s ↦ vecCurl^[j + 1] (fun z ↦ u z s) y) t =
            vecCurl (fun z ↦ deriv (fun s ↦ vecCurl^[j] (fun w ↦ u w s) z) t) y := by
          simpa only [Function.iterate_succ_apply'] using deriv_vecCurl_comm_aux hUj_joint
        rw [hcomm, hdt_fn, vecCurl_sub_aux hlap_d (hconv_j.differentiable one_ne_zero y),
          vecCurl_smul_aux, vecCurl_laplacian_aux hUj_space y]
        simp only [Function.iterate_succ_apply']; exact sub_add_cancel _ _
  exact hstep k hk le_rfl x
end VorticityEvolution

/-! ### 6. Canonical 3D shear-flow solutions and positive/negative witnesses -/

section ShearFlows
/-- Planar 3D shear velocity field $u(x, t) = (0, f(x_0, t), 0)$ driven by a scalar profile
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
@[expose] def shearVel3D (f : ℝ → ℝ → ℝ) (x : Vec3) (t : ℝ) : Vec3 :=
  WithLp.toLp 2 ![0, f (x 0) t, 0]

lemma shearVel3D_def (f : ℝ → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    shearVel3D f x t = WithLp.toLp 2 ![0, f (x 0) t, 0] := rfl

@[simp, grind =] lemma shearVel3D_apply_zero (f : ℝ → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    shearVel3D f x t 0 = 0 := rfl

@[simp, grind =] lemma shearVel3D_apply_one (f : ℝ → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    shearVel3D f x t 1 = f (x 0) t := rfl

@[simp, grind =] lemma shearVel3D_apply_two (f : ℝ → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    shearVel3D f x t 2 = 0 := rfl

/-- Basis-vector representation of `shearVel3D`: $u_f(x, t) = f(x_0, t) e_1$. -/
lemma shearVel3D_eq_single (f : ℝ → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    shearVel3D f x t = single 1 (f (x 0) t) := by ext i; fin_cases i <;> simp

private lemma contDiff_shearVel3D_aux {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ n (fun r ↦ f r t)) : ContDiff ℝ n (fun y : Vec3 ↦ shearVel3D f y t) := by
  rw [show (fun y : Vec3 ↦ shearVel3D f y t) = fun y : Vec3 ↦ f (y 0) t • single (1 : Fin 3) 1 from
    by ext y i; fin_cases i <;> simp]
  exact (hf.comp (proj 0 : Vec3 →L[ℝ] ℝ).contDiff).smul contDiff_const

private lemma not_differentiableAt_comp_proj0_aux {g : ℝ → ℝ} {x : Vec3}
    (hg : ¬ DifferentiableAt ℝ g (x 0)) : ¬ DifferentiableAt ℝ (fun y : Vec3 ↦ g (y 0)) x := by
  intro hd
  let line : ℝ → Vec3 := fun r ↦ x + (r - x 0) • single 0 1
  have hline : DifferentiableAt ℝ line (x 0) := (differentiableAt_const x).add
    (((differentiableAt_id).sub (differentiableAt_const (x 0))).smul (differentiableAt_const _))
  rw [← show line (x 0) = x by simp [line]] at hd
  exact hg ((show ((fun y : Vec3 ↦ g (y 0)) ∘ line) = g by ext r; simp [line]) ▸ hd.comp _ hline)

private lemma fderiv_comp_proj0_aux (g : ℝ → ℝ) (x : Vec3) :
    fderiv ℝ (fun y : Vec3 ↦ g (y 0)) x = deriv g (x 0) • (proj 0 : Vec3 →L[ℝ] ℝ) := by
  by_cases hg : DifferentiableAt ℝ g (x 0)
  · exact (hg.hasDerivAt.comp_hasFDerivAt x (proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt).fderiv
  · rw [fderiv_zero_of_not_differentiableAt (not_differentiableAt_comp_proj0_aux hg),
      deriv_zero_of_not_differentiableAt hg, zero_smul]

/-- Every 3D shear velocity field $u(x, t) = (0, f(x_0, t), 0)$ is divergence-free at every point,
independently of the regularity of $f$. -/
theorem spatialDiv_shearVel3D_eq_zero (f : ℝ → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    spatialDiv (fun y ↦ shearVel3D f y t) x = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_three]
  simp only [shearVel3D_apply_zero, shearVel3D_apply_one, shearVel3D_apply_two, fderiv_fun_const,
    zero_apply, zero_add, add_zero]
  rw [fderiv_comp_proj0_aux (fun r ↦ f r t)]; simp

/-- Self-convection $(u \cdot \nabla) u$ vanishes identically for every 3D shear flow
$u(x, t) = (0, f(x_0, t), 0)$. -/
theorem spatialConvection_shearVel3D_self_eq_zero (f : ℝ → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    spatialConvection (fun y ↦ shearVel3D f y t) (fun y ↦ shearVel3D f y t) x = 0 := by
  ext i; rw [spatialConvection_coord_sum_aux, Fin.sum_univ_three, PiLp.zero_apply]
  fin_cases i
  · simp
  · simp only [Fin.mk_one, shearVel3D_apply_zero, shearVel3D_apply_one, shearVel3D_apply_two,
      zero_mul, zero_add, add_zero]
    rw [fderiv_comp_proj0_aux (fun r ↦ f r t)]; simp
  · simp

/-- Curl (vorticity) of the 3D shear velocity field:
$(\nabla \times u)(x, t) = (0, 0, \partial_{x_0} f(x_0, t))$. -/
theorem vecCurl_shearVel3D (f : ℝ → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    vecCurl (fun y ↦ shearVel3D f y t) x = single 2 (deriv (fun r ↦ f r t) (x 0)) := by
  ext m; rw [vecCurl_apply]; fin_cases m
  · simp only [Fin.zero_eta, curlIndexPair_zero, shearVel3D_apply_two, shearVel3D_apply_one,
      fderiv_fun_const, zero_apply, zero_sub]
    rw [fderiv_comp_proj0_aux (fun r ↦ f r t)]; simp
  · simp
  · simp only [Fin.reduceFinMk, curlIndexPair_two, shearVel3D_apply_one, shearVel3D_apply_zero,
      fderiv_fun_const, zero_apply, sub_zero]
    rw [fderiv_comp_proj0_aux (fun r ↦ f r t)]; simp

/-- Spatial Laplacian of a $C^2$ 3D shear velocity field:
$\Delta u(x, t) = (0, \partial_{x_0}^2 f(x_0, t), 0)$. -/
theorem laplacian_shearVel3D {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ 2 (fun r ↦ f r t)) (x : Vec3) :
    Δ (fun y ↦ shearVel3D f y t) x = single 1 (deriv (deriv (fun r ↦ f r t)) (x 0)) := by
  have hcomp_cd : ContDiff ℝ 2 (fun y : Vec3 ↦ f (y 0) t) :=
    hf.comp (proj 0 : Vec3 →L[ℝ] ℝ).contDiff
  let b := basisFun (Fin 3) ℝ
  have hlap0 : Δ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL, fderiv_fun_const]; simp
  ext i
  have hcoord : Δ (fun y ↦ shearVel3D f y t) x i = Δ (fun y ↦ shearVel3D f y t i) x :=
    (((contDiff_shearVel3D_aux hf).contDiffAt (x := x)).laplacian_CLM_comp_left
      (l := (proj i : Vec3 →L[ℝ] ℝ))).symm
  rw [hcoord]; fin_cases i
  · simp only [Fin.zero_eta, shearVel3D_apply_zero, hlap0]; simp
  · simp only [Fin.mk_one, shearVel3D_apply_one]
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hcomp_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x),
      Fin.sum_univ_three]
    have hfn0 : (fun y : Vec3 ↦ fderiv ℝ (fun z : Vec3 ↦ f (z 0) t) y (b 0)) =
        fun y ↦ deriv (fun r ↦ f r t) (y 0) := by
      ext y; rw [fderiv_comp_proj0_aux (fun r ↦ f r t)]; simp [b]
    have hfn_ne : ∀ j : Fin 3, j ≠ 0 →
        (fun y : Vec3 ↦ fderiv ℝ (fun z : Vec3 ↦ f (z 0) t) y (b j)) = fun _ ↦ 0 := fun j hj ↦ by
      ext y; rw [fderiv_comp_proj0_aux (fun r ↦ f r t)]; simp [b, hj.symm]
    rw [hfn0, hfn_ne 1 (by decide), hfn_ne 2 (by decide)]
    simp only [fderiv_fun_const, zero_apply, add_zero]
    rw [fderiv_comp_proj0_aux (deriv fun r ↦ f r t)]; simp [b]
  · simp only [Fin.reduceFinMk, shearVel3D_apply_two, hlap0]; simp

/-- **Exact 3D shear-flow solutions of Navier–Stokes.** If $\rho > 0$ and the scalar shear profile
$f(r, t)$ is $C^2$ in $r$ and solves the 1D heat equation $\partial_t f = \nu \partial_r^2 f$ on
$I$, then $(x, t) \mapsto (0, f(x_0, t), 0)$ with zero pressure solves the 3D incompressible
Navier–Stokes equations on $\mathbb{R}^3 \times I$. -/
theorem isClassicalNavierStokes3D_shearVel3D {ρ ν : ℝ} {I : Set ℝ} {f : ℝ → ℝ → ℝ} (hρ : 0 < ρ)
    (hf_space : ∀ t ∈ I, ContDiff ℝ 2 (fun r ↦ f r t))
    (hf_time : ∀ r, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ f r s) t)
    (hheat : ∀ r, ∀ t ∈ I, deriv (fun s ↦ f r s) t = ν * deriv (deriv (fun y ↦ f y t)) r) :
    IsClassicalNavierStokes3D ρ ν I (shearVel3D f) (fun _ _ ↦ 0) := by
  refine ⟨hρ, fun t ht ↦ ⟨contDiff_shearVel3D_aux (hf_space t ht),
    fun x ↦ spatialDiv_shearVel3D_eq_zero f x t, differentiable_const 0⟩, fun x t ht ↦ ?_⟩
  have hhd : HasDerivAt (fun s ↦ shearVel3D f x s) (single 1 (deriv (fun s ↦ f (x 0) s) t)) t := by
    rw [show (fun s ↦ shearVel3D f x s) = fun s ↦ f (x 0) s • single (1 : Fin 3) (1 : ℝ) from by
      ext s i; fin_cases i <;> simp]
    have h1 := (hf_time (x 0) t ht).hasDerivAt.smul_const (single (1 : Fin 3) (1 : ℝ))
    have hval : deriv (fun s ↦ f (x 0) s) t • single (1 : Fin 3) (1 : ℝ) =
        single 1 (deriv (fun s ↦ f (x 0) s) t) := by ext i; fin_cases i <;> simp
    rwa [hval] at h1
  refine ⟨hhd.differentiableAt, ?_⟩
  rw [hhd.deriv, spatialConvection_shearVel3D_self_eq_zero, add_zero,
    laplacian_shearVel3D (hf_space t ht) x,
    show ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 by simp [gradient], smul_zero, neg_zero]
  ext i; fin_cases i <;> simp [hheat (x 0) t ht]

/-- Stationary 3D Couette shear velocity field $u(x, t) = (0, c x_0, 0)$ with shear rate
$c \in \mathbb{R}$. -/
@[expose] def couetteShearVel3D (c : ℝ) (x : Vec3) (t : ℝ) : Vec3 :=
  shearVel3D (fun r _ ↦ c * r) x t

lemma couetteShearVel3D_def (c : ℝ) (x : Vec3) (t : ℝ) :
    couetteShearVel3D c x t = shearVel3D (fun r _ ↦ c * r) x t := rfl

@[simp, grind =] lemma couetteShearVel3D_apply_zero (c : ℝ) (x : Vec3) (t : ℝ) :
    couetteShearVel3D c x t 0 = 0 := rfl

@[simp, grind =] lemma couetteShearVel3D_apply_one (c : ℝ) (x : Vec3) (t : ℝ) :
    couetteShearVel3D c x t 1 = c * x 0 := rfl

@[simp, grind =] lemma couetteShearVel3D_apply_two (c : ℝ) (x : Vec3) (t : ℝ) :
    couetteShearVel3D c x t 2 = 0 := rfl

/-- The stationary Couette flow $u(x, t) = (0, c x_0, 0)$ has constant vorticity $(0, 0, c)$. -/
theorem vecCurl_couetteShearVel3D (c : ℝ) (x : Vec3) (t : ℝ) :
    vecCurl (fun y ↦ couetteShearVel3D c y t) x = single 2 c := by
  change vecCurl (fun y ↦ shearVel3D (fun r _ ↦ c * r) y t) x = single 2 c
  rw [vecCurl_shearVel3D,
    (by simpa using (hasDerivAt_id (x 0)).const_mul c : HasDerivAt (fun r ↦ c * r) c (x 0)).deriv]

/-- The stationary Couette shear flow $u(x, t) = (0, c x_0, 0)$ with zero pressure solves the 3D
incompressible Navier–Stokes equations for every density $\rho > 0$, viscosity $\nu \in \mathbb{R}$,
and time set $I \subseteq \mathbb{R}$. -/
theorem isClassicalNavierStokes3D_couetteShearVel3D {ρ : ℝ} (hρ : 0 < ρ)
    (ν c : ℝ) (I : Set ℝ) :
    IsClassicalNavierStokes3D ρ ν I (couetteShearVel3D c) (fun _ _ ↦ 0) := by
  refine isClassicalNavierStokes3D_shearVel3D hρ (fun _ _ ↦ contDiff_const.mul contDiff_id)
    (fun _ _ _ ↦ differentiableAt_const _) fun r _ _ ↦ ?_
  have hd1 : deriv (fun y : ℝ ↦ c * y) = fun _ ↦ c := funext fun y ↦
    (by simpa using (hasDerivAt_id y).const_mul c : HasDerivAt (fun r ↦ c * r) c y).deriv
  rw [deriv_const, hd1, deriv_const, mul_zero]

/-- Time-decaying viscous sinusoidal 3D shear flow $u(x, t) = (0, e^{-\nu t} \sin x_0, 0)$. -/
@[expose] def viscousSinShearVel3D (ν : ℝ) (x : Vec3) (t : ℝ) : Vec3 :=
  shearVel3D (fun r s ↦ Real.exp (-ν * s) * Real.sin r) x t

lemma viscousSinShearVel3D_def (ν : ℝ) (x : Vec3) (t : ℝ) :
    viscousSinShearVel3D ν x t = shearVel3D (fun r s ↦ Real.exp (-ν * s) * Real.sin r) x t := rfl

@[simp, grind =] lemma viscousSinShearVel3D_apply_zero (ν : ℝ) (x : Vec3) (t : ℝ) :
    viscousSinShearVel3D ν x t 0 = 0 := rfl

@[simp, grind =] lemma viscousSinShearVel3D_apply_one (ν : ℝ) (x : Vec3) (t : ℝ) :
    viscousSinShearVel3D ν x t 1 = Real.exp (-ν * t) * Real.sin (x 0) := rfl

@[simp, grind =] lemma viscousSinShearVel3D_apply_two (ν : ℝ) (x : Vec3) (t : ℝ) :
    viscousSinShearVel3D ν x t 2 = 0 := rfl

/-- The viscous sinusoidal shear flow $u(x, t) = (0, e^{-\nu t} \sin x_0, 0)$ has vorticity
$(0, 0, e^{-\nu t} \cos x_0)$. -/
theorem vecCurl_viscousSinShearVel3D (ν : ℝ) (x : Vec3) (t : ℝ) :
    vecCurl (fun y ↦ viscousSinShearVel3D ν y t) x =
      single 2 (Real.exp (-ν * t) * Real.cos (x 0)) := by
  change vecCurl (fun y ↦ shearVel3D (fun r s ↦ Real.exp (-ν * s) * Real.sin r) y t) x = _
  rw [vecCurl_shearVel3D, ((Real.hasDerivAt_sin (x 0)).const_mul _).deriv]

/-- The time-decaying sinusoidal shear flow $u(x, t) = (0, e^{-\nu t} \sin x_0, 0)$ with zero
pressure solves the 3D incompressible Navier–Stokes equations for every density $\rho > 0$,
viscosity $\nu \in \mathbb{R}$, and time set $I \subseteq \mathbb{R}$. -/
theorem isClassicalNavierStokes3D_viscousSinShearVel3D {ρ : ℝ} (hρ : 0 < ρ)
    (ν : ℝ) (I : Set ℝ) :
    IsClassicalNavierStokes3D ρ ν I (viscousSinShearVel3D ν) (fun _ _ ↦ 0) := by
  refine isClassicalNavierStokes3D_shearVel3D hρ
    (fun _ _ ↦ contDiff_const.mul Real.contDiff_sin)
    (fun r t _ ↦ (((hasDerivAt_id t).const_mul (-ν)).exp.mul_const (Real.sin r)).differentiableAt)
    fun r t _ ↦ ?_
  have ht_d : HasDerivAt (fun s ↦ Real.exp (-ν * s) * Real.sin r)
      (Real.exp (-ν * t) * (-ν) * Real.sin r) t := by
    simpa [mul_comm, mul_assoc] using
      (((hasDerivAt_id t).const_mul (-ν)).exp.mul_const (Real.sin r))
  have hr1 : deriv (fun y ↦ Real.exp (-ν * t) * Real.sin y) =
      fun y ↦ Real.exp (-ν * t) * Real.cos y := funext fun y ↦
    ((Real.hasDerivAt_sin y).const_mul _).deriv
  rw [ht_d.deriv, hr1, ((Real.hasDerivAt_cos r).const_mul _).deriv]; ring

/-- Non-vacuity witness: there exists a classical 3D incompressible Navier–Stokes solution on
$\mathbb{R}^3 \times I$ with nonzero vorticity (here the unit-rate Couette flow). -/
theorem exists_nontrivial_isClassicalNavierStokes3D {ρ : ℝ} (hρ : 0 < ρ) (ν : ℝ) (I : Set ℝ) :
    ∃ u : Vec3 → ℝ → Vec3, ∃ p : Vec3 → ℝ → ℝ,
      IsClassicalNavierStokes3D ρ ν I u p ∧ ∀ x t, vecCurl (fun y ↦ u y t) x ≠ 0 := by
  refine ⟨couetteShearVel3D 1, fun _ _ ↦ 0,
    isClassicalNavierStokes3D_couetteShearVel3D hρ ν 1 I, fun x t h0 ↦ ?_⟩
  rw [vecCurl_couetteShearVel3D] at h0
  have h2 := congr_arg (fun v : Vec3 ↦ v 2) h0; simp at h2

/-- The 3D radial dilation field $x \mapsto x$ has constant spatial divergence $3$. -/
theorem spatialDiv_id_vec3 (x : Vec3) : spatialDiv (fun y : Vec3 ↦ y) x = 3 := by
  rw [spatialDiv_apply, Fin.sum_univ_three]
  have hcoord : ∀ i : Fin 3, fderiv ℝ (fun y : Vec3 ↦ y i) x (single i 1) = 1 := fun i ↦ by
    change fderiv ℝ (proj i : Vec3 →L[ℝ] ℝ) x (single i 1) = 1
    rw [(proj i : Vec3 →L[ℝ] ℝ).fderiv]; simp
  rw [hcoord 0, hcoord 1, hcoord 2]; norm_num

/-- Negative witness: the stationary radial dilation field $u(x, t) = x$ is not a classical 3D
incompressible Navier–Stokes solution on any nonempty time set $I$, because
$\mathrm{div}\, u = 3 \ne 0$. -/
theorem not_isClassicalNavierStokes3D_radial {ρ ν : ℝ} {I : Set ℝ} (hI : I.Nonempty)
    (p : Vec3 → ℝ → ℝ) : ¬ IsClassicalNavierStokes3D ρ ν I (fun x _ ↦ x) p := by
  rintro hns; obtain ⟨t, ht⟩ := hI
  have h0 := hns.spatialDiv_eq_zero ht 0; rw [spatialDiv_id_vec3] at h0; norm_num at h0

/-- Negative witness for the density guard: no field pair $(u, p)$ satisfies
`IsClassicalNavierStokes3D` when $\rho \le 0$. -/
theorem not_isClassicalNavierStokes3D_of_nonpos_rho {ρ ν : ℝ} (hρ : ρ ≤ 0) (I : Set ℝ)
    (u : Vec3 → ℝ → Vec3) (p : Vec3 → ℝ → ℝ) : ¬ IsClassicalNavierStokes3D ρ ν I u p :=
  fun h ↦ not_lt_of_ge hρ h.pos_rho
end ShearFlows

end PaperLib.PDE
end
