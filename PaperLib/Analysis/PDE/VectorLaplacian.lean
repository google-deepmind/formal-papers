/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ConvectiveCurl

/-!
# Three-Dimensional Vector Laplacian, Curl–Grad–Div Identities, and Dielectric Stabilization

Develops the classical second-order 3D Euclidean vector calculus identities on
`EuclideanSpace ℝ (Fin 3)` built directly on `PaperLib.Analysis.PDE.partialDeriv`,
`PaperLib.Analysis.PDE.spatialGrad`, `PaperLib.Analysis.PDE.spatialDiv`,
`TauCeti.PDE.spatialCurl`, and `Laplacian.laplacian`:

1. **Exact sequence identities**: `curl (∇ f) = 0` (`TauCeti.PDE.spatialCurl_spatialGrad`) and
   `div (curl u) = 0` (`TauCeti.PDE.spatialDiv_spatialCurl`) for `C²` scalar and vector fields.
2. **Vector Laplacian identity**:
   $$\mathrm{curl}(\mathrm{curl}\,u) = \nabla(\mathrm{div}\,u) - \Delta u$$
   (`TauCeti.PDE.spatialCurl_spatialCurl` and global `ContDiff` variant), together with the
   rearranged decomposition `Δ u = ∇(div u) - curl (curl u)`.
3. **Dielectric Maxwell stabilization equivalence**: for any `C²` scalar permittivity field `ε` and
   `C²` electric field `u`,
   $$-\Delta u - \nabla\bigl(\mathrm{div}\bigl((\varepsilon - 1) u\bigr)\bigr)
     = \mathrm{curl}(\mathrm{curl}\,u) - \nabla\bigl(\mathrm{div}(\varepsilon u)\bigr),$$
   together with local vanishing of the divergence stabilization term whenever `ε = 1` near `x`.
4. **Nontrivial 3D polynomial witnesses**: concrete `C^∞` scalar and vector fields witnessing
   `curl (∇ f) = 0` with `∇ f ≠ 0`, `div (curl u) = 0`, and non-vanishing `curl (curl u)`,
   `∇(div u)`, and `Δ u`.

## Main declarations

* `TauCeti.PDE.spatialCurl_spatialGrad`, `TauCeti.PDE.spatialCurl_spatialGrad_of_contDiff`.
* `TauCeti.PDE.spatialDiv_spatialCurl`, `TauCeti.PDE.spatialDiv_spatialCurl_of_contDiff`.
* `TauCeti.PDE.spatialCurl_spatialCurl`, `TauCeti.PDE.spatialCurl_spatialCurl_of_contDiff`,
  `TauCeti.PDE.laplacian_vec_eq_spatialGrad_spatialDiv_sub_spatialCurl_spatialCurl`.
* `TauCeti.PDE.spatialDiv_sub_one_smul_eq`,
  `TauCeti.PDE.neg_laplacian_sub_spatialGrad_spatialDiv_sub_one_smul`,
  `TauCeti.PDE.spatialGrad_spatialDiv_sub_one_smul_eq_zero_of_eventuallyEq_one`.
* `TauCeti.PDE.curlCurlWitness3`, `TauCeti.PDE.spatialCurl_spatialGrad_witness`,
  `TauCeti.PDE.spatialCurl_spatialCurl_witness`.

## References

* Eric Lindström, Larisa Beilina, *Finite element 3D models of melanoma growth and
  time-dependent backscattered data for dielectric properties of melanoma at 6 GHz*,
  arXiv:2508.07794 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter Laplacian PaperLib.Analysis.PDE Topology
open scoped ContDiff

/-! ### Exact Second-Order Identities and Vector Laplacian -/

section VectorLaplacianIdentities

private lemma euclidean3_ext_vl {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma contDiffAt_coord_vl {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ n u x) (i : Fin 3) :
    ContDiffAt ℝ n (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hu

private lemma diffAt_coord_vl {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu

private lemma contDiffAt_partial_coord_vl {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) (a b : Fin 3) :
    DifferentiableAt ℝ (partialDeriv a (fun y ↦ u y b)) x :=
  (ContDiffAt.partialDeriv (contDiffAt_coord_vl hu b) (m := 1) (by norm_num) a).differentiableAt
    (by norm_num)

private lemma partialDeriv_spatialCurl_zero
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    partialDeriv i (fun y ↦ spatialCurl u y 0) x =
      partialDeriv i (partialDeriv 1 (fun y ↦ u y 2)) x -
        partialDeriv i (partialDeriv 2 (fun y ↦ u y 1)) x := by
  have h0 : (fun y ↦ spatialCurl u y 0) =
      fun y ↦ partialDeriv 1 (fun z ↦ u z 2) y - partialDeriv 2 (fun z ↦ u z 1) y := rfl
  rw [h0]
  exact partialDeriv_sub i (contDiffAt_partial_coord_vl hu 1 2) (contDiffAt_partial_coord_vl hu 2 1)

private lemma partialDeriv_spatialCurl_one {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    partialDeriv i (fun y ↦ spatialCurl u y 1) x =
      partialDeriv i (partialDeriv 2 (fun y ↦ u y 0)) x -
        partialDeriv i (partialDeriv 0 (fun y ↦ u y 2)) x := by
  have h1 : (fun y ↦ spatialCurl u y 1) =
      fun y ↦ partialDeriv 2 (fun z ↦ u z 0) y - partialDeriv 0 (fun z ↦ u z 2) y := rfl
  rw [h1]
  exact partialDeriv_sub i (contDiffAt_partial_coord_vl hu 2 0) (contDiffAt_partial_coord_vl hu 0 2)

private lemma partialDeriv_spatialCurl_two {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    partialDeriv i (fun y ↦ spatialCurl u y 2) x =
      partialDeriv i (partialDeriv 0 (fun y ↦ u y 1)) x -
        partialDeriv i (partialDeriv 1 (fun y ↦ u y 0)) x := by
  have h2 : (fun y ↦ spatialCurl u y 2) =
      fun y ↦ partialDeriv 0 (fun z ↦ u z 1) y - partialDeriv 1 (fun z ↦ u z 0) y := rfl
  rw [h2]
  exact partialDeriv_sub i (contDiffAt_partial_coord_vl hu 0 1) (contDiffAt_partial_coord_vl hu 1 0)

/-- The spatial curl of the gradient of any `C²` scalar field vanishes pointwise:
`curl (∇ f) x = 0`. -/
theorem spatialCurl_spatialGrad {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 2 f x) :
    spatialCurl (spatialGrad f) x = 0 := by
  apply euclidean3_ext_vl <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      PiLp.zero_apply, spatialGrad_apply]
  · rw [partialDeriv_comm hf 1 2, sub_self]
  · rw [partialDeriv_comm hf 2 0, sub_self]
  · rw [partialDeriv_comm hf 0 1, sub_self]

/-- Global `ContDiff` version of `spatialCurl_spatialGrad`. -/
theorem spatialCurl_spatialGrad_of_contDiff {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl (spatialGrad f) x = 0 :=
  spatialCurl_spatialGrad hf.contDiffAt

/-- The spatial divergence of the curl of any `C²` vector field vanishes pointwise:
`div (curl u) x = 0`. -/
theorem spatialDiv_spatialCurl {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) :
    spatialDiv (spatialCurl u) x = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_three,
    partialDeriv_spatialCurl_zero hu 0, partialDeriv_spatialCurl_one hu 1,
    partialDeriv_spatialCurl_two hu 2,
    partialDeriv_comm (contDiffAt_coord_vl hu 2) 0 1,
    partialDeriv_comm (contDiffAt_coord_vl hu 1) 0 2,
    partialDeriv_comm (contDiffAt_coord_vl hu 0) 1 2]
  ring

/-- Global `ContDiff` version of `spatialDiv_spatialCurl`. -/
theorem spatialDiv_spatialCurl_of_contDiff
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (spatialCurl u) x = 0 :=
  spatialDiv_spatialCurl hu.contDiffAt

/-- **Three-dimensional vector Laplacian identity**: for every `C²` vector field `u` at `x`,
`curl (curl u) x = ∇(div u) x - Δ u x`. -/
theorem spatialCurl_spatialCurl {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) :
    spatialCurl (spatialCurl u) x = spatialGrad (spatialDiv u) x - Δ u x := by
  have hdiv_fun : spatialDiv u = fun y ↦ ∑ j : Fin 3, partialDeriv j (fun z ↦ u z j) y := rfl
  have hgrad_div : ∀ i : Fin 3, spatialGrad (spatialDiv u) x i =
      ∑ j : Fin 3, partialDeriv i (partialDeriv j (fun y ↦ u y j)) x := fun i ↦ by
    rw [spatialGrad_apply, hdiv_fun]
    exact partialDeriv_sum Finset.univ i fun j _ ↦ contDiffAt_partial_coord_vl hu j j
  have hlap : ∀ i : Fin 3, Δ u x i =
      ∑ j : Fin 3, partialDeriv j (partialDeriv j (fun y ↦ u y i)) x := fun i ↦ by
    rw [laplacian_vec_apply hu i]
    exact laplacian_eq_sum_partialDeriv_of_contDiffAt (contDiffAt_coord_vl hu i)
  apply euclidean3_ext_vl
  · rw [spatialCurl_apply_zero, PiLp.sub_apply, hgrad_div 0, hlap 0, Fin.sum_univ_three,
      Fin.sum_univ_three, partialDeriv_spatialCurl_two hu 1, partialDeriv_spatialCurl_one hu 2,
      partialDeriv_comm (contDiffAt_coord_vl hu 1) 1 0,
      partialDeriv_comm (contDiffAt_coord_vl hu 2) 2 0]
    ring
  · rw [spatialCurl_apply_one, PiLp.sub_apply, hgrad_div 1, hlap 1, Fin.sum_univ_three,
      Fin.sum_univ_three, partialDeriv_spatialCurl_zero hu 2, partialDeriv_spatialCurl_two hu 0,
      partialDeriv_comm (contDiffAt_coord_vl hu 2) 2 1,
      partialDeriv_comm (contDiffAt_coord_vl hu 0) 0 1]
    ring
  · rw [spatialCurl_apply_two, PiLp.sub_apply, hgrad_div 2, hlap 2, Fin.sum_univ_three,
      Fin.sum_univ_three, partialDeriv_spatialCurl_one hu 0, partialDeriv_spatialCurl_zero hu 1,
      partialDeriv_comm (contDiffAt_coord_vl hu 0) 0 2,
      partialDeriv_comm (contDiffAt_coord_vl hu 1) 1 2]
    ring

/-- Global `ContDiff` version of `spatialCurl_spatialCurl`. -/
theorem spatialCurl_spatialCurl_of_contDiff
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl (spatialCurl u) x = spatialGrad (spatialDiv u) x - Δ u x :=
  spatialCurl_spatialCurl hu.contDiffAt

/-- Rearranged vector Laplacian decomposition: `Δ u x = ∇(div u) x - curl (curl u) x` for every
`C²` vector field `u` at `x`. -/
theorem laplacian_vec_eq_spatialGrad_spatialDiv_sub_spatialCurl_spatialCurl
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = spatialGrad (spatialDiv u) x - spatialCurl (spatialCurl u) x := by
  rw [spatialCurl_spatialCurl hu, sub_sub_cancel]

end VectorLaplacianIdentities

/-! ### Dielectric Maxwell Stabilization Equivalence -/

section DielectricStabilization

private lemma contDiffAt_smul_vl {ε : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hε : ContDiffAt ℝ 2 ε x) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (spatialDiv fun z ↦ ε z • u z) x := by
  have hprod : ContDiffAt ℝ 2 (fun z ↦ ε z • u z) x := hε.smul hu
  have hfun : spatialDiv (fun z ↦ ε z • u z) =
      fun y ↦ ∑ i : Fin 3, partialDeriv i (fun z ↦ (ε z • u z) i) y := rfl
  rw [hfun]
  exact ContDiffAt.sum fun i _ ↦
    ContDiffAt.partialDeriv (contDiffAt_coord_vl hprod i) (m := 1) (by norm_num) i

/-- Divergence splitting `div ((ε - 1) • u) x = div (ε • u) x - div u x` for differentiable `ε`
and `u` at `x`. -/
theorem spatialDiv_sub_one_smul_eq {ε : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hε : DifferentiableAt ℝ ε x)
    (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun z ↦ (ε z - 1) • u z) x =
      spatialDiv (fun z ↦ ε z • u z) x - spatialDiv u x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfn : (fun z ↦ ((ε z - 1) • u z) i) = fun z ↦ (ε z • u z) i - u z i := by
    ext z; simp [sub_smul]
  rw [hfn]
  exact partialDeriv_sub i (diffAt_coord_vl (hε.smul hu) i) (diffAt_coord_vl hu i)

/-- **Dielectric stabilization identity**: for `C²` scalar permittivity `ε` and `C²` vector field
`u` at `x`,
`-Δ u x - ∇(div ((ε - 1) • u)) x = curl (curl u) x - ∇(div (ε • u)) x`. -/
theorem neg_laplacian_sub_spatialGrad_spatialDiv_sub_one_smul
    {ε : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hε : ContDiffAt ℝ 2 ε x) (hu : ContDiffAt ℝ 2 u x) :
    -Δ u x - spatialGrad (fun y ↦ spatialDiv (fun z ↦ (ε z - 1) • u z) y) x =
      spatialCurl (spatialCurl u) x - spatialGrad (fun y ↦ spatialDiv (fun z ↦ ε z • u z) y) x := by
  have hev : (fun y ↦ spatialDiv (fun z ↦ (ε z - 1) • u z) y) =ᶠ[𝓝 x]
      fun y ↦ spatialDiv (fun z ↦ ε z • u z) y - spatialDiv u y := by
    filter_upwards [hε.eventually (by norm_num), hu.eventually (by norm_num)] with y hyε hyu
    exact spatialDiv_sub_one_smul_eq (hyε.differentiableAt (by norm_num))
      (hyu.differentiableAt (by norm_num))
  have hd_eps : DifferentiableAt ℝ (spatialDiv fun z ↦ ε z • u z) x :=
    (contDiffAt_smul_vl hε hu).differentiableAt (by norm_num)
  have hd_u : DifferentiableAt ℝ (spatialDiv u) x := by
    have hfun : spatialDiv u = fun y ↦ ∑ i : Fin 3, partialDeriv i (fun z ↦ u z i) y := rfl
    rw [hfun]
    exact DifferentiableAt.fun_sum fun i _ ↦ contDiffAt_partial_coord_vl hu i i
  have hgrad_sub : spatialGrad (fun y ↦ spatialDiv (fun z ↦ (ε z - 1) • u z) y) x =
      spatialGrad (fun y ↦ spatialDiv (fun z ↦ ε z • u z) y) x - spatialGrad (spatialDiv u) x := by
    ext i
    rw [PiLp.sub_apply, spatialGrad_apply, spatialGrad_apply, spatialGrad_apply,
      partialDeriv_congr_nhds i hev]
    exact partialDeriv_sub i hd_eps hd_u
  rw [hgrad_sub, spatialCurl_spatialCurl hu]
  abel

/-- Local vanishing of the dielectric divergence stabilization term: whenever `ε = 1` on a
neighborhood of `x`, `∇(div ((ε - 1) • u)) x = 0` without additional regularity on `u`. -/
theorem spatialGrad_spatialDiv_sub_one_smul_eq_zero_of_eventuallyEq_one
    {ε : EuclideanSpace ℝ (Fin 3) → ℝ}
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hε : ε =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    spatialGrad (fun y ↦ spatialDiv (fun z ↦ (ε z - 1) • u z) y) x = 0 := by
  have hev_div : (fun y ↦ spatialDiv (fun z ↦ (ε z - 1) • u z) y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hε.eventually_nhds] with y hy
    have hz : (fun z ↦ (ε z - 1) • u z) =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin 3) → _) := by
      filter_upwards [hy] with z hz1
      simp [hz1]
    rw [spatialDiv_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hci : (fun z ↦ ((ε z - 1) • u z) i) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hz] with z hzv
      simp [hzv]
    rw [partialDeriv_congr_nhds i hci, partialDeriv_const]
  ext i
  rw [spatialGrad_apply, partialDeriv_congr_nhds i hev_div, partialDeriv_const, PiLp.zero_apply]

end DielectricStabilization

/-! ### Nontrivial 3D Polynomial Witnesses -/

section Witnesses

/-- Smooth non-constant scalar field `φ(x) = x₀ x₁ + x₂²` on `EuclideanSpace ℝ (Fin 3)`. -/
def scalarGradWitness3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 * x 1 + x 2 ^ 2

theorem scalarGradWitness3_def :
    scalarGradWitness3 = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 * x 1 + x 2 ^ 2 := rfl

@[simp, grind =]
theorem scalarGradWitness3_apply (x : EuclideanSpace ℝ (Fin 3)) :
    scalarGradWitness3 x = x 0 * x 1 + x 2 ^ 2 := rfl

/-- Smooth polynomial vector field `u(x) = (x₀² + x₁², x₀ x₂, x₁²)` on `EuclideanSpace ℝ (Fin 3)`
with non-vanishing divergence, curl–curl, and Laplacian. -/
def curlCurlWitness3 (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2, x 0 * x 2, x 1 ^ 2]

theorem curlCurlWitness3_def :
    curlCurlWitness3 = fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2, x 0 * x 2, x 1 ^ 2] := rfl

@[simp, grind =]
theorem curlCurlWitness3_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    curlCurlWitness3 x 0 = x 0 ^ 2 + x 1 ^ 2 := rfl

@[simp, grind =]
theorem curlCurlWitness3_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    curlCurlWitness3 x 1 = x 0 * x 2 := rfl

@[simp, grind =]
theorem curlCurlWitness3_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    curlCurlWitness3 x 2 = x 1 ^ 2 := rfl

private lemma partialDeriv_coord_vl (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv j (fun y ↦ y i) x = if i = j then 1 else 0 := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) =
    EuclideanSpace.proj (𝕜 := ℝ) i from rfl, partialDeriv_clm]
  simp

/-- Positive witness for `spatialCurl_spatialGrad`: `∇ φ` is nonzero at `e₀`, while
`curl (∇ φ) = 0` everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem spatialCurl_spatialGrad_witness (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 2 scalarGradWitness3 ∧
    spatialCurl (spatialGrad scalarGradWitness3) x = 0 ∧
    spatialGrad scalarGradWitness3 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := by
  have h0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hcd : ContDiff ℝ 2 scalarGradWitness3 := by
    rw [scalarGradWitness3_def]
    exact ((h0.mul h1).add (h2.pow 2)).of_le (by simp)
  refine ⟨hcd, spatialCurl_spatialGrad_of_contDiff hcd x, ?_⟩
  intro hz
  have hcmp := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  have hφ : scalarGradWitness3 = fun y ↦ (y 0 * y 1) + (y 2 * y 2) := by
    ext y; simp [scalarGradWitness3_apply, pow_two]
  rw [spatialGrad_apply, hφ, partialDeriv_add 1 (hd0.fun_mul hd1) (hd2.fun_mul hd2),
    partialDeriv_fun_mul 1 hd0 hd1, partialDeriv_fun_mul 1 hd2 hd2,
    partialDeriv_coord_vl 0 1, partialDeriv_coord_vl 1 1, partialDeriv_coord_vl 2 1] at hcmp
  simp at hcmp

private lemma partialDeriv_curlCurlWitness3_0 (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv j (fun y ↦ curlCurlWitness3 y 0) x =
      if j = 0 then 2 * x 0 else if j = 1 then 2 * x 1 else 0 := by
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have hfun : (fun y ↦ curlCurlWitness3 y 0) = fun y ↦ y 0 * y 0 + y 1 * y 1 := by
    ext y; simp [curlCurlWitness3_apply_zero, pow_two]
  rw [hfun, partialDeriv_add j (hd0.fun_mul hd0) (hd1.fun_mul hd1),
    partialDeriv_fun_mul j hd0 hd0, partialDeriv_fun_mul j hd1 hd1,
    partialDeriv_coord_vl 0 j, partialDeriv_coord_vl 1 j]
  fin_cases j
  · simp; ring
  · simp; ring
  · simp

private lemma partialDeriv_curlCurlWitness3_1 (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv j (fun y ↦ curlCurlWitness3 y 1) x =
      if j = 0 then x 2 else if j = 2 then x 0 else 0 := by
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  have hfun : (fun y ↦ curlCurlWitness3 y 1) = fun y ↦ y 0 * y 2 :=
    funext curlCurlWitness3_apply_one
  rw [hfun, partialDeriv_fun_mul j hd0 hd2,
    partialDeriv_coord_vl 0 j, partialDeriv_coord_vl 2 j]
  fin_cases j <;> simp

private lemma partialDeriv_curlCurlWitness3_2 (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv j (fun y ↦ curlCurlWitness3 y 2) x = if j = 1 then 2 * x 1 else 0 := by
  have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have hfun : (fun y ↦ curlCurlWitness3 y 2) = fun y ↦ y 1 * y 1 := by
    ext y; simp [curlCurlWitness3_apply_two, pow_two]
  rw [hfun, partialDeriv_fun_mul j hd1 hd1, partialDeriv_coord_vl 1 j]
  fin_cases j <;> simp; ring

/-- Explicit evaluation of `curlCurlWitness3` showing that `spatialCurl (spatialCurl u)`,
`spatialGrad (spatialDiv u)`, and `Δ u` are all non-zero at every point while satisfying
`curl (curl u) = ∇(div u) - Δ u` and `div (curl u) = 0`. -/
theorem spatialCurl_spatialCurl_witness (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 2 curlCurlWitness3 ∧
    spatialDiv (spatialCurl curlCurlWitness3) x = 0 ∧
    spatialCurl (spatialCurl curlCurlWitness3) x =
      spatialGrad (spatialDiv curlCurlWitness3) x - Δ curlCurlWitness3 x ∧
    spatialGrad (spatialDiv curlCurlWitness3) x = WithLp.toLp 2 ![2, 0, 0] ∧
    Δ curlCurlWitness3 x = WithLp.toLp 2 ![4, 0, 2] ∧
    spatialCurl (spatialCurl curlCurlWitness3) x = WithLp.toLp 2 ![-2, 0, -2] := by
  have h0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hpi : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.ofLp (curlCurlWitness3 y)) := by
    rw [curlCurlWitness3_def, contDiff_pi]
    intro i; fin_cases i
    · exact (h0.pow 2).add (h1.pow 2)
    · exact h0.mul h2
    · exact h1.pow 2
  have hcd : ContDiff ℝ 2 curlCurlWitness3 :=
    (((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi).of_le
      (by simp))
  have hdiv : spatialDiv curlCurlWitness3 = fun y ↦ (2 : ℝ) • y 0 := by
    ext y
    rw [spatialDiv_apply, Fin.sum_univ_three,
      partialDeriv_curlCurlWitness3_0 0 y, partialDeriv_curlCurlWitness3_1 1 y,
      partialDeriv_curlCurlWitness3_2 2 y]
    simp [smul_eq_mul]
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have hgrad_div : spatialGrad (spatialDiv curlCurlWitness3) x = WithLp.toLp 2 ![2, 0, 0] := by
    apply euclidean3_ext_vl <;>
      rw [spatialGrad_apply, hdiv, partialDeriv_const_smul _ (2 : ℝ) hd0, partialDeriv_coord_vl] <;>
      norm_num
  have hlap : Δ curlCurlWitness3 x = WithLp.toLp 2 ![4, 0, 2] := by
    have hu_at := hcd.contDiffAt (x := x)
    apply euclidean3_ext_vl <;>
      rw [laplacian_vec_apply hu_at _,
        laplacian_eq_sum_partialDeriv_of_contDiffAt (contDiffAt_coord_vl hu_at _),
        Fin.sum_univ_three]
    · have hp0 : partialDeriv 0 (fun y ↦ curlCurlWitness3 y 0) = fun y ↦ (2 : ℝ) • y 0 := by
        ext y; rw [partialDeriv_curlCurlWitness3_0 0 y]; simp [smul_eq_mul]
      have hp1 : partialDeriv 1 (fun y ↦ curlCurlWitness3 y 0) = fun y ↦ (2 : ℝ) • y 1 := by
        ext y; rw [partialDeriv_curlCurlWitness3_0 1 y]; simp [smul_eq_mul]
      have hp2 : partialDeriv 2 (fun y ↦ curlCurlWitness3 y 0) = fun _ ↦ (0 : ℝ) := by
        ext y; rw [partialDeriv_curlCurlWitness3_0 2 y]; simp
      rw [hp0, hp1, hp2, partialDeriv_const_smul 0 (2 : ℝ) hd0,
        partialDeriv_const_smul 1 (2 : ℝ) hd1, partialDeriv_const,
        partialDeriv_coord_vl 0 0, partialDeriv_coord_vl 1 1]
      norm_num
    · have hp0 : partialDeriv 0 (fun y ↦ curlCurlWitness3 y 1) = fun y ↦ y 2 := by
        ext y; rw [partialDeriv_curlCurlWitness3_1 0 y]; simp
      have hp1 : partialDeriv 1 (fun y ↦ curlCurlWitness3 y 1) = fun _ ↦ (0 : ℝ) := by
        ext y; rw [partialDeriv_curlCurlWitness3_1 1 y]; simp
      have hp2 : partialDeriv 2 (fun y ↦ curlCurlWitness3 y 1) = fun y ↦ y 0 := by
        ext y; rw [partialDeriv_curlCurlWitness3_1 2 y]; simp
      rw [hp0, hp1, hp2, partialDeriv_coord_vl 2 0, partialDeriv_coord_vl 0 2, partialDeriv_const]
      norm_num
    · have hp0 : partialDeriv 0 (fun y ↦ curlCurlWitness3 y 2) = fun _ ↦ (0 : ℝ) := by
        ext y; rw [partialDeriv_curlCurlWitness3_2 0 y]; simp
      have hp1 : partialDeriv 1 (fun y ↦ curlCurlWitness3 y 2) = fun y ↦ (2 : ℝ) • y 1 := by
        ext y; rw [partialDeriv_curlCurlWitness3_2 1 y]; simp [smul_eq_mul]
      have hp2 : partialDeriv 2 (fun y ↦ curlCurlWitness3 y 2) = fun _ ↦ (0 : ℝ) := by
        ext y; rw [partialDeriv_curlCurlWitness3_2 2 y]; simp
      rw [hp0, hp1, hp2, partialDeriv_const_smul 1 (2 : ℝ) hd1,
        partialDeriv_const, partialDeriv_const, partialDeriv_coord_vl 1 1]
      norm_num
  have hcc : spatialCurl (spatialCurl curlCurlWitness3) x = WithLp.toLp 2 ![-2, 0, -2] := by
    rw [spatialCurl_spatialCurl_of_contDiff hcd x, hgrad_div, hlap]
    apply euclidean3_ext_vl <;> norm_num
  exact ⟨hcd, spatialDiv_spatialCurl_of_contDiff hcd x,
    spatialCurl_spatialCurl_of_contDiff hcd x, hgrad_div, hlap, hcc⟩

end Witnesses

end TauCeti.PDE
