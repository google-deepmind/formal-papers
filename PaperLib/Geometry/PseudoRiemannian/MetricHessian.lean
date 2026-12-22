/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.WickMetric
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Geodesic

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Pseudo-Riemannian Metric Hessian, Laplacian, Hamilton--Jacobi Geodesics, and $R^2$ Field Tensor

Domain-agnostic second-order scalar differential calculus and Starobinsky $R^2$ field equation
infrastructure for a smooth nondegenerate symmetric metric
`g : ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary signature, without
`[RiemannianBundle]`.

## Main declarations

- **Metric Hessian and Laplacian**:
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.metricHessian`, `metricHessian_def`,
  `metricHessian_apply`, `metricHessian_apply_eq_mvfderiv_sub`, `metricHessian_symm`,
  `metricHessian_const`, `contMDiff_metricHessian`, `metricLaplacian`, `metricLaplacian_def`,
  `metricLaplacian_eq_metricTrace_metricHessian`, `metricLaplacian_eq_sum_pseudoOrthonormal`,
  `metricLaplacian_const`.
- **Eikonal norm and Hamilton--Jacobi geodesic theorem**:
  `eikonalNorm`, `eikonalNorm_def`, `eikonalNorm_eq_mvfderiv`, `eikonalNorm_eq_sum_dualBasis`,
  `eikonalNorm_eq_sum_pseudoOrthonormal`, `mvfderiv_eikonalNorm`,
  `leviCivitaConnection_lorentzGrad_self_eq_zero_of_eikonalNorm_const`,
  `isPseudoGeodesicCurveOn_of_isMIntegralCurveOn_lorentzGrad` (and its open-domain form
  `isPseudoGeodesicCurveOn_of_isMIntegralCurveOn_lorentzGrad_on`).
- **Starobinsky $R^2$ tensor, pure radiation, and 4D cosmological-constant relation**:
  `ricciCLM`, `ricciCLM_apply`, `starobinskyTensor`, `starobinskyTensor_def`,
  `starobinskyTensor_apply`, `pureRadiationTensor`, `pureRadiationTensor_apply`,
  `IsR2FieldEq`, `isR2FieldEq_iff`, `starobinskyTensor_eq_of_scalarCurvature_eq_const`,
  `metricTrace_pureRadiationTensor`, `metricTrace_starobinskyTensor_of_const_dim4`,
  `eq_neg_div_four_of_isR2FieldEq_pureRadiation`.
- **Non-vacuity and separation witnesses**:
  `PseudoRiemannian.minkowskiMetric3_metricLaplacian_witnesses`,
  `PseudoRiemannian.minkowskiMetric3_hamiltonJacobi_witnesses`, and
  `PseudoRiemannian.minkowski4_isR2FieldEq_witnesses`.

## References

* Konstantin Osetrin, Altair Filippov, Evgeny Osetrin, *Exact models of pure radiation in R^2
  gravity for spatially homogeneous Shapovalov spacetimes type II*, arXiv:2012.08470 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section ToBilinFormHelpers

private theorem toBilinForm_zero_eq {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] :
    (0 : V →L[ℝ] V →L[ℝ] ℝ).toBilinForm = 0 := by
  ext u v; simp

private theorem toBilinForm_add_eq {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B₁ B₂ : V →L[ℝ] V →L[ℝ] ℝ) :
    (B₁ + B₂).toBilinForm = B₁.toBilinForm + B₂.toBilinForm := by
  ext u v; simp

private theorem toBilinForm_sub_eq {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B₁ B₂ : V →L[ℝ] V →L[ℝ] ℝ) :
    (B₁ - B₂).toBilinForm = B₁.toBilinForm - B₂.toBilinForm := by
  ext u v; simp

private theorem toBilinForm_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (c : ℝ) (B : V →L[ℝ] V →L[ℝ] ℝ) :
    (c • B).toBilinForm = c • B.toBilinForm := by
  ext u v; simp

end ToBilinFormHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-! ### 1. Regularity of `lorentzGrad` and the Pseudo-Riemannian Metric Hessian -/

section Hessian

/-- At any point where `f` is `C^(n+1)` (`n ≤ ∞`), `lorentzGrad g f` is a `C^n` tangent-bundle
section at that point. -/
theorem contMDiffAt_lorentzGrad {n : ℕ∞ω} (hn : n ≤ ∞) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) (n + 1) f x) :
    ContMDiffAt I I.tangent n (fun y ↦ TotalSpace.mk' E y (lorentzGrad g f y)) x := by
  rw [contMDiffAt_iff_le_ne_infty]
  intro m hmn hm
  have hm_lt : m < ∞ := lt_of_le_of_ne (hmn.trans hn) hm
  have hm_ne_ω : m ≠ ω := (hm_lt.trans (by simp)).ne
  obtain ⟨m', rfl⟩ := WithTop.ne_top_iff_exists.mp hm_ne_ω
  have hm'_lt : m' < ⊤ := by simpa using hm_lt
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hm'_lt.ne
  have hm1_lt : ((k : ℕ∞) : ℕ∞ω) + 1 < ∞ := by
    norm_cast
    exact WithTop.coe_lt_top (k + 1)
  have hmn' : ((k : ℕ∞) : ℕ∞ω) + 1 ≤ n + 1 := by gcongr
  let _ : IsManifold I (((k : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ((k : ℕ∞) : ℕ∞ω) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hfm : ContMDiffAt I 𝓘(ℝ) (((k : ℕ∞) : ℕ∞ω) + 1) f x := hf.of_le hmn'
  rcases (contMDiffWithinAt_univ.2 hfm).contMDiffOn' (m := ((k : ℕ∞) : ℕ∞ω) + 1) le_rfl
      (fun h ↦ absurd h hm1_lt.ne) with ⟨u, hu, hxu, hfu⟩
  simp only [insert_eq_of_mem, mem_univ, univ_inter] at hfu
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let e' := trivializationAt ℝ (Trivial M ℝ) x
  let b := Module.finBasis ℝ E
  let s : Set M := u ∩ e.baseSet
  have hs : IsOpen s := hu.inter e.open_baseSet
  have hxs : x ∈ s := ⟨hxu, mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x⟩
  have hfs : ContMDiffOn I 𝓘(ℝ) (((k : ℕ∞) : ℕ∞ω) + 1) f s := hfu.mono inter_subset_left
  have hmaps : MapsTo (fun y ↦ y) s (e.baseSet ∩ e'.baseSet) := fun y hy ↦
    ⟨hy.2, by simp [e', Trivial.eq_trivialization]⟩
  have hdf : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ((k : ℕ∞) : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (mvfderiv I f y)) s := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e') b contMDiffOn_id hmaps
      fun j ↦ ?_
    have hframe : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ((k : ℕ∞) : ℕ∞ω)
        (fun y ↦ TotalSpace.mk' E y (e.localFrame b j y)) s :=
      (e.contMDiffOn_localFrame_baseSet ((k : ℕ∞) : ℕ∞ω) b j).mono inter_subset_right
    have heval := hfs.contMDiffOn_mvfderiv_apply hs hframe le_rfl
    intro y hy
    rw [contMDiffWithinAt_totalSpace_iff]
    exact ⟨contMDiffWithinAt_id, heval y hy⟩
  have hsharp := g.contMDiffAt_sharp (hmn.trans hn) (hdf.contMDiffAt (hs.mem_nhds hxs))
  simpa only [← lorentzGrad_def] using hsharp

/-- On an open set `u`, if `f` is `C^(n+1)` on `u` (`n ≤ ∞`), then `lorentzGrad g f` is `C^n` on
`u`. -/
theorem contMDiffOn_lorentzGrad {n : ℕ∞ω} (hn : n ≤ ∞) {f : M → ℝ} {u : Set M} (hu : IsOpen u)
    (hf : ContMDiffOn I 𝓘(ℝ) (n + 1) f u) :
    ContMDiffOn I I.tangent n (fun y ↦ TotalSpace.mk' E y (lorentzGrad g f y)) u :=
  fun _ hx ↦ (g.contMDiffAt_lorentzGrad hn (hf.contMDiffAt (hu.mem_nhds hx))).contMDiffWithinAt

/-- The **pseudo-Riemannian metric Hessian** of `f : M → ℝ` at `x : M`, defined as the continuous
bilinear form `(u, v) ↦ g_x(∇_u grad_g f, v)` using the Levi-Civita connection of `g`. -/
def metricHessian (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g x).comp (g.leviCivitaConnection (lorentzGrad g f) x)

theorem metricHessian_def (f : M → ℝ) (x : M) :
    g.metricHessian f x = (g x).comp (g.leviCivitaConnection (lorentzGrad g f) x) := by
  rfl

@[simp, grind =]
theorem metricHessian_apply (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    g.metricHessian f x u v = g x (g.leviCivitaConnection (lorentzGrad g f) x u) v := by
  rfl

/-- Coordinate-free covariant formula for the metric Hessian on vector fields:
`(Hess f)(V, W) = V(df(W)) - df(∇_V W)`. -/
theorem metricHessian_apply_eq_mvfderiv_sub {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (V W : Π y : M, TangentSpace I y) (hW : MDiffAt (T% W) x) :
    g.metricHessian f x (V x) (W x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x (V x) -
        mvfderiv I f x (g.leviCivitaConnection W x (V x)) := by
  have hgrad : MDiffAt (T% (lorentzGrad g f)) x :=
    (g.contMDiffAt_lorentzGrad (n := 1) (by simp)
      (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt (by simp)
  have hprod := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hgrad hW (V x)
  have hpair : (fun y ↦ g y (lorentzGrad g f y) (W y)) = fun y ↦ mvfderiv I f y (W y) :=
    funext fun y ↦ apply_lorentzGrad_apply g f y (W y)
  rw [hpair, apply_lorentzGrad_apply] at hprod
  rw [metricHessian_apply]
  linarith

/-- **Symmetry of the pseudo-Riemannian metric Hessian**: for any `C²` function `f` at `x`,
`g.metricHessian f x u v = g.metricHessian f x v u`. -/
theorem metricHessian_symm {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (u v : TangentSpace I x) :
    g.metricHessian f x u v = g.metricHessian f x v u := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let U : Π y : M, TangentSpace I y := extend E u
  let V : Π y : M, TangentSpace I y := extend E v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hUV := g.metricHessian_apply_eq_mvfderiv_sub hf U V hV
  have hVU := g.metricHessian_apply_eq_mvfderiv_sub hf V U hU
  have hbr := mvfderiv_mlieBracket (I := I) (𝕜 := ℝ) (F := ℝ) (n := 2) hf (by simp) hU hV
  have htor := (torsion_eq_zero_iff g.leviCivitaConnection).1
    g.isLeviCivitaConnection_leviCivitaConnection.torsion hU hV
  have hu : U x = u := extend_apply_self ..
  have hv : V x = v := extend_apply_self ..
  rw [hu, hv] at hUV hVU hbr htor
  have hmv := congrArg (mvfderiv I f x) htor
  rw [map_sub] at hmv
  linarith

@[simp]
theorem metricHessian_const (c : ℝ) (x : M) : g.metricHessian (fun _ : M ↦ c) x = 0 := by
  have hgrad : lorentzGrad g (fun _ : M ↦ c) = 0 := by
    funext y
    symm
    rw [eq_lorentzGrad_iff]
    intro v
    rw [mvfderiv_const, zero_apply, Pi.zero_apply, map_zero, zero_apply]
  ext u v
  simp only [metricHessian_apply, hgrad, CovariantDerivative.zero, Pi.zero_apply, zero_apply,
    map_zero]

@[simp]
theorem metricHessian_zero (x : M) : g.metricHessian (0 : M → ℝ) x = 0 :=
  g.metricHessian_const 0 x

/-- Additivity of the metric Hessian for `C²` functions. -/
theorem metricHessian_add {f₁ f₂ : M → ℝ} (hf₁ : ContMDiff I 𝓘(ℝ) 2 f₁)
    (hf₂ : ContMDiff I 𝓘(ℝ) 2 f₂) (x : M) :
    g.metricHessian (f₁ + f₂) x = g.metricHessian f₁ x + g.metricHessian f₂ x := by
  have hsum : lorentzGrad g (f₁ + f₂) = lorentzGrad g f₁ + lorentzGrad g f₂ := by
    funext y
    symm
    rw [eq_lorentzGrad_iff]
    intro v
    rw [Pi.add_apply, map_add, add_apply, apply_lorentzGrad_apply, apply_lorentzGrad_apply,
      mvfderiv_add (hf₁.mdifferentiable (by simp) y) (hf₂.mdifferentiable (by simp) y),
      add_apply]
  have hg₁ : MDiffAt (T% (lorentzGrad g f₁)) x :=
    (g.contMDiffAt_lorentzGrad (n := 1) (by simp)
      (by simpa only [one_add_one_eq_two] using hf₁ x)).mdifferentiableAt (by simp)
  have hg₂ : MDiffAt (T% (lorentzGrad g f₂)) x :=
    (g.contMDiffAt_lorentzGrad (n := 1) (by simp)
      (by simpa only [one_add_one_eq_two] using hf₂ x)).mdifferentiableAt (by simp)
  ext u v
  simp only [metricHessian_apply, hsum,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.add hg₁ hg₂ (mem_univ x),
    add_apply, map_add]

/-- Scalar homogeneity of the metric Hessian at a point where `f` is `C²`. -/
theorem metricHessian_smul (c : ℝ) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    g.metricHessian (c • f) x = c • g.metricHessian f x := by
  have hsm : lorentzGrad g (c • f) = c • lorentzGrad g f := by
    funext y
    symm
    rw [eq_lorentzGrad_iff]
    intro v
    rw [Pi.smul_apply, map_smul, smul_apply, apply_lorentzGrad_apply, mvfderiv_const_smul_field,
      smul_apply]
  have hg : MDiffAt (T% (lorentzGrad g f)) x :=
    (g.contMDiffAt_lorentzGrad (n := 1) (by simp)
      (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt (by simp)
  ext u v
  simp only [metricHessian_apply, hsm,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.smul_const c hg (mem_univ x),
    smul_apply, map_smul]

/-- Negation law for the metric Hessian at a point where `f` is `C²`. -/
theorem metricHessian_neg {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    g.metricHessian (-f) x = -g.metricHessian f x := by
  rw [← neg_one_smul ℝ f, g.metricHessian_smul (-1) hf, neg_one_smul]

/-- Subtraction law for the metric Hessian of `C²` functions. -/
theorem metricHessian_sub {f₁ f₂ : M → ℝ} (hf₁ : ContMDiff I 𝓘(ℝ) 2 f₁)
    (hf₂ : ContMDiff I 𝓘(ℝ) 2 f₂) (x : M) :
    g.metricHessian (f₁ - f₂) x = g.metricHessian f₁ x - g.metricHessian f₂ x := by
  let nf₂ : M → ℝ := fun y ↦ -f₂ y
  have hnf₂ : ContMDiff I 𝓘(ℝ) 2 nf₂ := hf₂.neg
  have hsub : f₁ - f₂ = f₁ + nf₂ := rfl
  rw [hsub, g.metricHessian_add hf₁ hnf₂ x]
  change g.metricHessian f₁ x + g.metricHessian (-f₂) x =
    g.metricHessian f₁ x - g.metricHessian f₂ x
  rw [g.metricHessian_neg (hf₂ x), sub_eq_add_neg]

/-- The metric Hessian of a smooth (`C^∞`) scalar function is a smooth section of the bundle of
continuous bilinear forms. -/
theorem contMDiff_metricHessian {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (g.metricHessian f x)) := by
  have hgrad : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ((∞ : ℕ∞ω) + 1)
      (fun y ↦ TotalSpace.mk' E y (lorentzGrad g f y)) univ := by
    simpa using (contMDiff_lorentzGrad g hf).contMDiffOn
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl isOpen_univ hgrad
  have hcomp := g.contMDiff.clm_bundle_comp (contMDiffOn_univ.1 hcov)
  refine hcomp.congr fun x ↦ congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x) ?_
  ext u v
  rfl

end Hessian

/-! ### 2. The Pseudo-Riemannian Metric Laplacian -/

section MetricLaplacian

/-- The **pseudo-Riemannian metric Laplacian** (d'Alembertian / wave operator in Lorentzian
signature) of `f : M → ℝ` at `x : M`, defined as `div(grad_g f)(x)`. -/
def metricLaplacian (f : M → ℝ) (x : M) : ℝ :=
  divVec g.leviCivitaConnection (lorentzGrad g f) x

theorem metricLaplacian_def (f : M → ℝ) (x : M) :
    g.metricLaplacian f x = divVec g.leviCivitaConnection (lorentzGrad g f) x := by
  rfl

/-- The metric Laplacian equals the metric trace of the metric Hessian. -/
theorem metricLaplacian_eq_metricTrace_metricHessian (f : M → ℝ) (x : M) :
    g.metricLaplacian f x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.metricHessian f x).toBilinForm := by
  have hcomp : (g.metricHessian f x).toBilinForm =
      (g x).toBilinForm.compLeft (g.leviCivitaConnection (lorentzGrad g f) x).toLinearMap := by
    ext u v
    rfl
  rw [hcomp, LinearMap.BilinForm.metricTrace_compLeft, ← divVec_def, ← metricLaplacian_def]

/-- Dual-basis formula for the metric Laplacian. -/
theorem metricLaplacian_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : M → ℝ) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) :
    g.metricLaplacian f x =
      ∑ i, g.metricHessian f x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) := by
  rw [g.metricLaplacian_eq_metricTrace_metricHessian f x,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  rfl

/-- **Pseudo-orthonormal basis formula** for the metric Laplacian:
`□ f = ∑ i, ε i * Hess f(b i, b i)` when `g(b i, b j) = δ_{ij} ε_i` with `ε_i² = 1`. -/
theorem metricLaplacian_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : M → ℝ) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    g.metricLaplacian f x = ∑ i, ε i * g.metricHessian f x (b i) (b i) := by
  rw [g.metricLaplacian_eq_metricTrace_metricHessian f x,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]
  rfl

@[simp]
theorem metricLaplacian_const (c : ℝ) (x : M) :
    g.metricLaplacian (fun _ : M ↦ c) x = 0 := by
  rw [g.metricLaplacian_eq_metricTrace_metricHessian, g.metricHessian_const,
    toBilinForm_zero_eq, LinearMap.BilinForm.metricTrace_zero]

@[simp]
theorem metricLaplacian_zero (x : M) : g.metricLaplacian (0 : M → ℝ) x = 0 :=
  g.metricLaplacian_const 0 x

/-- Additivity of the metric Laplacian for `C²` functions. -/
theorem metricLaplacian_add {f₁ f₂ : M → ℝ} (hf₁ : ContMDiff I 𝓘(ℝ) 2 f₁)
    (hf₂ : ContMDiff I 𝓘(ℝ) 2 f₂) (x : M) :
    g.metricLaplacian (f₁ + f₂) x = g.metricLaplacian f₁ x + g.metricLaplacian f₂ x := by
  rw [g.metricLaplacian_eq_metricTrace_metricHessian, g.metricHessian_add hf₁ hf₂ x,
    toBilinForm_add_eq, LinearMap.BilinForm.metricTrace_add,
    ← g.metricLaplacian_eq_metricTrace_metricHessian,
    ← g.metricLaplacian_eq_metricTrace_metricHessian]

/-- Scalar homogeneity of the metric Laplacian at a point where `f` is `C²`. -/
theorem metricLaplacian_smul (c : ℝ) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    g.metricLaplacian (c • f) x = c * g.metricLaplacian f x := by
  rw [g.metricLaplacian_eq_metricTrace_metricHessian, g.metricHessian_smul c hf,
    toBilinForm_smul_eq, LinearMap.BilinForm.metricTrace_smul,
    ← g.metricLaplacian_eq_metricTrace_metricHessian]

/-- Negation law for the metric Laplacian at a point where `f` is `C²`. -/
theorem metricLaplacian_neg {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    g.metricLaplacian (-f) x = -g.metricLaplacian f x := by
  rw [← neg_one_smul ℝ f, g.metricLaplacian_smul (-1) hf, neg_one_mul]

/-- Subtraction law for the metric Laplacian of `C²` functions. -/
theorem metricLaplacian_sub {f₁ f₂ : M → ℝ} (hf₁ : ContMDiff I 𝓘(ℝ) 2 f₁)
    (hf₂ : ContMDiff I 𝓘(ℝ) 2 f₂) (x : M) :
    g.metricLaplacian (f₁ - f₂) x = g.metricLaplacian f₁ x - g.metricLaplacian f₂ x := by
  let nf₂ : M → ℝ := fun y ↦ -f₂ y
  have hnf₂ : ContMDiff I 𝓘(ℝ) 2 nf₂ := hf₂.neg
  have hsub : f₁ - f₂ = f₁ + nf₂ := rfl
  rw [hsub, g.metricLaplacian_add hf₁ hnf₂ x]
  change g.metricLaplacian f₁ x + g.metricLaplacian (-f₂) x =
    g.metricLaplacian f₁ x - g.metricLaplacian f₂ x
  rw [g.metricLaplacian_neg (hf₂ x), sub_eq_add_neg]

end MetricLaplacian

/-! ### 3. Eikonal Norm and the Hamilton--Jacobi Geodesic Theorem -/

section EikonalAndHamiltonJacobi

/-- The **eikonal norm** `g(grad_g f, grad_g f)` of a scalar function `f : M → ℝ` at `x : M`. -/
def eikonalNorm (f : M → ℝ) (x : M) : ℝ :=
  g x (lorentzGrad g f x) (lorentzGrad g f x)

theorem eikonalNorm_def (f : M → ℝ) (x : M) :
    g.eikonalNorm f x = g x (lorentzGrad g f x) (lorentzGrad g f x) := by
  rfl

/-- Express the eikonal norm via the differential evaluated on `lorentzGrad`. -/
theorem eikonalNorm_eq_mvfderiv (f : M → ℝ) (x : M) :
    g.eikonalNorm f x = mvfderiv I f x (lorentzGrad g f x) := by
  rw [eikonalNorm_def, apply_lorentzGrad_apply]

@[simp]
theorem eikonalNorm_const (c : ℝ) (x : M) : g.eikonalNorm (fun _ : M ↦ c) x = 0 := by
  simp only [eikonalNorm_eq_mvfderiv, mvfderiv_const, zero_apply]

/-- Dual-basis formula for the eikonal norm: `g(∇f, ∇f) = ∑ i, df(d_i) * df(b_i)`. -/
theorem eikonalNorm_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : M → ℝ) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) :
    g.eikonalNorm f x =
      ∑ i, mvfderiv I f x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) *
        mvfderiv I f x (b i) := by
  have htr := LinearMap.BilinForm.metricTrace_smulRight (g x).toBilinForm (g.nondegenerate x)
    (mvfderiv I f x).toLinearMap (mvfderiv I f x).toLinearMap
  have hsharp : (g x).toBilinForm.metricSharp (g.nondegenerate x) (mvfderiv I f x).toLinearMap =
      lorentzGrad g f x := by
    symm
    rw [LinearMap.BilinForm.eq_metricSharp_iff]
    intro w
    exact apply_lorentzGrad_apply g f x w
  rw [hsharp] at htr
  rw [g.eikonalNorm_eq_mvfderiv f x, ← ContinuousLinearMap.coe_coe, ← htr,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  rfl

/-- Pseudo-orthonormal basis formula for the eikonal norm:
`g(∇f, ∇f) = ∑ i, ε i * (df(b_i))²`. -/
theorem eikonalNorm_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : M → ℝ) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    g.eikonalNorm f x = ∑ i, ε i * (mvfderiv I f x (b i)) ^ 2 := by
  have htr := LinearMap.BilinForm.metricTrace_smulRight (g x).toBilinForm (g.nondegenerate x)
    (mvfderiv I f x).toLinearMap (mvfderiv I f x).toLinearMap
  have hsharp : (g x).toBilinForm.metricSharp (g.nondegenerate x) (mvfderiv I f x).toLinearMap =
      lorentzGrad g f x := by
    symm
    rw [LinearMap.BilinForm.eq_metricSharp_iff]
    intro w
    exact apply_lorentzGrad_apply g f x w
  rw [hsharp] at htr
  rw [g.eikonalNorm_eq_mvfderiv f x, ← ContinuousLinearMap.coe_coe, ← htr,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    smul_eq_mul, sq]

/-- **Derivative of the eikonal norm**: `d(g(∇f, ∇f))_x(v) = 2 * Hess f_x(∇f_x, v)`. -/
theorem mvfderiv_eikonalNorm {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (v : TangentSpace I x) :
    mvfderiv I (g.eikonalNorm f) x v = 2 * g.metricHessian f x (lorentzGrad g f x) v := by
  have hgrad : MDiffAt (T% (lorentzGrad g f)) x :=
    (g.contMDiffAt_lorentzGrad (n := 1) (by simp)
      (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt (by simp)
  have heq : g.eikonalNorm f = fun y ↦ g y (lorentzGrad g f y) (lorentzGrad g f y) := by
    funext y
    exact g.eikonalNorm_def f y
  rw [heq, g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hgrad hgrad,
    g.apply_comm x (lorentzGrad g f x), ← g.metricHessian_apply, g.metricHessian_symm hf]
  ring

/-- Local open-domain eikonal gradient-geodesic equation: if `g(∇f, ∇f)` is constant on an open
set `u` and `f` is `C²` at `x ∈ u`, then `∇_{∇f} ∇f = 0` at `x`. -/
theorem leviCivitaConnection_lorentzGrad_self_eq_zero_of_eikonalNorm_constOn
    {f : M → ℝ} {u : Set M} (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) {c : ℝ}
    (hconst : ∀ y ∈ u, g.eikonalNorm f y = c) :
    g.leviCivitaConnection (lorentzGrad g f) x (lorentzGrad g f x) = 0 := by
  have hev : g.eikonalNorm f =ᶠ[𝓝 x] fun _ : M ↦ c := by
    filter_upwards [hu.mem_nhds hx] with y hy
    exact hconst y hy
  have hmv0 : mvfderiv I (g.eikonalNorm f) x = 0 := by
    rw [mvfderiv, hev.mfderiv_eq, mfderiv_const]
    rfl
  refine (g.nondegenerate x).1 _ fun v ↦ ?_
  have hmv := g.mvfderiv_eikonalNorm hf v
  rw [hmv0, zero_apply, g.metricHessian_apply] at hmv
  change g x (g.leviCivitaConnection (lorentzGrad g f) x (lorentzGrad g f x)) v = 0
  linarith

/-- If `g(∇f, ∇f)` is globally constant for a `C²` function `f`, then `∇_{∇f} ∇f = 0`
everywhere. -/
theorem leviCivitaConnection_lorentzGrad_self_eq_zero_of_eikonalNorm_const
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {c : ℝ}
    (hconst : ∀ y, g.eikonalNorm f y = c) (x : M) :
    g.leviCivitaConnection (lorentzGrad g f) x (lorentzGrad g f x) = 0 :=
  g.leviCivitaConnection_lorentzGrad_self_eq_zero_of_eikonalNorm_constOn isOpen_univ (mem_univ x)
    (hf x) (fun y _ ↦ hconst y)

/-- **Local Hamilton--Jacobi / eikonal geodesic theorem**: on an open set `u ⊆ M`, if `f` is `C²`
on `u` with constant eikonal norm `g(∇f, ∇f) = c` on `u`, then every integral curve `γ` of
`lorentzGrad g f` on an open parameter set `s` remaining in `u` is a pseudo-Riemannian geodesic on
`s` with constant squared speed `c`. -/
theorem isPseudoGeodesicCurveOn_of_isMIntegralCurveOn_lorentzGrad_on
    [BoundarylessManifold I M] {u : Set M} (hu : IsOpen u) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f u) {c : ℝ} (hconst : ∀ y ∈ u, g.eikonalNorm f y = c)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hγu : ∀ r ∈ s, γ r ∈ u)
    (hγ : IsMIntegralCurveOn γ (lorentzGrad g f) s) :
    g.leviCivitaConnection.IsGeodesicOn γ s ∧
      ∀ r ∈ s, g (γ r) (curveVelocityWithin I γ s r) (curveVelocityWithin I γ s r) = c := by
  have hsu : UniqueDiffOn ℝ s := hs.uniqueDiffOn
  have hgrad_at : ∀ r ∈ s,
      ContMDiffAt I I.tangent 1
        (fun x ↦ (⟨x, lorentzGrad g f x⟩ : TangentBundle I M)) (γ r) :=
    fun r hr ↦ g.contMDiffAt_lorentzGrad (n := 1) (by simp)
      (by simpa only [one_add_one_eq_two] using hf.contMDiffAt (hu.mem_nhds (hγu r hr)))
  have hγ2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s :=
    contMDiffOn_two_of_isMIntegralCurveOn hγ hgrad_at
  have hvel : ∀ r ∈ s, curveVelocityWithin I γ s r = lorentzGrad g f (γ r) := fun r hr ↦
    curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ r hr) (hsu r hr)
  refine ⟨⟨hsu, hγ2, fun r hr ↦ ?_⟩, fun r hr ↦ ?_⟩
  · have hcongr : ∀ᶠ t in 𝓝[s] r, curveVelocityWithin I γ s t = lorentzGrad g f (γ t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hvel t ht
    rw [accelerationWithin_def,
      alongCurveWithin_congr g.leviCivitaConnection γ _ hcongr (hvel r hr),
      alongCurveWithin_pullback g.leviCivitaConnection γ (lorentzGrad g f) (hsu r hr) (hγ r hr)
        ((hgrad_at r hr).mdifferentiableAt (by simp))]
    exact g.leviCivitaConnection_lorentzGrad_self_eq_zero_of_eikonalNorm_constOn hu (hγu r hr)
      (hf.contMDiffAt (hu.mem_nhds (hγu r hr))) hconst
  · rw [hvel r hr, ← g.eikonalNorm_def f (γ r), hconst (γ r) (hγu r hr)]

/-- **Hamilton--Jacobi / eikonal geodesic theorem**: if `f` is `C²` on `M` with globally constant
eikonal norm `g(∇f, ∇f) = c`, then every integral curve `γ` of `lorentzGrad g f` on an open
parameter set `s` is a pseudo-Riemannian geodesic on `s` with constant squared speed `c`. -/
theorem isPseudoGeodesicCurveOn_of_isMIntegralCurveOn_lorentzGrad
    [BoundarylessManifold I M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {c : ℝ}
    (hconst : ∀ y, g.eikonalNorm f y = c) {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (hγ : IsMIntegralCurveOn γ (lorentzGrad g f) s) :
    g.leviCivitaConnection.IsGeodesicOn γ s ∧
      ∀ r ∈ s, g (γ r) (curveVelocityWithin I γ s r) (curveVelocityWithin I γ s r) = c :=
  g.isPseudoGeodesicCurveOn_of_isMIntegralCurveOn_lorentzGrad_on isOpen_univ hf.contMDiffOn
    (fun y _ ↦ hconst y) hs (fun _ _ ↦ mem_univ _) hγ

end EikonalAndHamiltonJacobi

/-! ### 4. Ricci CLM, Starobinsky $R^2$ Tensor, Pure Radiation, and 4D Trace Relation -/

section Starobinsky

/-- The Ricci tensor packaged as a continuous bilinear form via `ricciOp`. -/
def ricciCLM [T2Space M] (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
  (g x).comp (g.ricciOp cov x).toContinuousLinearMap

@[simp, grind =]
theorem ricciCLM_apply [T2Space M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (u v : TangentSpace I x) :
    g.ricciCLM cov x u v = cov.ricciTensor x u v := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
  change g x (g.ricciOp cov x u) v = cov.ricciTensor x u v
  exact g.apply_ricciOp_apply cov x u v

/-- The metric trace of `ricciCLM` equals the scalar curvature. -/
theorem metricTrace_ricciCLM [T2Space M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.ricciCLM cov x).toBilinForm =
      g.scalarCurvature cov x := by
  have hbil : (g.ricciCLM cov x).toBilinForm = cov.ricciTensor x := by
    ext u v
    simp only [ContinuousLinearMap.toBilinForm_apply, ricciCLM_apply]
  rw [hbil, scalarCurvature_def]

/-- The **Starobinsky $R^2$ field tensor**
`(1 + 2 γ R) Ric - (1/2)(2 Λ + R + γ R²) g - 2 γ (Hess R - (□ R) g)`
associated to a smooth nondegenerate metric `g`, cosmological constant `Λ`, and coupling `γ`. -/
def starobinskyTensor [T2Space M] (Λ γ : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let R := g.scalarCurvature g.leviCivitaConnection
  (1 + 2 * γ * R x) • g.ricciCLM g.leviCivitaConnection x -
    ((1 / 2 : ℝ) * (2 * Λ + R x + γ * R x ^ 2)) • g x -
    (2 * γ) • (g.metricHessian R x - g.metricLaplacian R x • g x)

theorem starobinskyTensor_def [T2Space M]
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞] (Λ γ : ℝ) (x : M) :
    g.starobinskyTensor Λ γ x =
      let R := g.scalarCurvature g.leviCivitaConnection
      (1 + 2 * γ * R x) • g.ricciCLM g.leviCivitaConnection x -
        ((1 / 2 : ℝ) * (2 * Λ + R x + γ * R x ^ 2)) • g x -
        (2 * γ) • (g.metricHessian R x - g.metricLaplacian R x • g x) := by
  rw [starobinskyTensor]

theorem starobinskyTensor_apply [T2Space M]
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞] (Λ γ : ℝ) (x : M)
    (u v : TangentSpace I x) :
    let R := g.scalarCurvature g.leviCivitaConnection
    g.starobinskyTensor Λ γ x u v =
      (1 + 2 * γ * R x) * g.leviCivitaConnection.ricciTensor x u v -
        (1 / 2 : ℝ) * (2 * Λ + R x + γ * R x ^ 2) * g x u v -
        2 * γ * (g.metricHessian R x u v - g.metricLaplacian R x * g x u v) := by
  rw [g.starobinskyTensor_def Λ γ x]
  simp only [sub_apply, smul_apply, smul_eq_mul, ricciCLM_apply, mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- The **pure radiation stress-energy tensor** `ε (g(L, ·) ⊗ g(L, ·))` of a scalar energy
density `ε : M → ℝ` and vector field `L`. -/
def pureRadiationTensor (ε : M → ℝ) (L : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ε x • (g x (L x)).smulRight (g x (L x))

omit [FiniteDimensional ℝ E] in
theorem pureRadiationTensor_def (ε : M → ℝ) (L : Π x : M, TangentSpace I x) (x : M) :
    g.pureRadiationTensor ε L x = ε x • (g x (L x)).smulRight (g x (L x)) := by
  rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem pureRadiationTensor_apply (ε : M → ℝ) (L : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    g.pureRadiationTensor ε L x u v = ε x * (g x (L x) u * g x (L x) v) := by
  simp only [pureRadiationTensor_def, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- The **metric trace of the pure radiation tensor** is `ε x * g x (L x) (L x)`. -/
theorem metricTrace_pureRadiationTensor (ε : M → ℝ) (L : Π x : M, TangentSpace I x) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (g.pureRadiationTensor ε L x).toBilinForm =
      ε x * g x (L x) (L x) := by
  have hbil : (g.pureRadiationTensor ε L x).toBilinForm =
      ε x • ((g x (L x)).toLinearMap.smulRight (g x (L x)).toLinearMap) := by
    ext u v
    simp only [ContinuousLinearMap.toBilinForm_apply, pureRadiationTensor_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
  have hsharp : (g x).toBilinForm.metricSharp (g.nondegenerate x) (g x (L x)).toLinearMap =
      L x := by
    symm
    rw [LinearMap.BilinForm.eq_metricSharp_iff]
    intro w
    rfl
  rw [hbil, LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smulRight,
    hsharp]
  rfl

/-- The metric trace of a pure radiation tensor vanishes wherever `L` is null. -/
theorem metricTrace_pureRadiationTensor_eq_zero_of_isNull (ε : M → ℝ)
    {L : Π x : M, TangentSpace I x} {x : M} (hnull : g x (L x) (L x) = 0) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (g.pureRadiationTensor ε L x).toBilinForm = 0 := by
  rw [g.metricTrace_pureRadiationTensor ε L x, hnull, mul_zero]

/-- The **Starobinsky $R^2$ field equation** `starobinskyTensor g Λ γ x = κ² • T x`. -/
def IsR2FieldEq [T2Space M] (Λ γ κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x : M, g.starobinskyTensor Λ γ x = (κ ^ 2) • T x

theorem isR2FieldEq_def [T2Space M] (Λ γ κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsR2FieldEq Λ γ κ T ↔ ∀ x : M, g.starobinskyTensor Λ γ x = (κ ^ 2) • T x :=
  Iff.rfl

@[simp, grind =]
theorem isR2FieldEq_iff [T2Space M] (Λ γ κ : ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsR2FieldEq Λ γ κ T ↔ ∀ x : M, g.starobinskyTensor Λ γ x = (κ ^ 2) • T x :=
  Iff.rfl

/-- When scalar curvature is constant `R₀` everywhere, the Hessian and Laplacian terms in the
Starobinsky tensor vanish identically. -/
theorem starobinskyTensor_eq_of_scalarCurvature_eq_const [T2Space M]
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞] (Λ γ R₀ : ℝ)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀) (x : M) :
    g.starobinskyTensor Λ γ x =
      (1 + 2 * γ * R₀) • g.ricciCLM g.leviCivitaConnection x -
        ((1 / 2 : ℝ) * (2 * Λ + R₀ + γ * R₀ ^ 2)) • g x := by
  have hRfun : g.scalarCurvature g.leviCivitaConnection = fun _ : M ↦ R₀ := funext hR
  rw [g.starobinskyTensor_def Λ γ x, hRfun]
  dsimp only
  rw [g.metricHessian_const, g.metricLaplacian_const, zero_smul, sub_zero, smul_zero, sub_zero]

/-- **Exact 4D Starobinsky trace formula** for constant scalar curvature `R₀`: the `± 2 γ R₀²`
terms cancel identically, giving `tr_g(starobinskyTensor Λ γ x) = -4 Λ - R₀`. -/
theorem metricTrace_starobinskyTensor_of_const_dim4 [T2Space M]
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hdim : Module.finrank ℝ E = 4) (Λ γ R₀ : ℝ)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (g.starobinskyTensor Λ γ x).toBilinForm = -4 * Λ - R₀ := by
  have hfin : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 4 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
    norm_num
  rw [g.starobinskyTensor_eq_of_scalarCurvature_eq_const Λ γ R₀ hR x,
    toBilinForm_sub_eq, LinearMap.BilinForm.metricTrace_sub,
    toBilinForm_smul_eq, LinearMap.BilinForm.metricTrace_smul,
    toBilinForm_smul_eq, LinearMap.BilinForm.metricTrace_smul,
    g.metricTrace_ricciCLM g.leviCivitaConnection x, hR x,
    LinearMap.BilinForm.metricTrace_self, hfin]
  ring

/-- In dimension `4`, any constant-scalar-curvature solution to the Starobinsky $R^2$ field
equation with null pure-radiation source satisfies `Λ = -R₀ / 4`. -/
theorem eq_neg_div_four_of_isR2FieldEq_pureRadiation [T2Space M] [Nonempty M]
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hdim : Module.finrank ℝ E = 4) {Λ γ κ R₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    {ε : M → ℝ} {L : Π y : M, TangentSpace I y}
    (hnull : ∀ y : M, g y (L y) (L y) = 0)
    (heq : g.IsR2FieldEq Λ γ κ (g.pureRadiationTensor ε L)) :
    Λ = -R₀ / 4 := by
  let x := Classical.arbitrary M
  have htr := congrArg
    (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦
      (g x).toBilinForm.metricTrace (g.nondegenerate x) B.toBilinForm)
    (heq x)
  rw [g.metricTrace_starobinskyTensor_of_const_dim4 hdim Λ γ R₀ hR x,
    toBilinForm_smul_eq, LinearMap.BilinForm.metricTrace_smul,
    g.metricTrace_pureRadiationTensor_eq_zero_of_isNull ε (hnull x), mul_zero] at htr
  linarith

end Starobinsky

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 5. Genuine Non-Vacuity and Separation Witnesses -/

namespace PseudoRiemannian

open TauCeti TauCeti.Manifold

section Minkowski3Witnesses

private def mhProjE3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i

private def mhE3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ i

private def mhE3T (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm (mhE3 i)

private lemma mhE3T_apply (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) (mhE3T i y) = mhE3 i :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private lemma minkowskiMetric3_isMetricCompatible_flat :
    minkowskiMetric3.IsMetricCompatible
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) := by
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  have hfY : DifferentiableAt ℝ Y x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
  have hfZ : DifferentiableAt ℝ Z x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
  have hd := (minkowskiBilin3CLM.isBoundedBilinearMap.hasFDerivAt (p := (Y x, Z x))).comp x
    (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
  have hfun : (fun y ↦ minkowskiMetric3 y (Y y) (Z y)) =
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        minkowskiBilin3CLM p.1 p.2) ∘ fun y ↦ (Y y, Z y) :=
    funext fun y ↦ minkowskiMetric3_apply y (Y y) (Z y)
  rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply, NormedSpace.fromTangentSpace]
  rw [minkowskiMetric3_apply, minkowskiMetric3_apply]
  change minkowskiBilin3CLM (Y x) (fderiv ℝ Z x (tangentSpaceCastModel _ x v)) +
      minkowskiBilin3CLM (fderiv ℝ Y x (tangentSpaceCastModel _ x v)) (Z x) =
    minkowskiBilin3CLM (CovariantDerivative.leviCivitaConnection _ _ Y x v) (Z x) +
      minkowskiBilin3CLM (Y x) (CovariantDerivative.leviCivitaConnection _ _ Z x v)
  have hY'' : tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) Y x v) =
      fderiv ℝ Y x (tangentSpaceCastModel _ x v) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      leviCivitaConnection_eq_fderiv_model_space (x := x) hfY (tangentSpaceCastModel _ x v)
  have hZ'' : tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) Z x v) =
      fderiv ℝ Z x (tangentSpaceCastModel _ x v) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      leviCivitaConnection_eq_fderiv_model_space (x := x) hfZ (tangentSpaceCastModel _ x v)
  change (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) Y x v : EuclideanSpace ℝ (Fin 3)) =
    fderiv ℝ Y x (tangentSpaceCastModel _ x v) at hY''
  change (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) Z x v : EuclideanSpace ℝ (Fin 3)) =
    fderiv ℝ Z x (tangentSpaceCastModel _ x v) at hZ''
  rw [hY'', hZ'', add_comm]

private lemma leviCivitaConnection_minkowskiMetric3_apply
    {Y : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x}
    {x : EuclideanSpace ℝ (Fin 3)} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    minkowskiMetric3.leviCivitaConnection Y x v =
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) Y x v :=
  minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    ⟨minkowskiMetric3_isMetricCompatible_flat,
      CovariantDerivative.torsion_leviCivitaConnection_eq_zero _⟩ hY v

private lemma minkowskiMetric3_basis_orthonormal (x : EuclideanSpace ℝ (Fin 3)) :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm.toLinearEquiv
    let ε : Fin 3 → ℝ := ![1, 1, -1]
    (∀ i, ε i ^ 2 = 1) ∧
      ∀ i j, minkowskiMetric3 x (b i) (b j) = if i = j then ε i else 0 := by
  intro b ε
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [ε], fun i j ↦ ?_⟩
  rw [minkowskiMetric3_apply]
  change minkowskiBilin3CLM (mhE3 i) (mhE3 j) = if i = j then ε i else 0
  fin_cases i <;> fin_cases j <;> simp [mhE3, ε]

private lemma mvfderiv_coord3 (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x v =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x v) i := by
  have h : (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) = mhProjE3 i := rfl
  rw [mvfderiv_eq_fderiv, h, (mhProjE3 i).fderiv]
  rfl

private lemma mvfderiv_coord3_sq (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i ^ 2) x v =
      2 * x i * (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x v) i := by
  have hp : HasFDerivAt (mhProjE3 i) (mhProjE3 i) x := (mhProjE3 i).hasFDerivAt
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i ^ 2)
      ((2 * x i) • mhProjE3 i) x := by
    refine (hp.pow 2).congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul, mhProjE3, EuclideanSpace.proj, PiLp.proj_apply]
    ring
  rw [mvfderiv_eq_fderiv, hsq.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_apply,
    smul_eq_mul, mhProjE3, EuclideanSpace.proj, PiLp.proj_apply, NormedSpace.fromTangentSpace]

private lemma lorentzGrad_minkowskiMetric3_sq_zero (y : EuclideanSpace ℝ (Fin 3)) :
    lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2) y = (2 * y 0) • mhE3T 0 y := by
  symm
  rw [eq_lorentzGrad_iff]
  intro v
  rw [mvfderiv_coord3_sq 0 y v, minkowskiMetric3_apply]
  change minkowskiBilin3CLM ((2 * y 0) • mhE3 0) (tangentSpaceCastModel _ y v) =
    2 * y 0 * (tangentSpaceCastModel _ y v) 0
  simp [mhE3]

private lemma lorentzGrad_minkowskiMetric3_wave (y : EuclideanSpace ℝ (Fin 3)) :
    lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2 + z 2 ^ 2) y =
      (2 * y 0) • mhE3T 0 y - (2 * y 2) • mhE3T 2 y := by
  symm
  rw [eq_lorentzGrad_iff]
  intro v
  have hd0 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ)
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 ^ 2) y :=
    (((mhProjE3 0).contDiff (n := ∞)).pow 2).contMDiff.mdifferentiable (by simp) y
  have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ)
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2 ^ 2) y :=
    (((mhProjE3 2).contDiff (n := ∞)).pow 2).contMDiff.mdifferentiable (by simp) y
  have hsum : (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 ^ 2 + z 2 ^ 2) =
      (fun z ↦ z 0 ^ 2) + (fun z ↦ z 2 ^ 2) := rfl
  rw [hsum, mvfderiv_add hd0 hd2, add_apply, mvfderiv_coord3_sq 0 y v, mvfderiv_coord3_sq 2 y v,
    minkowskiMetric3_apply]
  change minkowskiBilin3CLM ((2 * y 0) • mhE3 0 - (2 * y 2) • mhE3 2)
      (tangentSpaceCastModel _ y v) =
    2 * y 0 * (tangentSpaceCastModel _ y v) 0 + 2 * y 2 * (tangentSpaceCastModel _ y v) 2
  simp [mhE3]

private lemma leviCivitaConnection_lorentzGrad_sq_zero
    (x : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    minkowskiMetric3.leviCivitaConnection (lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2)) x v =
      (2 * (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x v) 0) • mhE3T 0 x := by
  have hgrad : lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2) =
      fun y ↦ (2 * y 0) • mhE3T 0 y :=
    funext lorentzGrad_minkowskiMetric3_sq_zero
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 * y 0) • mhE3 0) x :=
    ((differentiableAt_const (2 : ℝ)).mul (mhProjE3 0).differentiableAt).smul_const _
  have hmd : MDiffAt (T% (lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2))) x := by
    rw [hgrad]
    exact mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hd
  rw [leviCivitaConnection_minkowskiMetric3_apply hmd v]
  have heq := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
    (leviCivitaConnection_eq_fderiv_model_space
      (V := lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2)) (x := x)
      (by rw [hgrad]; exact hd) (tangentSpaceCastModel _ x v))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at heq
  have hfun : (lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2) :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      fun y ↦ (2 * y 0) • mhE3 0 := hgrad
  have hhas : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 * y 0) • mhE3 0)
      (((2 : ℝ) • mhProjE3 0).smulRight (mhE3 0)) x :=
    ((mhProjE3 0).hasFDerivAt.const_mul (2 : ℝ)).smul_const (mhE3 0)
  rw [heq, hfun, hhas.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, mhProjE3,
    EuclideanSpace.proj, PiLp.proj_apply, map_smul]
  rfl

private lemma leviCivitaConnection_lorentzGrad_wave
    (x : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    minkowskiMetric3.leviCivitaConnection
        (lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2 + z 2 ^ 2)) x v =
      (2 * (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x v) 0) • mhE3T 0 x -
        (2 * (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x v) 2) • mhE3T 2 x := by
  have hgrad : lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2 + z 2 ^ 2) =
      fun y ↦ (2 * y 0) • mhE3T 0 y - (2 * y 2) • mhE3T 2 y :=
    funext lorentzGrad_minkowskiMetric3_wave
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 * y 0) • mhE3 0) x :=
    ((differentiableAt_const (2 : ℝ)).mul (mhProjE3 0).differentiableAt).smul_const _
  have hd2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 * y 2) • mhE3 2) x :=
    ((differentiableAt_const (2 : ℝ)).mul (mhProjE3 2).differentiableAt).smul_const _
  have hmd : MDiffAt (T% (lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2 + z 2 ^ 2))) x := by
    rw [hgrad]
    exact mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (hd0.sub hd2)
  rw [leviCivitaConnection_minkowskiMetric3_apply hmd v]
  have heq := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
    (leviCivitaConnection_eq_fderiv_model_space
      (V := lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2 + z 2 ^ 2)) (x := x)
      (by rw [hgrad]; exact hd0.sub hd2) (tangentSpaceCastModel _ x v))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at heq
  have hfun : (lorentzGrad minkowskiMetric3 (fun z ↦ z 0 ^ 2 + z 2 ^ 2) :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      fun y ↦ (2 * y 0) • mhE3 0 - (2 * y 2) • mhE3 2 := hgrad
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 * y 0) • mhE3 0)
      (((2 : ℝ) • mhProjE3 0).smulRight (mhE3 0)) x :=
    ((mhProjE3 0).hasFDerivAt.const_mul (2 : ℝ)).smul_const (mhE3 0)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 * y 2) • mhE3 2)
      (((2 : ℝ) • mhProjE3 2).smulRight (mhE3 2)) x :=
    ((mhProjE3 2).hasFDerivAt.const_mul (2 : ℝ)).smul_const (mhE3 2)
  have hsub :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 * y 0) • mhE3 0 - (2 * y 2) • mhE3 2)
        (((2 : ℝ) • mhProjE3 0).smulRight (mhE3 0) -
          ((2 : ℝ) • mhProjE3 2).smulRight (mhE3 2)) x :=
    h0.sub h2
  rw [heq, hfun, hsub.fderiv]
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, mhProjE3, EuclideanSpace.proj, PiLp.proj_apply, map_sub, map_smul]
  rfl

/-- **Metric Laplacian wave witness on Minkowski 3-space**: `□(x₀² + x₂²) = 0`, whereas
`□(x₀²) = 2 ≠ 0`. -/
theorem minkowskiMetric3_metricLaplacian_witnesses (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiMetric3.metricLaplacian (fun y ↦ y 0 ^ 2 + y 2 ^ 2) x = 0 ∧
      minkowskiMetric3.metricLaplacian (fun y ↦ y 0 ^ 2) x = 2 ∧
      (2 : ℝ) ≠ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm.toLinearEquiv
  let ε : Fin 3 → ℝ := ![1, 1, -1]
  have ⟨hε, hb⟩ := minkowskiMetric3_basis_orthonormal x
  refine ⟨?_, ?_, by norm_num⟩
  · rw [minkowskiMetric3.metricLaplacian_eq_sum_pseudoOrthonormal _ x b ε hε hb]
    simp only [Fin.sum_univ_three, ContMDiffNondegenerateMetric.metricHessian_apply,
      leviCivitaConnection_lorentzGrad_wave, minkowskiMetric3_apply, b, ε]
    change 1 * minkowskiBilin3CLM
        ((2 * (mhE3 0) 0) • mhE3 0 - (2 * (mhE3 0) 2) • mhE3 2) (mhE3 0) +
      1 * minkowskiBilin3CLM
        ((2 * (mhE3 1) 0) • mhE3 0 - (2 * (mhE3 1) 2) • mhE3 2) (mhE3 1) +
      (-1) * minkowskiBilin3CLM
        ((2 * (mhE3 2) 0) • mhE3 0 - (2 * (mhE3 2) 2) • mhE3 2) (mhE3 2) = 0
    simp [mhE3]
  · rw [minkowskiMetric3.metricLaplacian_eq_sum_pseudoOrthonormal _ x b ε hε hb]
    simp only [Fin.sum_univ_three, ContMDiffNondegenerateMetric.metricHessian_apply,
      leviCivitaConnection_lorentzGrad_sq_zero, minkowskiMetric3_apply, b, ε]
    change 1 * minkowskiBilin3CLM ((2 * (mhE3 0) 0) • mhE3 0) (mhE3 0) +
      1 * minkowskiBilin3CLM ((2 * (mhE3 1) 0) • mhE3 0) (mhE3 1) +
      (-1) * minkowskiBilin3CLM ((2 * (mhE3 2) 0) • mhE3 0) (mhE3 2) = 2
    simp [mhE3]

/-- **Hamilton--Jacobi witness on Minkowski 3-space**:
1. `f(x) = x 0` satisfies `eikonalNorm = 1`, and its integral curve `t ↦ p + t • e₀` is a
   pseudo-Riemannian geodesic with squared speed `1`;
2. `g(x) = x 0 ^ 2` does not have constant `eikonalNorm`, and `∇_{grad g} grad g ≠ 0` at `e₀`. -/
theorem minkowskiMetric3_hamiltonJacobi_witnesses (p : EuclideanSpace ℝ (Fin 3)) :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
    (∀ y, minkowskiMetric3.eikonalNorm (fun x ↦ x 0) y = 1) ∧
      minkowskiMetric3.leviCivitaConnection.IsGeodesicOn (fun t : ℝ ↦ p + t • e₀) univ ∧
      (∀ r : ℝ, minkowskiMetric3 (p + r • e₀)
        (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun t : ℝ ↦ p + t • e₀) univ r)
        (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun t : ℝ ↦ p + t • e₀) univ r) =
          1) ∧
      minkowskiMetric3.eikonalNorm (fun x ↦ x 0 ^ 2) 0 ≠
        minkowskiMetric3.eikonalNorm (fun x ↦ x 0 ^ 2) e₀ ∧
      minkowskiMetric3.leviCivitaConnection (lorentzGrad minkowskiMetric3 (fun x ↦ x 0 ^ 2))
        e₀ (lorentzGrad minkowskiMetric3 (fun x ↦ x 0 ^ 2) e₀) ≠ 0 := by
  intro e₀
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 2
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := by
    rw [contMDiff_iff_contDiff]
    exact (mhProjE3 0).contDiff
  have hgrad : lorentzGrad minkowskiMetric3 (fun x ↦ x 0) = mhE3T 0 := by
    funext y
    symm
    rw [eq_lorentzGrad_iff]
    intro v
    rw [mvfderiv_coord3 0 y v, minkowskiMetric3_apply]
    change minkowskiBilin3CLM (mhE3 0) (tangentSpaceCastModel _ y v) =
      (tangentSpaceCastModel _ y v) 0
    simp [mhE3]
  have heik : ∀ y, minkowskiMetric3.eikonalNorm (fun x ↦ x 0) y = 1 := fun y ↦ by
    rw [ContMDiffNondegenerateMetric.eikonalNorm_def, hgrad, minkowskiMetric3_apply]
    change minkowskiBilin3CLM (mhE3 0) (mhE3 0) = 1
    simp [mhE3]
  have hint : IsMIntegralCurveOn (fun t : ℝ ↦ p + t • e₀)
      (lorentzGrad minkowskiMetric3 (fun x ↦ x 0)) univ := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ p + s • e₀) e₀ t := by
      simpa using ((hasDerivAt_id t).smul_const e₀).const_add p
    rw [hgrad]
    exact hline.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  obtain ⟨hgeo, hspd⟩ :=
    minkowskiMetric3.isPseudoGeodesicCurveOn_of_isMIntegralCurveOn_lorentzGrad hf heik isOpen_univ
      hint
  have heik0 : minkowskiMetric3.eikonalNorm (fun x ↦ x 0 ^ 2) 0 = 0 := by
    rw [ContMDiffNondegenerateMetric.eikonalNorm_def, lorentzGrad_minkowskiMetric3_sq_zero,
      minkowskiMetric3_apply]
    change minkowskiBilin3CLM ((2 * (0 : EuclideanSpace ℝ (Fin 3)) 0) • mhE3 0)
        ((2 * (0 : EuclideanSpace ℝ (Fin 3)) 0) • mhE3 0) = 0
    rw [minkowskiBilin3CLM_apply]
    simp
  have heik1 : minkowskiMetric3.eikonalNorm (fun x ↦ x 0 ^ 2) e₀ = 4 := by
    rw [ContMDiffNondegenerateMetric.eikonalNorm_def, lorentzGrad_minkowskiMetric3_sq_zero,
      minkowskiMetric3_apply]
    change minkowskiBilin3CLM ((2 * (mhE3 0) 0) • mhE3 0) ((2 * (mhE3 0) 0) • mhE3 0) = 4
    simp [mhE3]; norm_num
  have hcov2 :
      minkowskiMetric3.leviCivitaConnection (lorentzGrad minkowskiMetric3 (fun x ↦ x 0 ^ 2)) e₀
        (lorentzGrad minkowskiMetric3 (fun x ↦ x 0 ^ 2) e₀) =
        (4 : ℝ) • mhE3T 0 e₀ := by
    rw [lorentzGrad_minkowskiMetric3_sq_zero, leviCivitaConnection_lorentzGrad_sq_zero]
    change (2 * ((2 * (mhE3 0) 0) • mhE3 0) 0) • mhE3T 0 e₀ = (4 : ℝ) • mhE3T 0 e₀
    simp [mhE3]; norm_num
  refine ⟨heik, hgeo, fun r ↦ hspd r (mem_univ r), ?_, ?_⟩
  · rw [heik0, heik1]; norm_num
  · rw [hcov2]
    intro h0
    have h0' := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e₀) h0
    simp only [map_smul, mhE3T_apply, map_zero] at h0'
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0'
    simp [mhE3] at hc

end Minkowski3Witnesses

section Minkowski4R2Witnesses

private def mhProjE4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj i

private def mhBilin4CLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  -((mhProjE4 0).smulRight (mhProjE4 0)) + (mhProjE4 1).smulRight (mhProjE4 1) +
    (mhProjE4 2).smulRight (mhProjE4 2) + (mhProjE4 3).smulRight (mhProjE4 3)

private lemma mhBilin4CLM_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    mhBilin4CLM u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [mhBilin4CLM, add_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, mhProjE4, EuclideanSpace.proj]
  rfl

private lemma mhBilin4CLM_isSymm : mhBilin4CLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, mhBilin4CLM_apply]; ring⟩

private lemma mhBilin4CLM_nondegenerate : mhBilin4CLM.toBilinForm.Nondegenerate := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 4),
      (∀ v, mhBilin4CLM.toBilinForm u v = 0) → u = 0 := by
    intro u hu
    ext i
    have hi := hu (b i)
    simp only [ContinuousLinearMap.toBilinForm_apply, mhBilin4CLM_apply, b,
      EuclideanSpace.basisFun_apply, PiLp.single_apply] at hi
    fin_cases i <;>
    · dsimp only at hi ⊢
      norm_num at hi
      simpa using hi
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [mhBilin4CLM_isSymm.eq]; exact hv u⟩

private def mhMetric4 :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) :=
  constNondegenerateMetric mhBilin4CLM mhBilin4CLM_isSymm mhBilin4CLM_nondegenerate

private lemma mhMetric4_apply (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    mhMetric4 x u v = mhBilin4CLM u v :=
  constNondegenerateMetric_apply mhBilin4CLM mhBilin4CLM_isSymm mhBilin4CLM_nondegenerate x u v

private lemma curvatureTensor_mhMetric4 (x : EuclideanSpace ℝ (Fin 4)) :
    let _ : ContMDiffCovariantDerivative mhMetric4.leviCivitaConnection ∞ :=
      mhMetric4.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    mhMetric4.leviCivitaConnection.curvatureTensor x = 0 := by
  let _ : ContMDiffCovariantDerivative mhMetric4.leviCivitaConnection ∞ :=
    mhMetric4.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let covM := mhMetric4.leviCivitaConnection
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4))
  ext u v w
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) ∞ w
  rw [covM.curvatureTensor_apply x hU hV hW, curvatureOperator_apply]
  have h1 : (fun y ↦ covM W y (V y)) = fun y ↦ cov0 W y (V y) := funext fun y ↦ by
    dsimp only [covM, mhMetric4]
    exact leviCivitaConnection_constNondegenerateMetric_apply mhBilin4CLM
      mhBilin4CLM_isSymm mhBilin4CLM_nondegenerate
      ((hW y).mdifferentiableAt (by simp)) (V y)
  have h2 : (fun y ↦ covM W y (U y)) = fun y ↦ cov0 W y (U y) := funext fun y ↦ by
    dsimp only [covM, mhMetric4]
    exact leviCivitaConnection_constNondegenerateMetric_apply mhBilin4CLM
      mhBilin4CLM_isSymm mhBilin4CLM_nondegenerate
      ((hW y).mdifferentiableAt (by simp)) (U y)
  have hCW : CMDiff ∞ (T% (fun y ↦ cov0 W y (V y))) := cov0.contMDiff_apply hV hW
  have hCU : CMDiff ∞ (T% (fun y ↦ cov0 W y (U y))) := cov0.contMDiff_apply hU hW
  have h3 : covM (fun y ↦ cov0 W y (V y)) x (U x) = cov0 (fun y ↦ cov0 W y (V y)) x (U x) := by
    dsimp only [covM, mhMetric4]
    exact leviCivitaConnection_constNondegenerateMetric_apply mhBilin4CLM
      mhBilin4CLM_isSymm mhBilin4CLM_nondegenerate
      ((hCW x).mdifferentiableAt (by simp)) (U x)
  have h4 : covM (fun y ↦ cov0 W y (U y)) x (V x) = cov0 (fun y ↦ cov0 W y (U y)) x (V x) := by
    dsimp only [covM, mhMetric4]
    exact leviCivitaConnection_constNondegenerateMetric_apply mhBilin4CLM
      mhBilin4CLM_isSymm mhBilin4CLM_nondegenerate
      ((hCU x).mdifferentiableAt (by simp)) (V x)
  have h5 : covM W x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U V x) =
      cov0 W x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U V x) := by
    dsimp only [covM, mhMetric4]
    exact leviCivitaConnection_constNondegenerateMetric_apply mhBilin4CLM
      mhBilin4CLM_isSymm mhBilin4CLM_nondegenerate
      ((hW x).mdifferentiableAt (by simp)) _
  rw [h1, h2, h3, h4, h5, ← curvatureOperator_apply (cov := cov0),
    ← cov0.curvatureTensor_apply x hU hV hW, curvatureTensor_leviCivitaConnection_model_space x]

private lemma isLorentzianMetric_mhMetric4 : IsLorentzianMetric 3 mhMetric4 := by
  rw [isLorentzianMetric_iff]
  intro x
  let Φ₀ : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] (Fin 3 ⊕ Fin 1 → ℝ) :=
    { toFun := fun v ↦ Sum.elim (fun j : Fin 3 ↦ v j.succ) (fun _ ↦ v 0)
      invFun := fun p ↦ (WithLp.equiv 2 (Fin 4 → ℝ)).symm
        (Fin.cons (p (Sum.inr 0)) (fun j : Fin 3 ↦ p (Sum.inl j)))
      left_inv := fun v ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun p ↦ by ext s; rcases s with j | j <;> [skip; fin_cases j] <;> simp
      map_add' := fun u v ↦ by ext s; rcases s with j | j <;> simp
      map_smul' := fun c v ↦ by ext s; rcases s with j | j <;> simp }
  let e : (mhMetric4 x).toBilinForm.toQuadraticMap.IsometryEquiv
      (QuadraticForm.realSignatureForm 3 1) :=
    { toLinearEquiv :=
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).toLinearEquiv.trans Φ₀
      map_app' := fun v ↦ by
        let w : EuclideanSpace ℝ (Fin 4) :=
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x v
        change (QuadraticForm.realSignatureForm 3 1) (Φ₀ w) = mhBilin4CLM w w
        rw [mhBilin4CLM_apply]
        simp [Φ₀, QuadraticForm.realSignatureForm_apply, Fin.sum_univ_three]
        ring }
  have hnd : (mhMetric4 x).toBilinForm.toQuadraticMap.Nondegenerate :=
    (mhMetric4.nondegenerate x).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp (mhMetric4.symm x))
  have hsig :=
    (QuadraticForm.equivalent_realSignatureForm_iff_sigPos_eq_and_sigNeg_eq hnd 3 1).1 ⟨e⟩
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; exact hsig.1
  · rw [ContMDiffNondegenerateMetric.signature_snd]; exact hsig.2

/-- **4D Minkowski $R^2$ field equation non-vacuity and separation witness**:
on flat 4D Minkowski space `E₁⁴` (`g = constNondegenerateMetric B hsymm hnd` with
`B u v = -u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃` and Lorentzian signature `(3, 1)`) equipped with the
constant nonzero null vector field `L = e₀ + e₁`, `IsR2FieldEq` with pure radiation (`ε = 0`)
holds for `Λ = 0` and fails for `Λ = 1`. -/
theorem minkowski4_isR2FieldEq_witnesses (γ : ℝ) :
    ∃ (B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate),
      let g := constNondegenerateMetric B hsymm hnd
      let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ 0
      let e₁ := EuclideanSpace.basisFun (Fin 4) ℝ 1
      let L : Π x : EuclideanSpace ℝ (Fin 4),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := fun _ ↦ e₀ + e₁
      (∀ u v, B u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ∧
        IsLorentzianMetric 3 g ∧
        (∀ x, L x ≠ 0 ∧ g x (L x) (L x) = 0) ∧
        g.IsR2FieldEq 0 γ 1 (g.pureRadiationTensor (fun _ ↦ 0) L) ∧
        ¬ g.IsR2FieldEq 1 γ 1 (g.pureRadiationTensor (fun _ ↦ 0) L) := by
  let _ : ContMDiffCovariantDerivative mhMetric4.leviCivitaConnection ∞ :=
    mhMetric4.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 4) ℝ 1
  let L : Π x : EuclideanSpace ℝ (Fin 4),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := fun _ ↦ e₀ + e₁
  refine ⟨mhBilin4CLM, mhBilin4CLM_isSymm, mhBilin4CLM_nondegenerate, ?_⟩
  change (∀ u v, mhBilin4CLM u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ∧
    IsLorentzianMetric 3 mhMetric4 ∧
    (∀ x, L x ≠ 0 ∧ mhMetric4 x (L x) (L x) = 0) ∧
    mhMetric4.IsR2FieldEq 0 γ 1 (mhMetric4.pureRadiationTensor (fun _ ↦ 0) L) ∧
    ¬ mhMetric4.IsR2FieldEq 1 γ 1 (mhMetric4.pureRadiationTensor (fun _ ↦ 0) L)
  have hL : ∀ x, L x ≠ 0 ∧ mhMetric4 x (L x) (L x) = 0 := fun x ↦ by
    refine ⟨?_, ?_⟩
    · intro h0
      have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) h0
      simp only [L, PiLp.add_apply, e₀, e₁, EuclideanSpace.basisFun_apply, PiLp.single_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, ↓reduceIte, add_zero] at hc
      change (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 4)) 0 at hc
      simp at hc
    · rw [mhMetric4_apply, mhBilin4CLM_apply]
      simp [e₀, e₁]
  have hR : ∀ y, mhMetric4.scalarCurvature mhMetric4.leviCivitaConnection y = 0 :=
    fun y ↦ mhMetric4.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ y
      (curvatureTensor_mhMetric4 y)
  have hRic : ∀ y, mhMetric4.leviCivitaConnection.ricciTensor y = 0 := fun y ↦
    mhMetric4.leviCivitaConnection.ricciTensor_eq_zero_of_curvatureTensor_eq_zero y
      (curvatureTensor_mhMetric4 y)
  refine ⟨mhBilin4CLM_apply, isLorentzianMetric_mhMetric4, hL, ?_, ?_⟩
  · rw [ContMDiffNondegenerateMetric.isR2FieldEq_iff]
    intro x
    rw [mhMetric4.starobinskyTensor_eq_of_scalarCurvature_eq_const 0 γ 0 hR x]
    ext u v
    simp only [sub_apply, smul_apply, ContMDiffNondegenerateMetric.ricciCLM_apply, hRic x,
      LinearMap.zero_apply, ContMDiffNondegenerateMetric.pureRadiationTensor_apply, smul_eq_mul,
      zero_mul, mul_zero, add_zero]
    ring
  · intro heq
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    have hlam := mhMetric4.eq_neg_div_four_of_isR2FieldEq_pureRadiation hdim hR
      (fun y ↦ (hL y).2) heq
    norm_num at hlam

end Minkowski4R2Witnesses

end PseudoRiemannian

end
