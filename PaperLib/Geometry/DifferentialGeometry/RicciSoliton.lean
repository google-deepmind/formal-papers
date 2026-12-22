module

public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Gradient Ricci Solitons, Hamilton's Conservation Law, and Compact Rigidity

Building on the Bakry–Émery Ricci tensor and drift Laplacian in
`PaperLib.Geometry.DifferentialGeometry.BakryEmery`, this module develops gradient Ricci
solitons $\mathrm{Ric}_f = \mathrm{Ric} + \mathrm{Hess}\,f = \lambda g$ on smooth Riemannian
manifolds:

1. Soliton predicate `TauCeti.Manifold.IsGradientRicciSoliton`, Einstein specialization for constant
   potentials, and the trace identity $\mathrm{Scal} + \Delta f = n\lambda$.
2. **Hamilton's conservation law** $d(\mathrm{Scal} + |\nabla f|^2 - 2\lambda f) = 0$ and constancy
   on preconnected manifolds, together with the potential weighted Bochner identity
   $\frac{1}{2}\Delta_f|\nabla f|^2 = |\mathrm{Hess}\,f|^2 - \lambda|\nabla f|^2$.
3. **Compact steady and expanding rigidity**: on a compact smooth boundaryless manifold, any
   gradient Ricci soliton with $\lambda \le 0$ has $\nabla f = 0$ and Einstein metric
   $\mathrm{Ric} = \lambda g$.
4. The Euclidean Gaussian soliton ($f_\lambda(x) = \frac{\lambda}{2}\|x\|^2$) and the quartic
   non-soliton ($q(x) = \|x\|^4$) on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `TauCeti.Manifold.IsGradientRicciSoliton`: predicate structure packaging smooth potential
  $f \in C^\infty(M)$ solving $\mathrm{Ric}_f = \lambda g$.
- `TauCeti.Manifold.IsGradientRicciSoliton.scalarCurvature_add_laplaceBeltrami`,
  `TauCeti.Manifold.IsGradientRicciSoliton.mfderiv_hamilton_eq_zero`,
  `TauCeti.Manifold.IsGradientRicciSoliton.scalarCurvature_add_norm_sq_sub_eq`,
  `TauCeti.Manifold.IsGradientRicciSoliton.weightedLaplacian_norm_sq_mgradient`: soliton trace
  identity, Hamilton's conservation law, and potential weighted Bochner identity.
- `TauCeti.Manifold.IsGradientRicciSoliton.mgradient_eq_zero_of_nonpos`,
  `TauCeti.Manifold.IsGradientRicciSoliton.hessian_eq_zero_of_nonpos`,
  `TauCeti.Manifold.IsGradientRicciSoliton.ricciTensor_eq_of_nonpos`,
  `TauCeti.Manifold.IsGradientRicciSoliton.eq_of_nonpos`: compact steady and expanding gradient
  Ricci soliton rigidity ($\lambda \le 0$).
- `TauCeti.Manifold.isGradientRicciSoliton_gaussian_euclideanSpace`,
  `TauCeti.Manifold.mgradient_gaussian_euclideanSpace_ne_zero`,
  `TauCeti.Manifold.not_isGradientRicciSoliton_norm_pow_four_euclideanSpace`: the Euclidean
  Gaussian soliton and quartic non-soliton examples.

## References

* Valter Borges, *Rigidity of bach-flat gradient schouten solitons*, arXiv:2103.12796 (2021)
  (source licensed under CC BY 4.0).
-/

open Bundle MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Gradient Ricci solitons, Hamilton's conservation law, and compact rigidity -/

section GradientRicciSoliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A **gradient Ricci soliton** on a smooth Riemannian manifold $(M, g)$ is a smooth potential
$f \in C^\infty(M)$ satisfying $\mathrm{Ric}_f = \mathrm{Ric} + \mathrm{Hess}\,f = \lambda g$
for a soliton constant $\lambda \in \mathbb{R}$ ($\lambda > 0$ shrinking, $\lambda = 0$ steady,
$\lambda < 0$ expanding). -/
public structure IsGradientRicciSoliton (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (lam : ℝ) : Prop where
  /-- The potential function $f$ is $C^\infty$-smooth on $M$. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- The Bakry–Émery Ricci tensor equals $\lambda$ times the Riemannian metric on every tangent
  space. -/
  bakryEmeryRicci_eq : ∀ (x : M) (u v : TangentSpace I x),
    bakryEmeryRicci I f x u v = lam * inner ℝ u v

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Characterization of `TauCeti.Manifold.IsGradientRicciSoliton` in terms of smoothness and the
pointwise soliton equation $\mathrm{Ric} + \mathrm{Hess}\,f = \lambda g$. -/
public theorem isGradientRicciSoliton_iff {f : M → ℝ} {lam : ℝ} :
    IsGradientRicciSoliton I f lam ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∀ (x : M) (u v : TangentSpace I x),
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v +
            hessian I f x u v = lam * inner ℝ u v :=
  ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun x u v ↦ by simpa only [bakryEmeryRicci_apply] using h x u v⟩,
   fun ⟨hf, h⟩ ↦ ⟨hf, fun x u v ↦ by simpa only [bakryEmeryRicci_apply] using h x u v⟩⟩

/-- **Einstein specialization**: a constant potential $f(x) = c$ defines a gradient Ricci soliton
with constant $\lambda$ if and only if $(M, g)$ is Einstein with Einstein constant $\lambda$, i.e.,
$\mathrm{Ric} = \lambda g$. -/
public theorem isGradientRicciSoliton_const_iff (c lam : ℝ) :
    IsGradientRicciSoliton I (fun _ : M ↦ c) lam ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
          lam * inner ℝ u v := by
  simp [isGradientRicciSoliton_iff, contMDiff_const]

/-- **Soliton trace identity**: for any gradient Ricci soliton $\mathrm{Ric}_f = \lambda g$,
$\mathrm{Scal}(x) + \Delta f(x) = (\dim M)\,\lambda$ at every $x \in M$. -/
public theorem IsGradientRicciSoliton.scalarCurvature_add_laplaceBeltrami {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
      laplaceBeltrami I f x = (Module.finrank ℝ E : ℝ) * lam := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_sum x b,
    laplaceBeltrami_eq_sum_hessian I f x b, ← Finset.sum_add_distrib]
  have hsum (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b i) (b i) +
        hessian I f x (b i) (b i) = lam := by
    have h := hsol.bakryEmeryRicci_eq x (b i) (b i)
    rw [bakryEmeryRicci_apply, b.inner_eq_one, mul_one] at h
    exact h
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, nsmul_eq_mul]

/-- **Hamilton's Ricci-gradient equation** $d\,\mathrm{Scal}(v) = 2\,\mathrm{Ric}(v, \nabla f)$
for a gradient Ricci soliton, derived from the twice-contracted second Bianchi identity, the
contracted Ricci identity for $\nabla f$, and the soliton trace identity. -/
public theorem IsGradientRicciSoliton.mvfderiv_scalarCurvature_eq_two_mul_ricciTensor {f : M → ℝ}
    {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam) (x : M) (v : TangentSpace I x) :
    mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x v =
      2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v (mgradient I f x) := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht : cov.torsion = 0 := CovariantDerivative.torsion_leviCivitaConnection_eq_zero I
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  -- Express `(∇_{b i} Ric)(b i, v)` via `Ric = λ g - Hess f`, `∇g = 0`, and `∇Hess f = ⟪∇²∇f, ·⟫`.
  have hderiv (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      cov.derivRicciTensor x (b i) v (b i) =
        -inner ℝ (cov.secondCovariantDerivative cov (mgradient I f) x (b i) (b i)) v := by
    obtain ⟨B, hB, hBx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
    obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hBd : MDiffAt (T% B) x := hB.mdifferentiableAt (by simp)
    have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
    have hRic_eq : (fun y ↦ cov.ricciTensor y (B y) (V y)) =
        (fun y ↦ lam * inner ℝ (B y) (V y)) - fun y ↦ hessian I f y (B y) (V y) := by
      ext y
      have hy := hsol.bakryEmeryRicci_eq y (B y) (V y)
      rw [bakryEmeryRicci_apply] at hy
      dsimp only [Pi.sub_apply]
      linarith
    have hBV_smooth : CMDiff ∞ fun y ↦ inner ℝ (B y) (V y) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id) hB hV
    have hlam_diff : MDiffAt (fun y ↦ lam * inner ℝ (B y) (V y)) x :=
      mdifferentiableAt_const.mul (hBV_smooth.mdifferentiableAt (by simp))
    have hhess_diff : MDiffAt (fun y ↦ hessian I f y (B y) (V y)) x := by
      have hsub : (fun y ↦ hessian I f y (B y) (V y)) =
          (fun y ↦ lam * inner ℝ (B y) (V y)) - fun y ↦ cov.ricciTensor y (B y) (V y) := by
        ext y; have := congrFun hRic_eq y; dsimp only [Pi.sub_apply] at this ⊢; linarith
      rw [hsub]
      exact hlam_diff.sub (cov.mdifferentiableAt_ricciTensor_apply hBd hVd)
    have hmet : mvfderiv I (fun y ↦ lam * inner ℝ (B y) (V y)) x (b i) =
        lam * (inner ℝ (cov B x (b i)) (V x) + inner ℝ (B x) (cov V x (b i))) := by
      have hm := hcov.mvfderiv_inner_eq (FiberBundle.extend E (b i)) hBd hVd
      simp only [FiberBundle.extend_apply_self] at hm
      have hsmul : (fun y ↦ lam * inner ℝ (B y) (V y)) = lam • fun y ↦ inner ℝ (B y) (V y) := rfl
      rw [hsmul, mvfderiv_const_smul_field, smul_apply, smul_eq_mul, hm]
    have hsec := inner_secondCovariantDerivative_mgradient_eq_mvfderiv_hessian
      hsol.contMDiff hB hVd (b i)
    have hRic1 := hsol.bakryEmeryRicci_eq x (cov B x (b i)) (V x)
    have hRic2 := hsol.bakryEmeryRicci_eq x (B x) (cov V x (b i))
    rw [bakryEmeryRicci_apply] at hRic1 hRic2
    have hdrv := cov.derivRicciTensor_apply hBd hVd (b i)
    simp only [hBx, hVx] at hdrv hmet hsec hRic1 hRic2
    rw [hdrv, hRic_eq, mvfderiv_sub hlam_diff hhess_diff, sub_apply, hmet]
    simp only [cov] at hsec hRic1 hRic2 ⊢
    linarith
  -- Differentiate the trace identity `Δf = n λ - Scal`.
  have hlap_eq : laplaceBeltrami I f =
      (fun _ : M ↦ (Module.finrank ℝ E : ℝ) * lam) - cov.scalarCurvature := by
    ext y
    have htr := hsol.scalarCurvature_add_laplaceBeltrami y
    dsimp only [Pi.sub_apply]
    linarith
  have hd_lap : mvfderiv I (laplaceBeltrami I f) x v = -mvfderiv I cov.scalarCurvature x v := by
    rw [hlap_eq, mvfderiv_sub mdifferentiableAt_const
      ((cov.contMDiff_scalarCurvature (n := ⊤)).mdifferentiableAt (by simp)),
      sub_apply, mvfderiv_const, zero_apply, zero_sub]
  have hbianchi := hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b v
  have hricci_id := sum_inner_secondCovariantDerivative_mgradient_self hsol.contMDiff x b v
  simp only [cov] at hbianchi hricci_id hderiv ⊢
  simp_rw [hderiv, Finset.sum_neg_distrib] at hbianchi
  linarith

/-- **Hamilton's conservation law (differential form)**: for any gradient Ricci soliton
$\mathrm{Ric} + \mathrm{Hess}\,f = \lambda g$, the differential of
$\mathrm{Scal} + |\nabla f|^2 - 2\lambda f$ vanishes identically on $M$. -/
public theorem IsGradientRicciSoliton.mfderiv_hamilton_eq_zero {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (x : M) :
    mfderiv I 𝓘(ℝ) (fun y ↦ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature y +
      ‖mgradient I f y‖ ^ 2 - 2 * lam * f y) x = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hFd : MDiffAt (T% (mgradient I f)) x :=
    (contMDiff_mgradient (n := ∞) hsol.contMDiff).mdifferentiableAt (by simp)
  have hSdiff : MDiffAt cov.scalarCurvature x :=
    (cov.contMDiff_scalarCurvature (n := ⊤)).mdifferentiableAt (by simp)
  have hNdiff : MDiffAt (fun y ↦ ‖mgradient I f y‖ ^ 2) x :=
    (contMDiff_norm_sq_mgradient (n := ∞) hsol.contMDiff).mdifferentiableAt (by simp)
  have hLdiff : MDiffAt (fun y ↦ 2 * lam * f y) x :=
    mdifferentiableAt_const.mul (hsol.contMDiff.mdifferentiableAt (by simp))
  have hmv (v : TangentSpace I x) :
      mvfderiv I (fun y ↦ cov.scalarCurvature y + ‖mgradient I f y‖ ^ 2 - 2 * lam * f y) x v =
        0 := by
    have hdN : mvfderiv I (fun y ↦ ‖mgradient I f y‖ ^ 2) x v =
        2 * hessian I f x v (mgradient I f x) := by
      have hfun : (fun y ↦ ‖mgradient I f y‖ ^ 2) =
          fun y ↦ inner ℝ (mgradient I f y) (mgradient I f y) :=
        funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
      have hm := hcov.mvfderiv_inner_eq (FiberBundle.extend E v) hFd hFd
      simp only [FiberBundle.extend_apply_self] at hm
      rw [hfun, hm, real_inner_comm _ (mgradient I f x), ← two_mul,
        ← I.hessian_eq_inner_leviCivitaConnection_mgradient]
    have hdL : mvfderiv I (fun y ↦ 2 * lam * f y) x v =
        2 * lam * inner ℝ v (mgradient I f x) := by
      have hsmul : (fun y ↦ 2 * lam * f y) = (2 * lam) • f := rfl
      rw [hsmul, mvfderiv_const_smul_field, smul_apply, smul_eq_mul, inner_mgradient_right]
    have hdS := hsol.mvfderiv_scalarCurvature_eq_two_mul_ricciTensor x v
    have hsolx := hsol.bakryEmeryRicci_eq x v (mgradient I f x)
    rw [bakryEmeryRicci_apply] at hsolx
    have hsplit : (fun y ↦ cov.scalarCurvature y + ‖mgradient I f y‖ ^ 2 - 2 * lam * f y) =
        (cov.scalarCurvature + fun y ↦ ‖mgradient I f y‖ ^ 2) - fun y ↦ 2 * lam * f y := rfl
    rw [hsplit, mvfderiv_sub (hSdiff.add hNdiff) hLdiff, mvfderiv_add hSdiff hNdiff,
      sub_apply, add_apply, hdS, hdN, hdL]
    linarith [hsolx]
  ext v
  simpa [mvfderiv] using hmv v

/-- **Hamilton's conservation law**: on a preconnected Riemannian manifold, every gradient Ricci
soliton $\mathrm{Ric} + \mathrm{Hess}\,f = \lambda g$ satisfies
$\mathrm{Scal}(x) + |\nabla f(x)|^2 - 2\lambda f(x) =
\mathrm{Scal}(y) + |\nabla f(y)|^2 - 2\lambda f(y)$ for all $x, y \in M$. -/
public theorem IsGradientRicciSoliton.scalarCurvature_add_norm_sq_sub_eq [PreconnectedSpace M]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSoliton I f lam) (x y : M) :
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
        ‖mgradient I f x‖ ^ 2 - 2 * lam * f x =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature y +
        ‖mgradient I f y‖ ^ 2 - 2 * lam * f y := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hH : MDifferentiable I 𝓘(ℝ)
      (fun z ↦ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature z +
        ‖mgradient I f z‖ ^ 2 - 2 * lam * f z) :=
    (((CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature.add
      (contMDiff_norm_sq_mgradient (n := ∞) hsol.contMDiff)).sub
        (contMDiff_const.mul hsol.contMDiff)).mdifferentiable (by simp)
  exact hH.apply_eq_of_mfderiv_eq_zero hsol.mfderiv_hamilton_eq_zero x y

/-- **Potential weighted Bochner identity**: for any gradient Ricci soliton
$\mathrm{Ric}_f = \lambda g$ and any orthonormal basis $b$ of $T_x M$,
$\frac{1}{2}\Delta_f|\nabla f|^2(x) = \sum_{i, j} \mathrm{Hess}\,f_x(b_i, b_j)^2 -
\lambda\,|\nabla f(x)|^2$. -/
public theorem IsGradientRicciSoliton.weightedLaplacian_norm_sq_mgradient {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (1 / 2 : ℝ) * weightedLaplacian I f (fun y ↦ ‖mgradient I f y‖ ^ 2) x =
      (∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2) - lam * ‖mgradient I f x‖ ^ 2 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hboch := TauCeti.Manifold.weightedLaplacian_norm_sq_mgradient
    hsol.contMDiff hsol.contMDiff x b
  have hRicf := hsol.bakryEmeryRicci_eq x (mgradient I f x) (mgradient I f x)
  rw [real_inner_self_eq_norm_sq] at hRicf
  -- Express `Δ_f f = n λ - (Scal + ‖∇f‖² - 2 λ f) - 2 λ f` and differentiate via Hamilton's law.
  let H : M → ℝ := fun y ↦ cov.scalarCurvature y + ‖mgradient I f y‖ ^ 2 - 2 * lam * f y
  have hwf : weightedLaplacian I f f =
      ((fun _ : M ↦ (Module.finrank ℝ E : ℝ) * lam) - H) - (2 * lam) • f := by
    ext y
    have htr := hsol.scalarCurvature_add_laplaceBeltrami y
    rw [weightedLaplacian_def, real_inner_self_eq_norm_sq]
    dsimp only [H, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hHdiff : MDiffAt H x :=
    ((cov.contMDiff_scalarCurvature.add
      (contMDiff_norm_sq_mgradient (n := ∞) hsol.contMDiff)).sub
        (contMDiff_const.mul hsol.contMDiff)).mdifferentiableAt (by simp)
  have hFsmul : MDiffAt ((2 * lam) • f) x :=
    (hsol.contMDiff.mdifferentiableAt (by simp)).const_smul (2 * lam)
  have hHzero : mvfderiv I H x (mgradient I f x) = 0 := by
    have h0 := hsol.mfderiv_hamilton_eq_zero x
    simpa [mvfderiv, H, cov] using congrArg (fun L ↦ L (mgradient I f x)) h0
  have hd_wf : inner ℝ (mgradient I f x) (mgradient I (weightedLaplacian I f f) x) =
      -2 * lam * ‖mgradient I f x‖ ^ 2 := by
    rw [inner_mgradient_right, hwf, mvfderiv_sub (mdifferentiableAt_const.sub hHdiff) hFsmul,
      mvfderiv_sub mdifferentiableAt_const hHdiff, mvfderiv_const, mvfderiv_const_smul_field,
      sub_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul, hHzero, ← inner_mgradient,
      real_inner_self_eq_norm_sq]
    ring
  linarith

section CompactRigidity

variable [I.Boundaryless] [CompactSpace M]

/-- **Compact steady and expanding gradient Ricci soliton rigidity (gradient vanishing)**:
on a compact smooth Riemannian manifold without boundary, every gradient Ricci soliton with
$\lambda \le 0$ satisfies $\nabla f = 0$ identically. -/
public theorem IsGradientRicciSoliton.mgradient_eq_zero_of_nonpos {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (hlam : lam ≤ 0) (x : M) :
    mgradient I f x = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let N : M → ℝ := fun y ↦ ‖mgradient I f y‖ ^ 2
  have hNsmooth : ContMDiff I 𝓘(ℝ) ∞ N := contMDiff_norm_sq_mgradient (n := ∞) hsol.contMDiff
  have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hsol.contMDiff.of_le (by simp)
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hsol.contMDiff.of_le (by simp)
  have hN2 : ContMDiff I 𝓘(ℝ) 2 N := hNsmooth.of_le (by simp)
  -- Step 1: `Δ_f ‖∇f‖² ≥ 0` pointwise, while its integral against `e^(-f) dV` vanishes.
  have hnonneg (y : M) : 0 ≤ weightedLaplacian I f N y * Real.exp (-f y) := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I y)
    have hboch := hsol.weightedLaplacian_norm_sq_mgradient y b
    have hH2 : 0 ≤ ∑ i, ∑ j, hessian I f y (b i) (b j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hL : 0 ≤ -lam * ‖mgradient I f y‖ ^ 2 :=
      mul_nonneg (neg_nonneg.mpr hlam) (sq_nonneg _)
    have hw : 0 ≤ weightedLaplacian I f N y := by linarith
    exact mul_nonneg hw (Real.exp_pos _).le
  have hcontW : Continuous fun y ↦ weightedLaplacian I f N y * Real.exp (-f y) :=
    (continuous_weightedLaplacian hf1 hN2).mul (Real.continuous_exp.comp hf1.continuous.neg)
  have hintW := integral_weightedLaplacian_eq_zero_of_compactSpace hf1 hN2
  have haeW := (integral_eq_zero_iff_of_nonneg hnonneg
    (hcontW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hintW
  have hWzero := congrFun ((hcontW.ae_eq_iff_eq _ continuous_zero).mp haeW)
  -- Step 2: Therefore `Hess f = 0` in an orthonormal frame at every point, so `Δf = 0`.
  have hlap_zero (y : M) : laplaceBeltrami I f y = 0 := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I y)
    have hy : weightedLaplacian I f N y = 0 :=
      (mul_eq_zero.mp (hWzero y)).resolve_right (Real.exp_pos _).ne'
    have hboch := hsol.weightedLaplacian_norm_sq_mgradient y b
    rw [hy, mul_zero] at hboch
    have hH2 : 0 ≤ ∑ i, ∑ j, hessian I f y (b i) (b j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hL : 0 ≤ -lam * ‖mgradient I f y‖ ^ 2 :=
      mul_nonneg (neg_nonneg.mpr hlam) (sq_nonneg _)
    have hsum0 : ∑ i, ∑ j, hessian I f y (b i) (b j) ^ 2 = 0 := by linarith
    have hentry0 (i j : Fin (Module.finrank ℝ (TangentSpace I y))) :
        hessian I f y (b i) (b j) = 0 := by
      have hi0 : ∑ k, hessian I f y (b i) (b k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      have hj0 : hessian I f y (b i) (b j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi0 j (Finset.mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.mp hj0
    rw [laplaceBeltrami_eq_sum_hessian I f y b]
    exact Finset.sum_eq_zero fun i _ ↦ hentry0 i i
  -- Step 3: Green's first identity for `Δf = 0` yields `∫ ‖∇f‖² dV = 0`, hence `∇f = 0`.
  have hgreen := integral_mul_laplaceBeltrami hf1 (HasCompactSupport.of_compactSpace f) hf2
  simp only [hlap_zero, mul_zero, integral_zero, real_inner_self_eq_norm_sq, zero_eq_neg] at hgreen
  have hcontN : Continuous N := continuous_norm_sq_mgradient hf1
  have haeN := (integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg _)
    (hcontN.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hgreen
  have hNx : ‖mgradient I f x‖ ^ 2 = 0 :=
    congrFun ((hcontN.ae_eq_iff_eq _ continuous_zero).mp haeN) x
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hNx)

/-- **Compact steady and expanding gradient Ricci soliton rigidity (Hessian vanishing)**:
on a compact smooth Riemannian manifold without boundary, every gradient Ricci soliton with
$\lambda \le 0$ has vanishing Hessian everywhere. -/
public theorem IsGradientRicciSoliton.hessian_eq_zero_of_nonpos {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (hlam : lam ≤ 0) (x : M)
    (u v : TangentSpace I x) :
    hessian I f x u v = 0 := by
  have hgrad0 : mgradient I f = 0 := funext (hsol.mgradient_eq_zero_of_nonpos hlam)
  rw [I.hessian_eq_inner_leviCivitaConnection_mgradient, hgrad0,
    (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero]
  simp

/-- **Compact steady and expanding gradient Ricci soliton rigidity (Einstein metric)**:
on a compact smooth Riemannian manifold without boundary, every gradient Ricci soliton with
$\lambda \le 0$ is trivial and $(M, g)$ is Einstein with $\mathrm{Ric} = \lambda g$. -/
public theorem IsGradientRicciSoliton.ricciTensor_eq_of_nonpos {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (hlam : lam ≤ 0) (x : M)
    (u v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = lam * inner ℝ u v := by
  have h := hsol.bakryEmeryRicci_eq x u v
  rw [bakryEmeryRicci_apply, hsol.hessian_eq_zero_of_nonpos hlam x u v, add_zero] at h
  exact h

/-- On a compact smooth Riemannian manifold without boundary, every steady gradient Ricci soliton
($\lambda = 0$) is Ricci-flat ($\mathrm{Ric} = 0$). -/
public theorem IsGradientRicciSoliton.ricciTensor_eq_zero_of_zero {f : M → ℝ}
    (hsol : IsGradientRicciSoliton I f 0) (x : M) (u v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = 0 := by
  simpa using hsol.ricciTensor_eq_of_nonpos le_rfl x u v

/-- **Compact steady and expanding gradient Ricci soliton rigidity (constancy of potential)**:
on a compact preconnected smooth Riemannian manifold without boundary, every gradient Ricci soliton
with $\lambda \le 0$ has constant potential $f$. -/
public theorem IsGradientRicciSoliton.eq_of_nonpos [PreconnectedSpace M] {f : M → ℝ} {lam : ℝ}
    (hsol : IsGradientRicciSoliton I f lam) (hlam : lam ≤ 0) (x y : M) :
    f x = f y := by
  have hmf (z : M) : mfderiv I 𝓘(ℝ) f z = 0 := by
    have hmv : mvfderiv I f z = 0 :=
      mgradient_eq_zero_iff.mp (hsol.mgradient_eq_zero_of_nonpos hlam z)
    ext v
    simpa [mvfderiv] using congrArg (fun L ↦ L v) hmv
  exact (hsol.contMDiff.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf x y

end CompactRigidity

end GradientRicciSoliton

/-! ### 2. Euclidean Gaussian soliton and quartic non-soliton examples -/

section EuclideanExamples

section InnerProductModel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The Gaussian soliton on a flat inner-product space**: for every $\lambda \in \mathbb{R}$,
the quadratic potential $f(x) = \frac{\lambda}{2}\|x\|^2$ satisfies
`IsGradientRicciSoliton 𝓘(ℝ, F) f lam`. -/
public theorem isGradientRicciSoliton_gaussian_model_space (lam : ℝ) :
    IsGradientRicciSoliton 𝓘(ℝ, F) (fun x : F ↦ (lam / 2) * ‖x‖ ^ 2) lam where
  contMDiff := (contDiff_const.mul (contDiff_norm_sq ℝ)).contMDiff
  bakryEmeryRicci_eq x u v := by
    have hsmul : (fun y : F ↦ (lam / 2) * ‖y‖ ^ 2) = (lam / 2) • fun y : F ↦ ‖y‖ ^ 2 := rfl
    rw [bakryEmeryRicci_apply, ricciTensor_leviCivitaConnection_model_space x,
      LinearMap.zero_apply, LinearMap.zero_apply, zero_add, hsmul,
      hessian_smul 𝓘(ℝ, F) (lam / 2) (contDiff_norm_sq ℝ).contMDiff x u v,
      hessian_norm_sq_model_space x u v, ← inner_tangentSpace_vectorSpace u v]
    ring

/-- On a nontrivial finite-dimensional real inner-product space $F$, the quartic potential
$f(x) = \|x\|^4$ is not a gradient Ricci soliton for any $\lambda \in \mathbb{R}$. -/
public theorem not_isGradientRicciSoliton_norm_pow_four_model_space [Nontrivial F] (lam : ℝ) :
    ¬ IsGradientRicciSoliton 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ 4) lam := by
  intro hsol
  have hlap (x : F) : laplaceBeltrami 𝓘(ℝ, F) (fun y : F ↦ ‖y‖ ^ 4) x =
      (4 * (Module.finrank ℝ F : ℝ) + 8) * ‖x‖ ^ 2 := by
    have hcomp : (fun y : F ↦ ‖y‖ ^ 4) = (fun t : ℝ ↦ t ^ 2) ∘ (fun y : F ↦ ‖y‖ ^ 2) := by
      ext y; dsimp; ring
    have hsq : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) 2 (fun y : F ↦ ‖y‖ ^ 2) :=
      (contDiff_norm_sq ℝ).contMDiff
    have hpow2 : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) Set.univ :=
      (contDiff_fun_id.pow 2).contDiffOn
    rw [hcomp, laplaceBeltrami_comp 𝓘(ℝ, F) isOpen_univ hpow2 hsq (fun _ ↦ Set.mem_univ _) x,
      laplaceBeltrami_norm_sq x, norm_mgradient_norm_sq_model_space x]
    have hd1 : deriv (fun t : ℝ ↦ t ^ 2) (‖x‖ ^ 2) = 2 * ‖x‖ ^ 2 := by simp
    have hd2 : deriv (deriv fun t : ℝ ↦ t ^ 2) (‖x‖ ^ 2) = 2 := by
      have hd_eq : (deriv fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by ext t; simp
      rw [hd_eq]; simp
    rw [hd1, hd2]
    ring
  have htr0 := hsol.scalarCurvature_add_laplaceBeltrami (0 : F)
  rw [scalarCurvature_leviCivitaConnection_model_space, zero_add, hlap 0, norm_zero,
    sq, mul_zero, mul_zero] at htr0
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have htrx := hsol.scalarCurvature_add_laplaceBeltrami x
  rw [scalarCurvature_leviCivitaConnection_model_space, zero_add, hlap x, ← htr0] at htrx
  have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hdim : 0 ≤ (Module.finrank ℝ F : ℝ) := Nat.cast_nonneg _
  nlinarith

end InnerProductModel

/-- **The Euclidean Gaussian gradient Ricci soliton**: on `EuclideanSpace ℝ (Fin d)`, the quadratic
potential $f(x) = \frac{\lambda}{2}\|x\|^2$ satisfies
`IsGradientRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f lam` for every $\lambda \in \mathbb{R}$. -/
public theorem isGradientRicciSoliton_gaussian_euclideanSpace (d : ℕ) (lam : ℝ) :
    IsGradientRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖x‖ ^ 2) lam :=
  isGradientRicciSoliton_gaussian_model_space lam

/-- For $\lambda \ne 0$ and $0 < d$, the Gaussian soliton potential
$f(x) = \frac{\lambda}{2}\|x\|^2$ on `EuclideanSpace ℝ (Fin d)` has nonvanishing Riemannian
gradient, showing that compactness cannot be dropped in `mgradient_eq_zero_of_nonpos` when
$\lambda < 0$. -/
public theorem mgradient_gaussian_euclideanSpace_ne_zero {d : ℕ} (hd : 0 < d) {lam : ℝ}
    (hlam : lam ≠ 0) :
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖x‖ ^ 2) ≠ 0 := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have h1 : e₀.ofLp i₀ = 0 := by simp [h0]
    simp [e₀] at h1
  intro hzero
  have hx : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖x‖ ^ 2) e₀ = 0 :=
    congrFun hzero e₀
  have hsmul : (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖x‖ ^ 2) =
      (lam / 2) • fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 := rfl
  rw [hsmul, mgradient_smul, Pi.smul_apply] at hx
  have hx' : lam • e₀ = 0 := by
    have h1 := congrArg (NormedSpace.fromTangentSpace e₀) hx
    rw [map_smul, fromTangentSpace_mgradient_norm_sq_model_space, map_zero, smul_smul,
      div_mul_cancel₀ _ two_ne_zero] at h1
    exact h1
  exact (smul_eq_zero.mp hx').elim hlam he₀

/-- On `EuclideanSpace ℝ (Fin d)` with $0 < d$, the quartic potential $f(x) = \|x\|^4$ is not a
gradient Ricci soliton for any $\lambda \in \mathbb{R}$. -/
public theorem not_isGradientRicciSoliton_norm_pow_four_euclideanSpace {d : ℕ} (hd : 0 < d)
    (lam : ℝ) :
    ¬ IsGradientRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4) lam := by
  let i₀ : Fin d := ⟨0, hd⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single i₀ 1, fun h ↦ ?_⟩
    have h1 : (0 : EuclideanSpace ℝ (Fin d)).ofLp i₀ =
        (EuclideanSpace.single i₀ (1 : ℝ)).ofLp i₀ := congrArg (fun v ↦ v.ofLp i₀) h
    simp at h1
  exact not_isGradientRicciSoliton_norm_pow_four_model_space lam

/-- On `EuclideanSpace ℝ (Fin d)` with `[NeZero d]`, for every $\lambda \ne 0$ (including
expanding $\lambda < 0$), there exists a gradient Ricci soliton with nonvanishing gradient. -/
public theorem exists_nontrivial_isGradientRicciSoliton_euclideanSpace (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsGradientRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f lam ∧
        mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f ≠ 0 :=
  ⟨fun x ↦ (lam / 2) * ‖x‖ ^ 2,
   isGradientRicciSoliton_gaussian_euclideanSpace d lam,
   mgradient_gaussian_euclideanSpace_ne_zero (Nat.pos_of_ne_zero (NeZero.ne d)) hlam⟩

/-- On `EuclideanSpace ℝ (Fin d)` with `[NeZero d]`, there exists a smooth potential that is not
a gradient Ricci soliton for any $\lambda \in \mathbb{R}$. -/
public theorem exists_not_isGradientRicciSoliton_euclideanSpace (d : ℕ) [NeZero d] :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) ∞ f ∧
        ∀ lam : ℝ, ¬ IsGradientRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f lam := by
  have hq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4) =
      fun x ↦ (‖x‖ ^ 2) ^ 2 := by
    ext x
    ring
  refine ⟨fun x ↦ ‖x‖ ^ 4, ?_,
    not_isGradientRicciSoliton_norm_pow_four_euclideanSpace (Nat.pos_of_ne_zero (NeZero.ne d))⟩
  rw [hq]
  exact ((contDiff_norm_sq ℝ).pow 2).contMDiff

end EuclideanExamples

end TauCeti.Manifold
