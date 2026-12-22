module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Pointwise `p`-Bochner Formula and Curvature-Dimension Inequality

This module develops (under standard Lean axioms) Riemannian calculus for the classical
`p`-Laplace–Beltrami operator
`pLaplaceBeltrami` and its principal linearization `linearizedPLaplaceII` on finite-dimensional
Riemannian manifolds (with or without boundary):

1. **Interior local maximum principle and calculus for `linearizedPLaplaceII`**:
   At an interior local maximum (`x ∉ I.boundary M`) of a `C²` function `η`, the gradient vanishes,
   the Riemannian Hessian is negative semidefinite, and both `laplaceBeltrami` and
   `linearizedPLaplaceII` (for `p > 1`) are nonpositive. We also record pointwise linearity
   (`linearizedPLaplaceII_add`, `linearizedPLaplaceII_sub`, `linearizedPLaplaceII_smul`) and the
   self-composition identity `linearizedPLaplaceII_comp_self`.
2. **Local `C³` Bochner identity at interior points**:
   Extends `TauCeti.Manifold.laplaceBeltrami_norm_sq_mgradient` from globally smooth functions to
   functions that are `C³` at an interior point `x ∉ I.boundary M`.
3. **Pointwise `p`-Bochner identity**:
   Defines `hessianSqNorm` (`|H_u|²`) and `normalizedHessianGrad` (`A_u = H_u(∇u, ∇u) / ‖∇u‖²`)
   and proves the exact pointwise `p`-Bochner identity `pBochner_identity` (and its `1 / p` form)
   at interior points where `u` is `C³` and `∇u ≠ 0`.
4. **Real-dimension curvature-dimension Hessian inequality**:
   Proves `hessianSqNorm_pLaplace_ge` for every real effective dimension `n' ≥ finrank ℝ E` with
   `1 < n'`.

## Main declarations

* `TauCeti.Manifold.mgradient_eq_zero_of_isLocalMax_of_not_mem_boundary`
* `TauCeti.Manifold.hessian_nonpos_of_isLocalMax_of_not_mem_boundary`
* `TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax_of_not_mem_boundary`
* `TauCeti.Manifold.linearizedPLaplaceII_nonpos_of_isLocalMax_of_not_mem_boundary`
* `TauCeti.Manifold.linearizedPLaplaceII_add`, `TauCeti.Manifold.linearizedPLaplaceII_sub`,
  `TauCeti.Manifold.linearizedPLaplaceII_smul`, `TauCeti.Manifold.linearizedPLaplaceII_comp_self`
* `TauCeti.Manifold.laplaceBeltrami_norm_sq_mgradient_of_contMDiffAt_three`
* `TauCeti.Manifold.hessianSqNorm`, `TauCeti.Manifold.hessianSqNorm_eq_sum_of_orthonormalBasis`,
  `TauCeti.Manifold.normalizedHessianGrad`, `TauCeti.Manifold.pBochner_identity`,
  `TauCeti.Manifold.pBochner_identity_div`
* `TauCeti.Manifold.hessianSqNorm_pLaplace_ge`
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti.Manifold

/-! ### 1. Interior local maximum principle and calculus for `linearizedPLaplaceII` -/

section InteriorMaxAndCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma isInteriorPoint_of_not_mem_boundary {x : M} (hx : x ∉ I.boundary M) :
    I.IsInteriorPoint x :=
  (I.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx

private lemma continuousAt_extChartAt_symm_of_isInteriorPoint {x : M} (hx : I.IsInteriorPoint x) :
    ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
  (continuousOn_extChartAt_symm x).continuousAt
    (Filter.mem_of_superset (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.mp hx))
      interior_subset)

private lemma mvfderiv_extend_eventuallyEq_of_isInteriorPoint [IsManifold I 1 M] {f : M → ℝ}
    {x : M} (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) (w : TangentSpace I x) :
    (fun y ↦ mvfderiv I f y (FiberBundle.extend E w y)) =ᶠ[𝓝 x]
      (fun z ↦ fderiv ℝ (f ∘ (extChartAt I x).symm) z w) ∘ extChartAt I x := by
  have hdF : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x y) :=
    (continuousAt_extChartAt x).eventually
      (((hf.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx).eventually (by simp)).mono
        fun z hz ↦ hz.differentiableAt (by simp))
  filter_upwards [chart_source_mem_nhds H x, hdF] with y hy hdy
  rw [Function.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mfderiv_eq_fderiv_comp_mfderiv_extChartAt (by simpa using hy) hdy]
  erw [ContinuousLinearMap.comp_apply, mfderiv_extChartAt_extend w hy]

private lemma mvfderiv_eq_zero_of_fderiv_comp_extChartAt_symm_eq_zero [IsManifold I 1 M]
    {f : M → ℝ} {x : M}
    (hd : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x))
    (hf0 : fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0) :
    mvfderiv I f x = 0 := by
  ext v
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mfderiv_eq_fderiv_comp_mfderiv_extChartAt (mem_extChartAt_source x) hd]
  erw [ContinuousLinearMap.comp_apply, hf0, zero_apply]

section RiemannianInterior

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma hessian_eq_fderiv_fderiv_of_mvfderiv_eq_zero {f : M → ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hcrit : mvfderiv I f x = 0) (v w : TangentSpace I x) :
    hessian I f x v w =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x) v w := by
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hW : MDiffAt (T% (FiberBundle.extend E w)) x := FiberBundle.mdifferentiableAt_extend I E w
  have h1 := hessian_apply_eq_mvfderiv_sub x hf (FiberBundle.extend E v) (FiberBundle.extend E w) hW
  simp only [FiberBundle.extend_apply_self, hcrit, zero_apply, sub_zero] at h1
  rw [h1]
  have hF2 : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
    hf.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx
  have hDg : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x) :=
    (hF2.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  rw [(mvfderiv_extend_eventuallyEq_of_isInteriorPoint hx (hf.of_le one_le_two) w).mvfderiv_eq,
    mvfderiv_comp_apply_of_differentiableAt (hDg.clm_apply (differentiableAt_const w))
      (mdifferentiableAt_extChartAt (mem_chart_source H x)),
    mvfderiv_apply_of_eventuallyEq_extChartAt EventuallyEq.rfl]
  exact fderiv_clm_apply_const_apply hDg w v

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- At an interior local maximum of a `C¹` function on a Riemannian manifold (possibly with
boundary), the Riemannian gradient vanishes. -/
theorem mgradient_eq_zero_of_isLocalMax_of_not_mem_boundary {η : M → ℝ} {x : M}
    (hx : x ∉ I.boundary M) (hη : ContMDiffAt I 𝓘(ℝ) 1 η x) (hmax : IsLocalMax η x) :
    mgradient I η x = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hx_int : I.IsInteriorPoint x := isInteriorPoint_of_not_mem_boundary hx
  have hmax' : IsLocalMax (η ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have hm : IsLocalMax η ((extChartAt I x).symm (extChartAt I x x)) := by simpa using hmax
    exact hm.comp_continuous (continuousAt_extChartAt_symm_of_isInteriorPoint hx_int)
  have hd : DifferentiableAt ℝ (η ∘ (extChartAt I x).symm) (extChartAt I x x) :=
    (hη.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int).differentiableAt one_ne_zero
  have hmv0 : mvfderiv I η x = 0 :=
    mvfderiv_eq_zero_of_fderiv_comp_extChartAt_symm_eq_zero hd hmax'.fderiv_eq_zero
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, hmv0, zero_apply, inner_zero_left]

/-- At an interior local maximum of a `C²` function on a Riemannian manifold (possibly with
boundary), the Riemannian Hessian is negative semidefinite. -/
theorem hessian_nonpos_of_isLocalMax_of_not_mem_boundary {η : M → ℝ} {x : M}
    (hx : x ∉ I.boundary M) (hη : ContMDiffAt I 𝓘(ℝ) 2 η x) (hmax : IsLocalMax η x)
    (v : TangentSpace I x) :
    hessian I η x v v ≤ 0 := by
  have hx_int : I.IsInteriorPoint x := isInteriorPoint_of_not_mem_boundary hx
  have hmax' : IsLocalMax (η ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have hm : IsLocalMax η ((extChartAt I x).symm (extChartAt I x x)) := by simpa using hmax
    exact hm.comp_continuous (continuousAt_extChartAt_symm_of_isInteriorPoint hx_int)
  have hgrad0 : mgradient I η x = 0 :=
    mgradient_eq_zero_of_isLocalMax_of_not_mem_boundary hx (hη.of_le one_le_two) hmax
  have hcrit : mvfderiv I η x = 0 := by
    ext w
    rw [← inner_mgradient, hgrad0, inner_zero_left, zero_apply]
  rw [hessian_eq_fderiv_fderiv_of_mvfderiv_eq_zero hx_int hη hcrit v v]
  exact fderiv_fderiv_self_nonpos_of_isLocalMax
    ((hη.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int
      ).eventually_differentiableAt (by norm_num)) hmax' v

/-- At an interior local maximum of a `C²` function on a Riemannian manifold (possibly with
boundary), the Laplace–Beltrami operator is nonpositive. -/
theorem laplaceBeltrami_nonpos_of_isLocalMax_of_not_mem_boundary {η : M → ℝ} {x : M}
    (hx : x ∉ I.boundary M) (hη : ContMDiffAt I 𝓘(ℝ) 2 η x) (hmax : IsLocalMax η x) :
    laplaceBeltrami I η x ≤ 0 := by
  rw [laplaceBeltrami_eq_sum_hessian I η x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonpos fun i _ ↦ hessian_nonpos_of_isLocalMax_of_not_mem_boundary hx hη hmax _

omit [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_orthonormalBasis_mem {x : M} (ν : TangentSpace I x) (hν : ‖ν‖ = 1) :
    ∃ (uFin : Finset (TangentSpace I x)) (b : OrthonormalBasis uFin ℝ (TangentSpace I x))
      (i₀ : uFin), b i₀ = ν := by
  classical
  have horth : Orthonormal ℝ ((↑) : ({ν} : Set (TangentSpace I x)) → TangentSpace I x) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨c, hc⟩
    simp only [Set.mem_singleton_iff] at ha hc; subst ha hc; simp [hν]
  obtain ⟨uFin, b, hsub, hb⟩ := horth.exists_orthonormalBasis_extension
  exact ⟨uFin, b, ⟨ν, hsub (Set.mem_singleton ν)⟩, by simpa using congrFun hb ⟨ν, hsub rfl⟩⟩

/-- **Interior local maximum principle for the principal linearized `p`-Laplace operator.**
On a `C²` Riemannian manifold (possibly with boundary) with `C¹` metric, at any interior local
maximum `x ∉ I.boundary M` of a `C²` function `η` and for every `p > 1` and `u : M → ℝ`, one has
`P_u^{II}(η)(x) ≤ 0`. -/
theorem linearizedPLaplaceII_nonpos_of_isLocalMax_of_not_mem_boundary {p : ℝ} (hp : 1 < p)
    (u : M → ℝ) {η : M → ℝ} {x : M} (hx : x ∉ I.boundary M)
    (hη : ContMDiffAt I 𝓘(ℝ) 2 η x) (hmax : IsLocalMax η x) :
    linearizedPLaplaceII I p u η x ≤ 0 := by
  classical
  rw [linearizedPLaplaceII_def]
  set g := mgradient I u x
  rcases eq_or_ne g 0 with hg0 | hg0
  · simp only [hg0, norm_zero, hessian_zero_left, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg le_rfl _)
      (laplaceBeltrami_nonpos_of_isLocalMax_of_not_mem_boundary hx hη hmax)
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    set ν : TangentSpace I x := ‖g‖⁻¹ • g
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn), inv_mul_cancel₀ hgn.ne']
    obtain ⟨uFin, b, i₀, hb0⟩ := exists_orthonormalBasis_mem ν hν_norm
    have hHgg : hessian I η x g g = ‖g‖ ^ 2 * hessian I η x ν ν := by
      conv_lhs => rw [show g = ‖g‖ • ν by simp [ν, smul_smul, mul_inv_cancel₀ hgn.ne']]
      rw [hessian_smul_left, hessian_smul_right]; ring
    have hrpow : ‖g‖ ^ (p - 4) * ‖g‖ ^ 2 = ‖g‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_add hgn]; congr 1; ring
    have hΔ : laplaceBeltrami I η x =
        hessian I η x ν ν + ∑ j ∈ Finset.univ.erase i₀, hessian I η x (b j) (b j) := by
      rw [laplaceBeltrami_eq_sum_hessian I η x b, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        hb0]
    have hcomb : ‖g‖ ^ (p - 2) * laplaceBeltrami I η x +
          (p - 2) * ‖g‖ ^ (p - 4) * hessian I η x g g =
        ‖g‖ ^ (p - 2) * ((p - 1) * hessian I η x ν ν +
          ∑ j ∈ Finset.univ.erase i₀, hessian I η x (b j) (b j)) := by
      rw [hHgg, hΔ]; linear_combination (p - 2) * hessian I η x ν ν * hrpow
    rw [hcomb]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hgn.le _)
      (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hp).le
          (hessian_nonpos_of_isLocalMax_of_not_mem_boundary hx hη hmax ν))
        (Finset.sum_nonpos fun j _ ↦
          hessian_nonpos_of_isLocalMax_of_not_mem_boundary hx hη hmax (b j)))


omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma mgradient_add_at {f g : M → ℝ} {y : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f y) (hg : MDifferentiableAt I 𝓘(ℝ) g y) :
    mgradient I (f + g) y = mgradient I f y + mgradient I g y := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, inner_add_left, inner_mgradient, inner_mgradient,
    mvfderiv_add hf hg, add_apply]

private lemma hessian_add_of_contMDiffAt {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (v w : TangentSpace I x) :
    hessian I (f + g) x v w = hessian I f x v w + hessian I g x v w := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hgf : MDiffAt (T% (mgradient I f)) x :=
    (contMDiffAt_mgradient (n := 1) hf).mdifferentiableAt one_ne_zero
  have hgg : MDiffAt (T% (mgradient I g)) x :=
    (contMDiffAt_mgradient (n := 1) hg).mdifferentiableAt one_ne_zero
  have hgfg : MDiffAt (T% (mgradient I (f + g))) x :=
    (contMDiffAt_mgradient (n := 1) (hf.add hg)).mdifferentiableAt one_ne_zero
  have hsum : MDiffAt (T% (mgradient I f + mgradient I g)) x :=
    mdifferentiableAt_add_section hgf hgg
  have heq : mgradient I (f + g) =ᶠ[𝓝 x] mgradient I f + mgradient I g := by
    filter_upwards [hf.eventually_mdifferentiableAt (by norm_num),
      hg.eventually_mdifferentiableAt (by norm_num)] with y hfy hgy
    exact mgradient_add_at hfy hgy
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient,
    hcov.congr_of_eventuallyEq hgfg hsum Filter.univ_mem heq, hcov.add hgf hgg, add_apply,
    inner_add_left, ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient,
    ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient]

private lemma hessian_smul_of_contMDiffAt (c : ℝ) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (v w : TangentSpace I x) :
    hessian I (c • f) x v w = c * hessian I f x v w := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hgf : MDiffAt (T% (mgradient I f)) x :=
    (contMDiffAt_mgradient (n := 1) hf).mdifferentiableAt one_ne_zero
  simp only [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, mgradient_smul,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c hgf,
    smul_apply, real_inner_smul_left]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma sum_inner_sq_eq_norm_sq {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ∑ i, inner ℝ v (b i) ^ 2 = ‖v‖ ^ 2 := by
  calc
    ∑ i, inner ℝ v (b i) ^ 2
        = ∑ i, inner ℝ v (inner ℝ (b i) v • b i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_right, real_inner_comm (b i) v, sq]
    _ = inner ℝ v (∑ i, inner ℝ (b i) v • b i) := (inner_sum _ _ _).symm
    _ = inner ℝ v v := by rw [b.sum_repr' v]
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

private lemma laplaceBeltrami_comp_of_contDiffAt {h : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hh : ContDiffAt ℝ 2 h (f x)) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    laplaceBeltrami I (h ∘ f) x =
      deriv h (f x) * laplaceBeltrami I f x +
        deriv (deriv h) (f x) * ‖mgradient I f x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [laplaceBeltrami_eq_sum_hessian I (h ∘ f) x b, laplaceBeltrami_eq_sum_hessian I f x b]
  simp_rw [hessian_comp hh hf, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc,
    ← Finset.mul_sum, ← inner_mgradient, ← sq, sum_inner_sq_eq_norm_sq]

/-- Additivity of the principal linearized `p`-Laplace operator at a point where both functions
are `C²`. -/
theorem linearizedPLaplaceII_add (p : ℝ) (u : M → ℝ) {η₁ η₂ : M → ℝ} {x : M}
    (h₁ : ContMDiffAt I 𝓘(ℝ) 2 η₁ x) (h₂ : ContMDiffAt I 𝓘(ℝ) 2 η₂ x) :
    linearizedPLaplaceII I p u (η₁ + η₂) x =
      linearizedPLaplaceII I p u η₁ x + linearizedPLaplaceII I p u η₂ x := by
  simp only [linearizedPLaplaceII_def, laplaceBeltrami_add_of_contMDiffAt I h₁ h₂,
    hessian_add_of_contMDiffAt h₁ h₂]
  ring

/-- Scalar linearity of the principal linearized `p`-Laplace operator at a `C²` point. -/
theorem linearizedPLaplaceII_smul (p : ℝ) (u : M → ℝ) (c : ℝ) {η : M → ℝ} {x : M}
    (hη : ContMDiffAt I 𝓘(ℝ) 2 η x) :
    linearizedPLaplaceII I p u (c • η) x = c * linearizedPLaplaceII I p u η x := by
  simp only [linearizedPLaplaceII_def, laplaceBeltrami_smul_of_contMDiffAt I c hη,
    hessian_smul_of_contMDiffAt c hη]
  ring

/-- Subtractivity of the principal linearized `p`-Laplace operator at a point where both functions
are `C²`. -/
theorem linearizedPLaplaceII_sub (p : ℝ) (u : M → ℝ) {η₁ η₂ : M → ℝ} {x : M}
    (h₁ : ContMDiffAt I 𝓘(ℝ) 2 η₁ x) (h₂ : ContMDiffAt I 𝓘(ℝ) 2 η₂ x) :
    linearizedPLaplaceII I p u (η₁ - η₂) x =
      linearizedPLaplaceII I p u η₁ x - linearizedPLaplaceII I p u η₂ x := by
  have hneg : (-η₂ : M → ℝ) = (-1 : ℝ) • η₂ := by ext y; simp
  have hsub : η₁ - η₂ = η₁ + (-1 : ℝ) • η₂ := by rw [sub_eq_add_neg, hneg]
  have h2' : ContMDiffAt I 𝓘(ℝ) 2 ((-1 : ℝ) • η₂) x := by
    have : ((-1 : ℝ) • η₂ : M → ℝ) = fun y ↦ (-1 : ℝ) * η₂ y := rfl
    rw [this]
    exact contMDiffAt_const.mul h₂
  rw [hsub, linearizedPLaplaceII_add p u h₁ h2', linearizedPLaplaceII_smul p u (-1) h₂]
  ring

/-- Chain rule for the principal linearized `p`-Laplace operator applied to a `C²` function of `u`
at a point where `u` is `C²` and `∇u(x) ≠ 0`:
`P_u^{II}(ψ ∘ u)(x) = ψ'(u(x)) * Δ_p u(x) + (p - 1) * ψ''(u(x)) * ‖∇u(x)‖ ^ p`. -/
theorem linearizedPLaplaceII_comp_self (p : ℝ) {ψ : ℝ → ℝ} {u : M → ℝ} {x : M}
    (hψ : ContDiffAt ℝ 2 ψ (u x)) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hgrad : mgradient I u x ≠ 0) :
    linearizedPLaplaceII I p u (ψ ∘ u) x =
      deriv ψ (u x) * pLaplaceBeltrami I p u x +
        (p - 1) * deriv (deriv ψ) (u x) * ‖mgradient I u x‖ ^ p := by
  have hgn : 0 < ‖mgradient I u x‖ := norm_pos_iff.mpr hgrad
  have hpow2 : ‖mgradient I u x‖ ^ (p - 2) * ‖mgradient I u x‖ ^ 2 = ‖mgradient I u x‖ ^ p := by
    rw [← Real.rpow_natCast ‖mgradient I u x‖ 2, ← Real.rpow_add hgn]; congr 1; ring
  have hpow4 : ‖mgradient I u x‖ ^ (p - 4) * ‖mgradient I u x‖ ^ 4 = ‖mgradient I u x‖ ^ p := by
    rw [← Real.rpow_natCast ‖mgradient I u x‖ 4, ← Real.rpow_add hgn]; congr 1; ring
  have hmv : mvfderiv I u x (mgradient I u x) = ‖mgradient I u x‖ ^ 2 := by
    rw [← inner_mgradient, real_inner_self_eq_norm_sq]
  rw [linearizedPLaplaceII_def, pLaplaceBeltrami_eq_linearizedPLaplaceII_self,
    linearizedPLaplaceII_def, laplaceBeltrami_comp_of_contDiffAt hψ hu, hessian_comp hψ hu, hmv]
  linear_combination
    deriv (deriv ψ) (u x) * hpow2 + (p - 2) * deriv (deriv ψ) (u x) * hpow4

end RiemannianInterior

end InteriorMaxAndCalculus

/-! ### 2. Hilbert–Schmidt Hessian norm, `A_u`, and curvature-dimension inequality -/

section HessianNormAndCurvatureDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The squared Hilbert–Schmidt norm `|H_u(x)|² = ∑ᵢ ∑ⱼ H_u(x)(eᵢ, eⱼ)²` of the Riemannian
Hessian of `u` at `x`. -/
def hessianSqNorm (u : M → ℝ) (x : M) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, ∑ j, hessian I u x (b i) (b j) ^ 2

theorem hessianSqNorm_def (u : M → ℝ) (x : M) :
    hessianSqNorm I u x =
      let b := stdOrthonormalBasis ℝ (TangentSpace I x)
      ∑ i, ∑ j, hessian I u x (b i) (b j) ^ 2 := by
  rw [hessianSqNorm]

/-- The squared Hilbert–Schmidt norm of the Hessian is nonnegative. -/
theorem hessianSqNorm_nonneg (u : M → ℝ) (x : M) : 0 ≤ hessianSqNorm I u x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Hilbert–Schmidt norm `hessianSqNorm I u x` is independent of the choice of
orthonormal basis of `TangentSpace I x`. -/
theorem hessianSqNorm_eq_sum_of_orthonormalBasis (u : M → ℝ) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    hessianSqNorm I u x = ∑ i, ∑ j, hessian I u x (b i) (b j) ^ 2 := by
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I x)
  let A : TangentSpace I x →L[ℝ] TangentSpace I x := leviCivitaConnection I M (mgradient I u) x
  have hcol : ∀ w v, hessian I u x v w = inner ℝ (A.adjoint w) v := fun w v ↦ by
    rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient,
      ← ContinuousLinearMap.adjoint_inner_right A v w, real_inner_comm (A.adjoint w)]
  rw [hessianSqNorm_def]
  calc
    ∑ i, ∑ j, hessian I u x (b₀ i) (b₀ j) ^ 2
        = ∑ i, ∑ j, hessian I u x (b₀ i) (b j) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            simpa only [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient] using
              (sum_inner_sq_eq_norm_sq b₀ (A (b₀ i))).trans
                (sum_inner_sq_eq_norm_sq b (A (b₀ i))).symm
    _ = ∑ j, ∑ i, hessian I u x (b₀ i) (b j) ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, hessian I u x (b i) (b j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            simpa only [hcol] using
              (sum_inner_sq_eq_norm_sq b₀ (A.adjoint (b j))).trans
                (sum_inner_sq_eq_norm_sq b (A.adjoint (b j))).symm
    _ = ∑ i, ∑ j, hessian I u x (b i) (b j) ^ 2 := Finset.sum_comm

/-- The normalized radial Hessian `A_u(x) = H_u(x)(∇u(x), ∇u(x)) / ‖∇u(x)‖²`. -/
def normalizedHessianGrad (u : M → ℝ) (x : M) : ℝ :=
  hessian I u x (mgradient I u x) (mgradient I u x) / ‖mgradient I u x‖ ^ 2

theorem normalizedHessianGrad_def (u : M → ℝ) (x : M) :
    normalizedHessianGrad I u x =
      hessian I u x (mgradient I u x) (mgradient I u x) / ‖mgradient I u x‖ ^ 2 := by
  rw [normalizedHessianGrad]

/-- **Real-dimension curvature-dimension Hessian inequality.** For any real effective dimension
`n' ≥ finrank ℝ E` with `1 < n'`, any `p : ℝ`, and any point `x` with `∇u(x) ≠ 0`,
`‖∇u‖^(2p - 4) * (|H_u|² + p(p - 2) A_u²) ≥`
`(Δ_p u)² / n' + (n' / (n' - 1)) * (Δ_p u / n' - (p - 1) ‖∇u‖^(p - 2) A_u)²`. -/
theorem hessianSqNorm_pLaplace_ge {n' p : ℝ} (hn' : (Module.finrank ℝ E : ℝ) ≤ n')
    (h1 : 1 < n') (u : M → ℝ) {x : M} (hgrad : mgradient I u x ≠ 0) :
    ‖mgradient I u x‖ ^ (2 * p - 4) *
        (hessianSqNorm I u x + p * (p - 2) * normalizedHessianGrad I u x ^ 2) ≥
      pLaplaceBeltrami I p u x ^ 2 / n' +
        (n' / (n' - 1)) *
          (pLaplaceBeltrami I p u x / n' -
            (p - 1) * ‖mgradient I u x‖ ^ (p - 2) * normalizedHessianGrad I u x) ^ 2 := by
  classical
  set g := mgradient I u x
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hgrad
  set ν : TangentSpace I x := ‖g‖⁻¹ • g
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn), inv_mul_cancel₀ hgn.ne']
  obtain ⟨uFin, b, i₀, hb0⟩ := exists_orthonormalBasis_mem ν hν_norm
  have hHν : hessian I u x ν ν = normalizedHessianGrad I u x := by
    rw [normalizedHessianGrad_def]; simp only [ν, hessian_smul_left, hessian_smul_right, g]
    field_simp [hgn.ne']
  let rest : Finset uFin := Finset.univ.erase i₀
  set S : ℝ := ∑ j ∈ rest, hessian I u x (b j) (b j)
  have hΔ : laplaceBeltrami I u x = normalizedHessianGrad I u x + S := by
    rw [laplaceBeltrami_eq_sum_hessian I u x b, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      hb0, hHν]
  have hcard : rest.card + 1 = Module.finrank ℝ E := by
    have htot : Fintype.card uFin = Module.finrank ℝ E := by
      have := Module.finrank_eq_card_basis b.toBasis
      have : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
      omega
    simpa only [rest, Finset.card_univ, htot] using Finset.card_erase_add_one (Finset.mem_univ i₀)
  have hHsq : normalizedHessianGrad I u x ^ 2 + S ^ 2 / (n' - 1) ≤ hessianSqNorm I u x := by
    rw [hessianSqNorm_eq_sum_of_orthonormalBasis I u x b]
    refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
      (f := fun j ↦ hessian I u x (b i) (b j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hb0, hHν]
    gcongr
    have hmle : (rest.card : ℝ) ≤ n' - 1 := by
      have : (rest.card : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by exact_mod_cast hcard
      linarith
    rw [div_le_iff₀ (sub_pos.mpr h1), mul_comm]
    exact (sq_sum_le_card_mul_sum_sq (s := rest)
      (f := fun j : uFin ↦ hessian I u x (b j) (b j))).trans
      (mul_le_mul_of_nonneg_right hmle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hΔp : pLaplaceBeltrami I p u x =
      ‖g‖ ^ (p - 2) * (S + (p - 1) * normalizedHessianGrad I u x) := by
    rw [pLaplaceBeltrami_def, ← normalizedHessianGrad_def, hΔ]; ring
  have hpow : ‖g‖ ^ (2 * p - 4) = (‖g‖ ^ (p - 2)) ^ 2 := by
    rw [sq, ← Real.rpow_add hgn]; congr 1; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a := ‖g‖ ^ (2 * p - 4))
    (by linarith : normalizedHessianGrad I u x ^ 2 + S ^ 2 / (n' - 1) +
        p * (p - 2) * normalizedHessianGrad I u x ^ 2 ≤
      hessianSqNorm I u x + p * (p - 2) * normalizedHessianGrad I u x ^ 2)
    (Real.rpow_nonneg hgn.le _))
  rw [hΔp, hpow]
  apply le_of_eq
  field_simp [(zero_lt_one.trans h1).ne', (sub_pos.mpr h1).ne']
  ring


end HessianNormAndCurvatureDimension

/-! ### 3. Local `C³` Bochner formula at interior points -/

section LocalBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
private lemma contDiffAt_three_taylor_poly {F : E → ℝ} {z₀ : E} (hF : ContDiffAt ℝ 3 F z₀) :
    ∃ P : E → ℝ, ContDiff ℝ ∞ P ∧
      P z₀ = F z₀ ∧
      fderiv ℝ P z₀ = fderiv ℝ F z₀ ∧
      fderiv ℝ (fderiv ℝ P) z₀ = fderiv ℝ (fderiv ℝ F) z₀ ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ P)) z₀ = fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z₀ := by
  let d1 := fderiv ℝ F z₀
  let d2 := fderiv ℝ (fderiv ℝ F) z₀
  let d3 := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z₀
  have hF2 : ContDiffAt ℝ 2 F z₀ := hF.of_le (by norm_num)
  have hF1 : ContDiffAt ℝ 2 (fderiv ℝ F) z₀ := hF.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)
  have hd2_symm : ∀ u v : E, d2 u v = d2 v u := fun u v ↦
    hF2.isSymmSndFDerivAt (by simp) u v
  have hd3_symm12 : ∀ u v w : E, d3 u v w = d3 v u w := fun u v w ↦
    congrFun (congrArg DFunLike.coe (hF1.isSymmSndFDerivAt (by simp) u v)) w
  have hd3_symm23 : ∀ u v w : E, d3 u v w = d3 u w v := fun u v w ↦ by
    have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) z₀ :=
      (hF1.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hev : (fun z ↦ fderiv ℝ (fderiv ℝ F) z v w) =ᶠ[𝓝 z₀]
        (fun z ↦ fderiv ℝ (fderiv ℝ F) z w v) :=
      (hF2.eventually (by simp)).mono fun z hz ↦ hz.isSymmSndFDerivAt (by simp) v w
    have h1 : fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ F) z v w) z₀ u = d3 u v w := by
      have h' := (hD2.hasFDerivAt.clm_apply (hasFDerivAt_const v z₀)).clm_apply
        (hasFDerivAt_const w z₀)
      simpa [d3] using congrFun (congrArg DFunLike.coe h'.fderiv) u
    have h2 : fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ F) z w v) z₀ u = d3 u w v := by
      have h' := (hD2.hasFDerivAt.clm_apply (hasFDerivAt_const w z₀)).clm_apply
        (hasFDerivAt_const v z₀)
      simpa [d3] using congrFun (congrArg DFunLike.coe h'.fderiv) u
    rw [← h1, ← h2, hev.fderiv_eq]
  have hs : ∀ z : E, HasFDerivAt (fun y : E ↦ y - z₀) (ContinuousLinearMap.id ℝ E) z := fun z ↦
    (hasFDerivAt_id z).sub_const z₀
  have h1_fn : ∀ z : E, HasFDerivAt (fun y : E ↦ d1 (y - z₀)) d1 z := fun z ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using d1.hasFDerivAt.comp z (hs z)
  have h2_fn : ∀ z : E, HasFDerivAt (fun y : E ↦ d2 (y - z₀)) d2 z := fun z ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using d2.hasFDerivAt.comp z (hs z)
  have h3_fn : ∀ z : E, HasFDerivAt (fun y : E ↦ d3 (y - z₀)) d3 z := fun z ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using d3.hasFDerivAt.comp z (hs z)
  have hQ : ∀ z : E, HasFDerivAt (fun y : E ↦ d3 (y - z₀) (y - z₀)) ((2 : ℝ) • d3 (z - z₀)) z :=
    fun z ↦ by
      convert (h3_fn z).clm_apply (hs z) using 1
      ext u v
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
      rw [hd3_symm12 u]; ring
  let P : E → ℝ := fun z ↦
    F z₀ + d1 (z - z₀) + (1 / 2 : ℝ) * d2 (z - z₀) (z - z₀) +
      (1 / 6 : ℝ) * d3 (z - z₀) (z - z₀) (z - z₀)
  have hshift : ContDiff ℝ ∞ (fun z : E ↦ z - z₀) := contDiff_id.sub contDiff_const
  have hP_smooth : ContDiff ℝ ∞ P :=
    (((contDiff_const.add (d1.contDiff.comp hshift)).add
      (contDiff_const.mul ((d2.contDiff.comp hshift).clm_apply hshift))).add
      (contDiff_const.mul (((d3.contDiff.comp hshift).clm_apply hshift).clm_apply hshift)))
  have hP_fderiv : ∀ z : E,
      fderiv ℝ P z = d1 + d2 (z - z₀) + (1 / 2 : ℝ) • d3 (z - z₀) (z - z₀) := fun z ↦ by
    have h2 : HasFDerivAt (fun y : E ↦ d2 (y - z₀) (y - z₀)) ((2 : ℝ) • d2 (z - z₀)) z := by
      convert (h2_fn z).clm_apply (hs z) using 1
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
      rw [hd2_symm v]; ring
    have h3 : HasFDerivAt (fun y : E ↦ d3 (y - z₀) (y - z₀) (y - z₀))
        ((3 : ℝ) • d3 (z - z₀) (z - z₀)) z := by
      convert (hQ z).clm_apply (hs z) using 1
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
      rw [hd3_symm23 (z - z₀) v (z - z₀)]; ring
    have htot : HasFDerivAt P
        (0 + d1 + (1 / 2 : ℝ) • ((2 : ℝ) • d2 (z - z₀)) +
          (1 / 6 : ℝ) • ((3 : ℝ) • d3 (z - z₀) (z - z₀))) z :=
      (((hasFDerivAt_const (F z₀) z).add (h1_fn z)).add
        (h2.const_mul (1 / 2 : ℝ))).add (h3.const_mul (1 / 6 : ℝ))
    rw [htot.fderiv]; ext v; simp only [add_apply, smul_apply, zero_add, smul_eq_mul]; ring
  have hP_fderiv2 : ∀ z : E, fderiv ℝ (fderiv ℝ P) z = d2 + d3 (z - z₀) := fun z ↦ by
    rw [show fderiv ℝ P = fun y ↦ d1 + d2 (y - z₀) + (1 / 2 : ℝ) • d3 (y - z₀) (y - z₀) from
      funext hP_fderiv]
    have htot : HasFDerivAt (fun y ↦ d1 + d2 (y - z₀) + (1 / 2 : ℝ) • d3 (y - z₀) (y - z₀))
        (0 + d2 + (1 / 2 : ℝ) • ((2 : ℝ) • d3 (z - z₀))) z :=
      ((hasFDerivAt_const d1 z).add (h2_fn z)).add ((hQ z).const_smul (1 / 2 : ℝ))
    rw [htot.fderiv]; ext u v; simp only [add_apply, smul_apply, zero_add, smul_eq_mul]; ring
  have hP_fderiv3 : fderiv ℝ (fderiv ℝ (fderiv ℝ P)) z₀ = d3 := by
    rw [show fderiv ℝ (fderiv ℝ P) = fun y ↦ d2 + d3 (y - z₀) from funext hP_fderiv2]
    have htot : HasFDerivAt (fun y ↦ d2 + d3 (y - z₀)) (0 + d3) z₀ :=
      (hasFDerivAt_const d2 z₀).add (h3_fn z₀)
    simpa only [zero_add] using htot.fderiv
  exact ⟨P, hP_smooth, by simp [P], by simp [hP_fderiv z₀, d1], by simp [hP_fderiv2 z₀, d2],
    hP_fderiv3⟩

private lemma exists_contMDiff_threeJet_eq [T2Space M] [IsManifold I ∞ M]
    {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ) 3 f x) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧
      let H := (f - g) ∘ (extChartAt I x).symm
      H (extChartAt I x x) = 0 ∧
      fderiv ℝ H (extChartAt I x x) = 0 ∧
      fderiv ℝ (fderiv ℝ H) (extChartAt I x x) = 0 ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ H)) (extChartAt I x x) = 0 := by
  set φ := extChartAt I x
  set z₀ := φ x
  have hF3 : ContDiffAt ℝ 3 (f ∘ φ.symm) z₀ :=
    hf.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx
  obtain ⟨P, hP_smooth, hP0, hP1, hP2, hP3⟩ := contDiffAt_three_taylor_poly hF3
  have hP3' : ContDiffAt ℝ 3 P z₀ := (hP_smooth.of_le (by simp)).contDiffAt
  have hz₀_int : z₀ ∈ interior φ.target := I.isInteriorPoint_iff.mp hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀_int
  let b : ContDiffBump z₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hcb_sub : closedBall z₀ b.rOut ⊆ φ.target := fun y hy ↦ by
    apply interior_subset; apply hr_sub; rw [Metric.mem_ball]
    have hle : dist y z₀ ≤ r / 2 := by simpa [b] using hy
    linarith
  obtain ⟨g, hg_smooth, -, -, hg_eq⟩ := exists_contMDiff_comp_extChartAt_symm_eq
    (b.contDiff.mul hP_smooth) b.hasCompactSupport.mul_right
    (tsupport_mul_subset_left.trans (b.tsupport_eq.symm ▸ hcb_sub))
  have hgP : g ∘ φ.symm =ᶠ[𝓝 z₀] P := by
    filter_upwards [Filter.mem_of_superset (isOpen_interior.mem_nhds hz₀_int) interior_subset,
      b.eventuallyEq_one] with y hy hb1
    have hb1' : b y = 1 := by simpa using hb1
    rw [Function.comp_apply, show g (φ.symm y) = b y * P y from hg_eq y hy, hb1', one_mul]
  have hH_eq : (f - g) ∘ φ.symm =ᶠ[𝓝 z₀] fun z ↦ f (φ.symm z) - P z :=
    hgP.mono fun z hz ↦ by simp only [Function.comp_apply, Pi.sub_apply] at hz ⊢; rw [hz]
  have hD3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (f ∘ φ.symm))) z₀ :=
    ((hF3.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hP_D3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ P)) z₀ :=
    ((hP3'.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hH_fderiv : fderiv ℝ ((f - g) ∘ φ.symm) =ᶠ[𝓝 z₀]
      fun z ↦ fderiv ℝ (f ∘ φ.symm) z - fderiv ℝ P z := by
    filter_upwards [hH_eq.fderiv (𝕜 := ℝ), (hF3.eventually (by simp)).mono fun z hz ↦
      hz.differentiableAt (by norm_num)] with z hz hdz
    rw [hz]
    exact (hdz.hasFDerivAt.fun_sub
      (hP_smooth.contDiffAt.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt).fderiv
  have hH_fderiv2 : fderiv ℝ (fderiv ℝ ((f - g) ∘ φ.symm)) =ᶠ[𝓝 z₀]
      fun z ↦ fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) z - fderiv ℝ (fderiv ℝ P) z := by
    filter_upwards [hH_fderiv.fderiv (𝕜 := ℝ),
      ((hF3.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).eventually (by simp)).mono
        fun z hz ↦ hz.differentiableAt (by norm_num),
      ((hP3'.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).eventually (by simp)).mono
        fun z hz ↦ hz.differentiableAt (by norm_num)] with z hz hdz hPz
    rw [hz]
    exact (hdz.hasFDerivAt.fun_sub hPz.hasFDerivAt).fderiv
  refine ⟨g, hg_smooth, ?_, ?_, ?_, ?_⟩
  · simpa [hP0] using hH_eq.self_of_nhds
  · have h1 := hH_fderiv.self_of_nhds; dsimp only at h1; rw [h1, hP1, sub_self]
  · have h2 := hH_fderiv2.self_of_nhds; dsimp only at h2; rw [h2, hP2, sub_self]
  · rw [hH_fderiv2.fderiv_eq, (hD3.hasFDerivAt.fun_sub hP_D3.hasFDerivAt).fderiv, hP3, sub_self]

omit [FiniteDimensional ℝ E] in
private lemma fderiv_sum_mul_eq_zero_of_vanishing_twoJet {ι : Type*} [Fintype ι]
    {A B : ι → E → ℝ} {z₀ : E} (hA : ∀ i, ContDiffAt ℝ 2 (A i) z₀)
    (hB : ∀ i, ContDiffAt ℝ 2 (B i) z₀) (hB0 : ∀ i, B i z₀ = 0)
    (hB1 : ∀ i, fderiv ℝ (B i) z₀ = 0) (hB2 : ∀ i, fderiv ℝ (fderiv ℝ (B i)) z₀ = 0) :
    fderiv ℝ (fun z ↦ ∑ i, A i z * B i z) z₀ = 0 ∧
      fderiv ℝ (fderiv ℝ (fun z ↦ ∑ i, A i z * B i z)) z₀ = 0 := by
  have h1 : ∀ i, HasFDerivAt (fun z ↦ A i z * B i z) 0 z₀ := fun i ↦ by
    simpa [hB0 i, hB1 i] using ((hA i).differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      ((hB i).differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨by simpa using (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i).fderiv, ?_⟩
  have h1ev : fderiv ℝ (fun z ↦ ∑ i, A i z * B i z) =ᶠ[𝓝 z₀]
      fun z ↦ ∑ i, (A i z • fderiv ℝ (B i) z + B i z • fderiv ℝ (A i) z) := by
    have hd : ∀ i, ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (A i) z ∧ DifferentiableAt ℝ (B i) z :=
      fun i ↦ (((hA i).eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)).and
        (((hB i).eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num))
    filter_upwards [Filter.eventually_all.mpr hd] with z hz
    exact (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hz i).1.hasFDerivAt.fun_mul (hz i).2.hasFDerivAt).fderiv
  rw [h1ev.fderiv_eq]
  have h2 : ∀ i, HasFDerivAt
      (fun z ↦ A i z • fderiv ℝ (B i) z + B i z • fderiv ℝ (A i) z) 0 z₀ := fun i ↦ by
    have hDA := ((hA i).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hDB := ((hB i).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
    convert (((hA i).differentiableAt (by norm_num)).hasFDerivAt.smul hDB.hasFDerivAt).add
      (((hB i).differentiableAt (by norm_num)).hasFDerivAt.smul hDA.hasFDerivAt) using 1
    ext u v; simp [hB0 i, hB1 i, hB2 i]
  simpa using (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ h2 i).fderiv

omit [FiniteDimensional ℝ E] in
private lemma gram_injective [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x : M} {d : ℕ} (b : Module.Basis (Fin d) ℝ (TangentSpace I x))
    {a : Fin d → ℝ} (ha : ∀ j, ∑ i, a i * inner ℝ (b i) (b j) = 0) :
    ∀ i, a i = 0 := by
  have hnorm : inner ℝ (∑ i, a i • b i) (∑ j, a j • b j) = 0 := by
    rw [inner_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [sum_inner]
    have : ∑ i, inner ℝ (a i • b i) (a j • b j) = a j * ∑ i, a i * inner ℝ (b i) (b j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [this, ha j, mul_zero]
  exact Fintype.linearIndependent_iff.mp b.linearIndependent a (inner_self_eq_zero.mp hnorm)

private lemma contMDiffAt_divergence_of_smooth [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {X : (x : M) → TangentSpace I x} {x : M}
    (hX : ContMDiffAt I I.tangent ((n : ℕ∞ω) + 1) (T% X) x) :
    ContMDiffAt I 𝓘(ℝ) n (divergence I X) x := by
  let _ : IsManifold I ((n : ℕ∞ω) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((n : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hTm : IsManifold I.tangent ∞ (TangentBundle I M) := inferInstance
  let _ : IsManifold I.tangent ((n : ℕ∞ω) + 1) (TangentBundle I M) := hTm.of_le (by simp)
  let _ : IsContMDiffRiemannianBundle I ((n : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨V, hVx, -, hXV⟩ := hX.contMDiffOn (m := (n : ℕ∞ω) + 1) le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] at hVx
  obtain ⟨U, hUV, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hVx
  have hA := contMDiffOn_leviCivitaConnection (n := (n : ℕ∞ω)) (m := ∞) (k := ∞)
    hU_open (by simp) (by simp) (hXV.mono hUV)
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have hUeb : IsOpen (U ∩ e.baseSet) := hU_open.inter e.open_baseSet
  have heh : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) n
      (fun y ↦ (eh ⟨y, leviCivitaConnection I M X y⟩).2) (U ∩ e.baseSet) := by
    rw [← eh.contMDiffOn_section_iff hUeb (by simp [eh])]; exact hA.mono inter_subset_left
  have ht : ContMDiffOn I 𝓘(ℝ) n
      (fun y ↦ TauCeti.traceCLM ℝ E ((eh ⟨y, leviCivitaConnection I M X y⟩).2)) (U ∩ e.baseSet) :=
    ContMDiffOn.clm_apply contMDiffOn_const heh
  refine (ht.congr fun y hy ↦ ?_).contMDiffAt
    (hUeb.mem_nhds ⟨hxU, mem_baseSet_trivializationAt E (TangentSpace I) x⟩)
  let L := e.continuousLinearEquivAt ℝ y hy.2
  have hconj : (eh ⟨y, leviCivitaConnection I M X y⟩).2 =
      L.toContinuousLinearMap.comp
        ((leviCivitaConnection I M X y).comp L.symm.toContinuousLinearMap) := by
    ext v
    simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
      Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
      e.continuousLinearMapAt_apply_of_mem ℝ hy.2]
  rw [hconj, TauCeti.traceCLM_apply, divergence_def]
  have hcomp :
      (L.toContinuousLinearMap.comp
        ((leviCivitaConnection I M X y).comp L.symm.toContinuousLinearMap)).toLinearMap =
        L.toLinearEquiv.conj (leviCivitaConnection I M X y).toLinearMap := by ext v; rfl
  rw [hcomp, LinearMap.trace_conj']

private lemma contMDiffAt_laplaceBeltrami_of_smooth [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) ((n : ℕ∞ω) + 2) f x) :
    ContMDiffAt I 𝓘(ℝ) n (laplaceBeltrami I f) x := by
  let _ : IsManifold I ((n : ℕ∞ω) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I ((n : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad : ContMDiffAt I I.tangent ((n : ℕ∞ω) + 1) (T% (mgradient I f)) x :=
    contMDiffAt_mgradient (n := (n : ℕ∞ω) + 1) (by simpa [add_assoc, one_add_one_eq_two] using hf)
  rw [show laplaceBeltrami I f = divergence I (mgradient I f) from funext (laplaceBeltrami_def I f)]
  exact contMDiffAt_divergence_of_smooth (n := n) hgrad

omit [FiniteDimensional ℝ E] in
private lemma gram_twoJet_vanish [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x : M} {d : ℕ} (e₀ : Fin d → E) (b : Module.Basis (Fin d) ℝ (TangentSpace I x))
    {G : Fin d → Fin d → E → ℝ} {C : Fin d → E → ℝ} {H : E → ℝ} {z₀ : E}
    (hG : ∀ i j, ContDiffAt ℝ 2 (G i j) z₀) (hC : ∀ i, ContDiffAt ℝ 2 (C i) z₀)
    (hH : ContDiffAt ℝ 3 H z₀)
    (hG0 : ∀ i j, G i j z₀ = inner ℝ (b i) (b j))
    (hgram : ∀ j, (fun z ↦ ∑ i, G i j z * C i z) =ᶠ[𝓝 z₀] fun z ↦ fderiv ℝ H z (e₀ j))
    (hH1 : fderiv ℝ H z₀ = 0) (hH2 : fderiv ℝ (fderiv ℝ H) z₀ = 0)
    (hH3 : fderiv ℝ (fderiv ℝ (fderiv ℝ H)) z₀ = 0) :
    (∀ i, C i z₀ = 0) ∧ (∀ i, fderiv ℝ (C i) z₀ = 0) ∧
      (∀ i, fderiv ℝ (fderiv ℝ (C i)) z₀ = 0) := by
  let _ : AddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.addCommGroup
  have hc0 : ∀ i, C i z₀ = 0 := by
    refine gram_injective b fun j ↦ ?_
    have h0 := (hgram j).self_of_nhds; dsimp only at h0
    rw [hH1, zero_apply] at h0; simpa [hG0, mul_comm] using h0
  have hc1 : ∀ i, fderiv ℝ (C i) z₀ = 0 := by
    have hpt : ∀ u : E, ∀ i, fderiv ℝ (C i) z₀ u = 0 := fun u ↦ by
      refine gram_injective b fun j ↦ ?_
      have hfd := congrFun (congrArg DFunLike.coe ((hgram j).fderiv_eq (𝕜 := ℝ))) u
      have hsum_fd : fderiv ℝ (fun z ↦ ∑ i, G i j z * C i z) z₀ u =
          ∑ i, G i j z₀ * fderiv ℝ (C i) z₀ u := by
        have hterm : ∀ i, HasFDerivAt (fun z ↦ G i j z * C i z)
            (G i j z₀ • fderiv ℝ (C i) z₀) z₀ := fun i ↦ by
          simpa [hc0 i] using ((hG i j).differentiableAt (by norm_num)).hasFDerivAt.fun_mul
            ((hC i).differentiableAt (by norm_num)).hasFDerivAt
        simpa [sum_apply, smul_apply, smul_eq_mul] using
          congrFun (congrArg DFunLike.coe
            (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).fderiv) u
      have hD2 : DifferentiableAt ℝ (fderiv ℝ H) z₀ :=
        (hH.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).differentiableAt (by norm_num)
      rw [hsum_fd, fderiv_clm_apply_const_apply hD2 (e₀ j) u, hH2, zero_apply, zero_apply] at hfd
      simpa [hG0, mul_comm] using hfd
    intro i; ext u; exact hpt u i
  have hc2 : ∀ i, fderiv ℝ (fderiv ℝ (C i)) z₀ = 0 := by
    have hpt : ∀ u v : E, ∀ i, fderiv ℝ (fderiv ℝ (C i)) z₀ u v = 0 := fun u v ↦ by
      refine gram_injective b fun j ↦ ?_
      have hfd2 := congrFun (congrArg DFunLike.coe
        (congrFun (congrArg DFunLike.coe (((hgram j).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ))) u)) v
      have hrhs : fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ H z (e₀ j))) z₀ u v = 0 := by
        have hD2_ev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (fderiv ℝ H) z :=
          ((hH.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).eventually (by simp)).mono
            fun z hz ↦ hz.differentiableAt (by norm_num)
        have hD3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ H)) z₀ :=
          ((hH.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).fderiv_right
            (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
        have hDg : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ fderiv ℝ H z (e₀ j))) z₀ :=
          (((hH.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).clm_apply
            contDiffAt_const).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
            one_ne_zero
        have hv_ev : (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ H y (e₀ j)) z v) =ᶠ[𝓝 z₀]
            fun z ↦ fderiv ℝ (fderiv ℝ H) z v (e₀ j) :=
          hD2_ev.mono fun z hdz ↦ fderiv_clm_apply_const_apply hdz (e₀ j) v
        rw [← fderiv_clm_apply_const_apply hDg v u, hv_ev.fderiv_eq]
        have h' := (hD3.hasFDerivAt.clm_apply (hasFDerivAt_const v z₀)).clm_apply
          (hasFDerivAt_const (e₀ j) z₀)
        simpa [hH3] using congrFun (congrArg DFunLike.coe h'.fderiv) u
      have hlhs_ev : fderiv ℝ (fun z ↦ ∑ i, G i j z * C i z) =ᶠ[𝓝 z₀]
          fun z ↦ ∑ i, (G i j z • fderiv ℝ (C i) z + C i z • fderiv ℝ (G i j) z) := by
        have h1 : ∀ i, ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (G i j) z ∧ DifferentiableAt ℝ (C i) z :=
          fun i ↦ (((hG i j).eventually (by simp)).mono fun z hz ↦
            hz.differentiableAt (by norm_num)).and
            (((hC i).eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num))
        filter_upwards [Filter.eventually_all.mpr h1] with z hz
        exact (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
          (hz i).1.hasFDerivAt.fun_mul (hz i).2.hasFDerivAt).fderiv
      have hlhs : fderiv ℝ (fderiv ℝ (fun z ↦ ∑ i, G i j z * C i z)) z₀ u v =
          ∑ i, G i j z₀ * fderiv ℝ (fderiv ℝ (C i)) z₀ u v := by
        rw [hlhs_ev.fderiv_eq]
        have hterm : ∀ i, HasFDerivAt
            (fun z ↦ G i j z • fderiv ℝ (C i) z + C i z • fderiv ℝ (G i j) z)
            (G i j z₀ • fderiv ℝ (fderiv ℝ (C i)) z₀) z₀ := fun i ↦ by
          have hDg := ((hG i j).fderiv_right
            (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
          have hDc := ((hC i).fderiv_right
            (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
          convert (((hG i j).differentiableAt (by norm_num)).hasFDerivAt.smul
            hDc.hasFDerivAt).fun_add
            (((hC i).differentiableAt (by norm_num)).hasFDerivAt.smul
              hDg.hasFDerivAt) using 1
          ext a b'; simp [hc0 i, hc1 i]
        simpa [sum_apply, smul_apply, smul_eq_mul] using
          congrFun (congrArg DFunLike.coe
            (congrFun (congrArg DFunLike.coe
              (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).fderiv) u)) v
      rw [hlhs, hrhs] at hfd2
      simpa [hG0, mul_comm] using hfd2
    intro i; ext u v; exact hpt u v i
  exact ⟨hc0, hc1, hc2⟩

section FrameVanish

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)

private local instance : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)

private local instance : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private local instance : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private lemma mvfderiv_laplaceBeltrami_eq_zero_of_frame_vanish
    {h : M → ℝ} {x : M} (hx_int : I.IsInteriorPoint x) (hh3 : ContMDiffAt I 𝓘(ℝ) 3 h x)
    {d : ℕ} (e₀ : Fin d → TangentSpace I x) (c : Fin d → M → ℝ)
    (hc_cd2 : ∀ i, ContMDiffAt I 𝓘(ℝ) 2 (c i) x)
    (hgrad_decomp : ∀ y ∈ (chartAt H x).source,
      mgradient I h y = ∑ i, c i y • FiberBundle.extend E (e₀ i) y)
    (hc0 : ∀ i, (c i ∘ (extChartAt I x).symm) (extChartAt I x x) = 0)
    (hc1 : ∀ i, fderiv ℝ (c i ∘ (extChartAt I x).symm) (extChartAt I x x) = 0)
    (hc2 : ∀ i, fderiv ℝ (fderiv ℝ (c i ∘ (extChartAt I x).symm)) (extChartAt I x x) = 0) :
    mvfderiv I (laplaceBeltrami I h) x = 0 := by
  set φ := extChartAt I x; set z₀ := φ x
  let E_vec (i : Fin d) : (y : M) → TangentSpace I y := FiberBundle.extend E (e₀ i)
  have hsymm : Tendsto φ.symm (𝓝 z₀) (𝓝 x) := by
    have hc := continuousAt_extChartAt_symm_of_isInteriorPoint hx_int
    rwa [ContinuousAt, extChartAt_to_inv] at hc
  have hE_cd : ∀ i, ContMDiffAt I I.tangent 2 (T% (E_vec i)) x := fun i ↦
    FiberBundle.contMDiffAt_extend (k := 2) I E (e₀ i)
  have hgrad_h_cd2 : ContMDiffAt I I.tangent 2 (T% (mgradient I h)) x :=
    contMDiffAt_mgradient (n := 2) (hh3.of_le (by norm_num))
  have hc_chart_cd2 : ∀ i, ContDiffAt ℝ 2 (c i ∘ φ.symm) z₀ := fun i ↦
    (hc_cd2 i).contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int
  have hlap_h_ev : laplaceBeltrami I h =ᶠ[𝓝 x]
      fun y ↦ ∑ i, (c i y * divergence I (E_vec i) y + mvfderiv I (c i) y (E_vec i y)) := by
    have hE_md : ∀ i, ∀ᶠ y in 𝓝 x, MDiffAt (T% (E_vec i)) y := fun i ↦
      (hE_cd i).eventually_mdifferentiableAt (by norm_num)
    have hc_md : ∀ i, ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) (c i) y := fun i ↦
      (hc_cd2 i).eventually_mdifferentiableAt (by norm_num)
    filter_upwards [chart_source_mem_nhds H x,
      hgrad_h_cd2.eventually_mdifferentiableAt (by norm_num),
      Filter.eventually_all.mpr hE_md, Filter.eventually_all.mpr hc_md] with y hy hgy hEy hcy
    have hterm_md : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        MDiffAt (T% (fun z ↦ c i z • E_vec i z)) y := fun i _ ↦ (hcy i).smul_section (hEy i)
    have hdiv_eq : divergence I (mgradient I h) y =
        divergence I (fun z ↦ ∑ i, c i z • E_vec i z) y := by
      simp only [divergence_def, (leviCivitaConnection I M).isCovariantDerivativeOnUniv
        |>.congr_of_eventuallyEq hgy (MDifferentiableAt.sum_section hterm_md) Filter.univ_mem
        (Filter.eventually_of_mem ((chartAt H x).open_source.mem_nhds hy) hgrad_decomp)]
    rw [laplaceBeltrami_def, hdiv_eq, divergence_finsetSum I Finset.univ _ y hterm_md]
    exact Finset.sum_congr rfl fun i _ ↦
      divergence_smul_function I (c i) (E_vec i) y (hcy i) (hEy i)
  have hlap_fderiv0 : fderiv ℝ (laplaceBeltrami I h ∘ φ.symm) z₀ = 0 := by
    have hterm_ev : ∀ i, (fun z ↦ (c i ∘ φ.symm) z * (divergence I (E_vec i) ∘ φ.symm) z +
        mvfderiv I (c i) (φ.symm z) (E_vec i (φ.symm z))) =ᶠ[𝓝 z₀]
        fun z ↦ (divergence I (E_vec i) ∘ φ.symm) z * (c i ∘ φ.symm) z +
          fderiv ℝ (c i ∘ φ.symm) z (e₀ i) := fun i ↦ by
      filter_upwards [hsymm.eventually
        (mvfderiv_extend_eventuallyEq_of_isInteriorPoint hx_int ((hc_cd2 i).of_le one_le_two)
          (e₀ i)),
        Filter.mem_of_superset (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.mp hx_int))
          interior_subset] with z hz_mv hz_tgt
      simp only [Function.comp_apply, E_vec]
      rw [hz_mv, Function.comp_apply, φ.right_inv hz_tgt, mul_comm]
    have hcomb : laplaceBeltrami I h ∘ φ.symm =ᶠ[𝓝 z₀]
        fun z ↦ ∑ i, ((divergence I (E_vec i) ∘ φ.symm) z * (c i ∘ φ.symm) z +
          fderiv ℝ (c i ∘ φ.symm) z (e₀ i)) := by
      filter_upwards [hsymm.eventually hlap_h_ev, Filter.eventually_all.mpr hterm_ev] with z hz1 hz2
      rw [Function.comp_apply, hz1]; exact Finset.sum_congr rfl fun i _ ↦ hz2 i
    rw [hcomb.fderiv_eq]
    have hterm_fd : ∀ i : Fin d, HasFDerivAt
        (fun z ↦ (divergence I (E_vec i) ∘ φ.symm) z * (c i ∘ φ.symm) z +
          fderiv ℝ (c i ∘ φ.symm) z (e₀ i : E)) (0 : E →L[ℝ] ℝ) z₀ := by
      intro i
      have hdiv_cd : ContMDiffAt I 𝓘(ℝ) 1 (divergence I (E_vec i)) x :=
        contMDiffAt_divergence_of_smooth (n := 1) (by simpa [one_add_one_eq_two] using hE_cd i)
      have hdiv_d : DifferentiableAt ℝ (divergence I (E_vec i) ∘ φ.symm) z₀ :=
        (hdiv_cd.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int).differentiableAt
          one_ne_zero
      have h1 : HasFDerivAt
          (fun z ↦ (divergence I (E_vec i) ∘ φ.symm) z * (c i ∘ φ.symm) z) (0 : E →L[ℝ] ℝ) z₀ := by
        convert hdiv_d.hasFDerivAt.fun_mul
          ((hc_chart_cd2 i).differentiableAt (by norm_num)).hasFDerivAt using 1
        ext w
        have hci0 : c i (φ.symm z₀) = 0 := hc0 i
        simp [Function.comp_apply, hci0, hc1 i]
      have h2 : HasFDerivAt (fun z ↦ fderiv ℝ (c i ∘ φ.symm) z (e₀ i : E)) (0 : E →L[ℝ] ℝ) z₀ := by
        have hDc := ((hc_chart_cd2 i).fderiv_right
          (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
        let hv : E := e₀ i
        convert hDc.hasFDerivAt.clm_apply (hasFDerivAt_const hv z₀) using 1
        ext w
        simp [hc2 i]
      exact by simpa using h1.fun_add h2
    exact by simpa using (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_fd i).fderiv
  have hlap_h_cd1 := contMDiffAt_laplaceBeltrami_of_smooth (n := 1) (hh3.of_le (by norm_num))
  exact mvfderiv_eq_zero_of_fderiv_comp_extChartAt_symm_eq_zero
    ((hlap_h_cd1.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int).differentiableAt
      one_ne_zero) hlap_fderiv0

private lemma laplaceBeltrami_norm_sq_eq_of_frame_vanish
    {f g : M → ℝ} {x : M} (hx_int : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ) 3 f x) (hg : ContMDiffAt I 𝓘(ℝ) 3 g x)
    {d : ℕ} (e₀ : Fin d → TangentSpace I x) (c : Fin d → M → ℝ)
    (hc_cd2 : ∀ i, ContMDiffAt I 𝓘(ℝ) 2 (c i) x)
    (hgrad_decomp : ∀ y ∈ (chartAt H x).source,
      mgradient I (f - g) y = ∑ i, c i y • FiberBundle.extend E (e₀ i) y)
    (hc0 : ∀ i, (c i ∘ (extChartAt I x).symm) (extChartAt I x x) = 0)
    (hc1 : ∀ i, fderiv ℝ (c i ∘ (extChartAt I x).symm) (extChartAt I x x) = 0)
    (hc2 : ∀ i, fderiv ℝ (fderiv ℝ (c i ∘ (extChartAt I x).symm)) (extChartAt I x x) = 0) :
    laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x =
      laplaceBeltrami I (fun y ↦ ‖mgradient I g y‖ ^ 2) x := by
  set φ := extChartAt I x; set z₀ := φ x; set h := f - g
  let E_vec (i : Fin d) : (y : M) → TangentSpace I y := FiberBundle.extend E (e₀ i)
  have hsymm : Tendsto φ.symm (𝓝 z₀) (𝓝 x) := by
    have hc := continuousAt_extChartAt_symm_of_isInteriorPoint hx_int
    rwa [ContinuousAt, extChartAt_to_inv] at hc
  have hE_cd : ∀ i, ContMDiffAt I I.tangent 2 (T% (E_vec i)) x := fun i ↦
    FiberBundle.contMDiffAt_extend (k := 2) I E (e₀ i)
  have hc_chart_cd2 : ∀ i, ContDiffAt ℝ 2 (c i ∘ φ.symm) z₀ := fun i ↦
    (hc_cd2 i).contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int
  let gmat (i j : Fin d) (y : M) : ℝ := inner ℝ (E_vec i y) (E_vec j y)
  have hgmat_cd2 : ∀ i j, ContDiffAt ℝ 2 (gmat i j ∘ φ.symm) z₀ := fun i j ↦ by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) (hE_cd i) (hE_cd j)
    exact h1.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int
  let δ : M → ℝ := fun y ↦ ‖mgradient I f y‖ ^ 2 - ‖mgradient I g y‖ ^ 2
  have hgrad_g_cd2 : ContMDiffAt I I.tangent 2 (T% (mgradient I g)) x :=
    contMDiffAt_mgradient (n := 2) (hg.of_le (by norm_num))
  have hnorm_g_cd2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I g y‖ ^ 2) x := by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgrad_g_cd2 hgrad_g_cd2
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hδ_cd2 : ContMDiffAt I 𝓘(ℝ) 2 δ x := by
    have hgrad_f_cd2 : ContMDiffAt I I.tangent 2 (T% (mgradient I f)) x :=
      contMDiffAt_mgradient (n := 2) (hf.of_le (by norm_num))
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgrad_f_cd2 hgrad_f_cd2
    have hnf : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I f y‖ ^ 2) x := by
      simpa only [real_inner_self_eq_norm_sq] using h1
    exact hnf.sub hnorm_g_cd2
  let A_coef (i : Fin d) (z : E) : ℝ :=
    2 * inner ℝ (mgradient I g (φ.symm z)) (E_vec i (φ.symm z)) +
      ∑ j, (gmat i j ∘ φ.symm) z * (c j ∘ φ.symm) z
  have hA_cd2 : ∀ i, ContDiffAt ℝ 2 (A_coef i) z₀ := fun i ↦ by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgrad_g_cd2 (hE_cd i)
    exact ((contMDiffAt_const.mul h1).contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int).add
      (ContDiffAt.sum fun j _ ↦ (hgmat_cd2 i j).mul (hc_chart_cd2 j))
  have hfg_eq : f = g + h := by ext y; simp [h]
  have hh3 : ContMDiffAt I 𝓘(ℝ) 3 h x := hf.sub hg
  have hδ_chart_ev : δ ∘ φ.symm =ᶠ[𝓝 z₀] fun z ↦ ∑ i, A_coef i z * (c i ∘ φ.symm) z := by
    filter_upwards [hsymm.eventually (chart_source_mem_nhds H x),
      hsymm.eventually (hg.eventually_mdifferentiableAt (by norm_num)),
      hsymm.eventually (hh3.eventually_mdifferentiableAt (by norm_num))]
      with z hz_src hz_g hz_h
    have hnorm_diff : ‖mgradient I f (φ.symm z)‖ ^ 2 - ‖mgradient I g (φ.symm z)‖ ^ 2 =
        2 * inner ℝ (mgradient I g (φ.symm z)) (mgradient I h (φ.symm z)) +
          inner ℝ (mgradient I h (φ.symm z)) (mgradient I h (φ.symm z)) := by
      rw [show mgradient I f (φ.symm z) = mgradient I g (φ.symm z) + mgradient I h (φ.symm z) from
        by rw [hfg_eq, mgradient_add_at hz_g hz_h], norm_add_sq_real, real_inner_self_eq_norm_sq]
      ring
    simp only [Function.comp_apply, δ, A_coef, hnorm_diff, hgrad_decomp (φ.symm z) hz_src,
      inner_sum, sum_inner, real_inner_smul_right, real_inner_smul_left, Finset.mul_sum,
      add_mul, Finset.sum_mul, Finset.sum_add_distrib, gmat, E_vec]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨hδ_fderiv1, hδ_fderiv2⟩ := fderiv_sum_mul_eq_zero_of_vanishing_twoJet hA_cd2
    hc_chart_cd2 hc0 hc1 hc2
  rw [← hδ_chart_ev.fderiv_eq] at hδ_fderiv1
  rw [← hδ_chart_ev.fderiv.fderiv_eq] at hδ_fderiv2
  have hmv_δ0 : mvfderiv I δ x = 0 :=
    mvfderiv_eq_zero_of_fderiv_comp_extChartAt_symm_eq_zero
      ((hδ_cd2.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int).differentiableAt
        (by norm_num)) hδ_fderiv1
  have hlap_δ0 : laplaceBeltrami I δ x = 0 := by
    let bstd := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [laplaceBeltrami_eq_sum_hessian I δ x bstd]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 := hessian_eq_fderiv_fderiv_of_mvfderiv_eq_zero hx_int hδ_cd2 hmv_δ0 (bstd i) (bstd i)
    rw [hδ_fderiv2] at h0
    exact h0
  rw [show (fun y ↦ ‖mgradient I f y‖ ^ 2) = (fun y ↦ ‖mgradient I g y‖ ^ 2) + δ from
    by ext y; simp [δ], laplaceBeltrami_add_of_contMDiffAt I hnorm_g_cd2 hδ_cd2, hlap_δ0, add_zero]

end FrameVanish

/-- **Local `C³` Bochner identity at interior points.** On a smooth Hausdorff Riemannian manifold
(possibly with boundary) with smooth metric, if `x ∉ I.boundary M` and `f` is `C³` at `x`, then
`Δ (‖∇f‖²) x / 2 = ∑ i, ∑ j, (Hess f x (b i) (b j))² + ⟪∇(Δf) x, ∇f x⟫ + Ric_x(∇f x, ∇f x)`
for every orthonormal basis `b` of `TangentSpace I x`. -/
theorem laplaceBeltrami_norm_sq_mgradient_of_contMDiffAt_three
    [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x : M} (hx : x ∉ I.boundary M) (hf : ContMDiffAt I 𝓘(ℝ) 3 f x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x / 2 =
      (∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2) +
        inner ℝ (mgradient I (laplaceBeltrami I f) x) (mgradient I f x) +
        (leviCivitaConnection I M).ricciTensor x (mgradient I f x) (mgradient I f x) := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hx_int : I.IsInteriorPoint x := isInteriorPoint_of_not_mem_boundary hx
  obtain ⟨g, hg_smooth, -, hH1, hH2, hH3⟩ := exists_contMDiff_threeJet_eq hx_int hf
  set h : M → ℝ := f - g; set φ := extChartAt I x; set z₀ := φ x; set Fh : E → ℝ := h ∘ φ.symm
  have hsymm : Tendsto φ.symm (𝓝 z₀) (𝓝 x) := by
    have hc := continuousAt_extChartAt_symm_of_isInteriorPoint hx_int
    rwa [ContinuousAt, extChartAt_to_inv] at hc
  have hg3 : ContMDiffAt I 𝓘(ℝ) 3 g x := (hg_smooth.of_le (by simp)).contMDiffAt
  have hh3 : ContMDiffAt I 𝓘(ℝ) 3 h x := hf.sub hg3
  have hh2 : ContMDiffAt I 𝓘(ℝ) 2 h x := hh3.of_le (by norm_num)
  have hg2 : ContMDiffAt I 𝓘(ℝ) 2 g x := hg3.of_le (by norm_num)
  let e₀ := Module.finBasis ℝ E
  let e₀T : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := e₀
  let E_vec (i : Fin (Module.finrank ℝ E)) : (y : M) → TangentSpace I y :=
    FiberBundle.extend E (e₀T i)
  let t := trivializationAt E (TangentSpace I) x
  let c (i : Fin (Module.finrank ℝ E)) (y : M) : ℝ := e₀.repr ((t ⟨y, mgradient I h y⟩).2) i
  have hgrad_h_cd2 : ContMDiffAt I I.tangent 2 (T% (mgradient I h)) x :=
    contMDiffAt_mgradient (n := 2) hh3
  have hc_cd2 : ∀ i, ContMDiffAt I 𝓘(ℝ) 2 (c i) x := fun i ↦
    (e₀.coord i).toContinuousLinearMap.contMDiffAt.comp x
      ((contMDiffAt_section_iff (IB := I) (F := E) (E := TangentSpace I) (n := 2) x).mp hgrad_h_cd2)
  have hE_cd : ∀ i, ContMDiffAt I I.tangent 2 (T% (E_vec i)) x := fun i ↦
    FiberBundle.contMDiffAt_extend (k := 2) I E (e₀T i)
  have hgrad_h_decomp : ∀ y ∈ (chartAt H x).source,
      mgradient I h y = ∑ i, c i y • E_vec i y := fun y hy ↦ by
    have hyt : y ∈ t.baseSet := by simpa [t] using hy
    have hsymm_t : ∀ w : E, t.symm y w = (t.symmL ℝ y) w := fun w ↦
      (t.symmL_apply (R := ℝ) hyt w).symm
    have hv : (t ⟨y, mgradient I h y⟩).2 = ∑ i, c i y • e₀ i := by
      simp [c]
    rw [show mgradient I h y = t.symm y (t ⟨y, mgradient I h y⟩).2 from
      by simpa using (t.symm_apply_apply_mk hyt (mgradient I h y)).symm, hv, hsymm_t, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hext : E_vec i y = t.symm y (e₀ i) :=
      congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm (I := I) (x := x) (e₀T i)) y
    rw [map_smul, ← hsymm_t, hext]
  let gmat (i j : Fin (Module.finrank ℝ E)) (y : M) : ℝ := inner ℝ (E_vec i y) (E_vec j y)
  have hgmat_cd2 : ∀ i j, ContDiffAt ℝ 2 (gmat i j ∘ φ.symm) z₀ := fun i j ↦ by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) (hE_cd i) (hE_cd j)
    exact h1.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int
  have hgram_eq : ∀ j,
      (fun z ↦ ∑ i, (gmat i j ∘ φ.symm) z * (c i ∘ φ.symm) z) =ᶠ[𝓝 z₀]
        (fun z ↦ fderiv ℝ Fh z (e₀ j)) := fun j ↦ by
    filter_upwards [hsymm.eventually (chart_source_mem_nhds H x),
      hsymm.eventually (mvfderiv_extend_eventuallyEq_of_isInteriorPoint hx_int
        (hh3.of_le (by norm_num)) (e₀T j)),
      Filter.mem_of_superset (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.mp hx_int))
        interior_subset] with z hz_src hz_mv hz_tgt
    have hinner : inner ℝ (mgradient I h (φ.symm z)) (E_vec j (φ.symm z)) =
        mvfderiv I h (φ.symm z) (E_vec j (φ.symm z)) := inner_mgradient ..
    rw [hgrad_h_decomp (φ.symm z) hz_src, sum_inner] at hinner
    calc
      ∑ i, (gmat i j ∘ φ.symm) z * (c i ∘ φ.symm) z
          = ∑ i, inner ℝ (c i (φ.symm z) • E_vec i (φ.symm z)) (E_vec j (φ.symm z)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [gmat, Function.comp_apply, real_inner_smul_left]; ring
      _ = mvfderiv I h (φ.symm z) (E_vec j (φ.symm z)) := hinner
      _ = fderiv ℝ Fh (φ (φ.symm z)) (e₀ j) := hz_mv
      _ = fderiv ℝ Fh z (e₀ j) := by rw [φ.right_inv hz_tgt]
  have hG0 : ∀ i j, (gmat i j ∘ φ.symm) z₀ = inner ℝ (e₀T i) (e₀T j) := fun i j ↦ by
    have hself : φ.symm z₀ = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
    dsimp only [Function.comp_apply, gmat, E_vec]
    rw [hself, FiberBundle.extend_apply_self, FiberBundle.extend_apply_self]
  obtain ⟨hc0, hc1, hc2⟩ := gram_twoJet_vanish (fun i ↦ e₀ i) e₀T hgmat_cd2
    (fun i ↦ (hc_cd2 i).contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int)
    (hh3.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx_int) hG0 hgram_eq hH1 hH2 hH3
  have hgrad_h0 : mgradient I h x = 0 := by
    rw [hgrad_h_decomp x (mem_chart_source H x)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show c i x = 0 by simpa [Function.comp_apply, z₀, φ] using hc0 i, zero_smul]
  have hmv_h0 : mvfderiv I h x = 0 := by
    ext v; rw [← inner_mgradient, hgrad_h0, inner_zero_left, zero_apply]
  have hfg_eq : f = g + h := by ext y; simp [h]
  have hgrad_eq : mgradient I f x = mgradient I g x := by
    rw [hfg_eq, mgradient_add_at (hg2.mdifferentiableAt (by norm_num))
      (hh2.mdifferentiableAt (by norm_num)), hgrad_h0, add_zero]
  have hhess_eq : ∀ v w : TangentSpace I x, hessian I f x v w = hessian I g x v w := fun v w ↦ by
    have hh0 := hessian_eq_fderiv_fderiv_of_mvfderiv_eq_zero hx_int hh2 hmv_h0 v w
    rw [hH2] at hh0
    have hh_zero : hessian I h x v w = 0 := hh0.trans rfl
    rw [hfg_eq, hessian_add_of_contMDiffAt hg2 hh2 v w, hh_zero, add_zero]
  have hmv_lap_h0 : mvfderiv I (laplaceBeltrami I h) x = 0 :=
    mvfderiv_laplaceBeltrami_eq_zero_of_frame_vanish hx_int hh3 (fun i ↦ e₀T i) c hc_cd2
      hgrad_h_decomp hc0 hc1 hc2
  have hmv_lap_eq : mvfderiv I (laplaceBeltrami I f) x = mvfderiv I (laplaceBeltrami I g) x := by
    have hlap_h_cd1 := contMDiffAt_laplaceBeltrami_of_smooth (n := 1) hh3
    have hlap_g_cd1 := contMDiffAt_laplaceBeltrami_of_smooth (n := 1) hg3
    have hlap_fg : laplaceBeltrami I f =ᶠ[𝓝 x] laplaceBeltrami I g + laplaceBeltrami I h := by
      obtain ⟨Vg, hVgx, -, hVg⟩ := hg2.contMDiffOn (m := 2) le_rfl (by simp)
      rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] at hVgx
      obtain ⟨Ug, hUgV, hUg_open, hxUg⟩ := _root_.mem_nhds_iff.mp hVgx
      obtain ⟨Vh, hVhx, -, hVh⟩ := hh2.contMDiffOn (m := 2) le_rfl (by simp)
      rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] at hVhx
      obtain ⟨Uh, hUhV, hUh_open, hxUh⟩ := _root_.mem_nhds_iff.mp hVhx
      filter_upwards [hUg_open.mem_nhds hxUg, hUh_open.mem_nhds hxUh] with y hyg hyh
      rw [hfg_eq,
        laplaceBeltrami_add_of_contMDiffAt I ((hVg.mono hUgV).contMDiffAt (hUg_open.mem_nhds hyg))
        ((hVh.mono hUhV).contMDiffAt (hUh_open.mem_nhds hyh)), Pi.add_apply]
    rw [hlap_fg.mvfderiv_eq,
      mvfderiv_add (hlap_g_cd1.mdifferentiableAt one_ne_zero)
        (hlap_h_cd1.mdifferentiableAt one_ne_zero),
      hmv_lap_h0, add_zero]
  have hlap_norm_eq : laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x =
      laplaceBeltrami I (fun y ↦ ‖mgradient I g y‖ ^ 2) x :=
    laplaceBeltrami_norm_sq_eq_of_frame_vanish hx_int hf hg3 (fun i ↦ e₀T i) c hc_cd2
      hgrad_h_decomp hc0 hc1 hc2
  have hboch := laplaceBeltrami_norm_sq_mgradient hg_smooth x b
  rw [hlap_norm_eq, inner_mgradient, hmv_lap_eq, hgrad_eq]
  simp_rw [hhess_eq]
  linarith

end LocalBochner

/-! ### 4. Pointwise `p`-Bochner identity -/

section PBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Pointwise `p`-Bochner identity.** On a smooth Hausdorff Riemannian manifold (possibly with
boundary) with smooth metric, at any interior point `x ∉ I.boundary M` where `u` is `C³` and
`∇u(x) ≠ 0`, and for every `p : ℝ`,
`P_u^{II}(‖∇u‖^p)(x) = p * ‖∇u‖^(2(p-2)) * (‖∇u‖^(2-p) * (⟪∇(Δ_p u), ∇u⟫ - (p-2) A_u Δ_p u) +`
`|H_u|² + p(p-2) A_u² + Ric(∇u, ∇u))`. -/
theorem pBochner_identity [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : ℝ) {u : M → ℝ} {x : M} (hx : x ∉ I.boundary M)
    (hu : ContMDiffAt I 𝓘(ℝ) 3 u x) (hgrad : mgradient I u x ≠ 0) :
    linearizedPLaplaceII I p u (fun y ↦ ‖mgradient I u y‖ ^ p) x =
      p * (‖mgradient I u x‖ ^ (2 * (p - 2)) *
        (‖mgradient I u x‖ ^ (2 - p) *
          (inner ℝ (mgradient I (pLaplaceBeltrami I p u) x) (mgradient I u x) -
            (p - 2) * normalizedHessianGrad I u x * pLaplaceBeltrami I p u x) +
          hessianSqNorm I u x + p * (p - 2) * normalizedHessianGrad I u x ^ 2 +
          (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x))) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set g := mgradient I u x
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hgrad
  have hgn2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hgn
  set ρ : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
  set A : ℝ := normalizedHessianGrad I u x
  set cov := leviCivitaConnection I M
  have hgrad_cd2 : ContMDiffAt I I.tangent 2 (T% (mgradient I u)) x :=
    contMDiffAt_mgradient (n := 2) (hu.of_le (by norm_num))
  have hgrad_md : MDiffAt (T% (mgradient I u)) x := hgrad_cd2.mdifferentiableAt (by norm_num)
  have hρ_cd2 : ContMDiffAt I 𝓘(ℝ) 2 ρ x := by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgrad_cd2 hgrad_cd2
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hρ_md : MDifferentiableAt I 𝓘(ℝ) ρ x := hρ_cd2.mdifferentiableAt (by norm_num)
  have hu2 : ContMDiffAt I 𝓘(ℝ) 2 u x := hu.of_le (by norm_num)
  -- First derivative of `ρ = ‖∇u‖²`: `dρ(v) = 2 H_u(v, ∇u)`, so `∇ρ = 2 ∇_g g`.
  have hmv_ρ : ∀ v : TangentSpace I x, mvfderiv I ρ x v = 2 * hessian I u x v g := fun v ↦ by
    rw [show ρ = fun y ↦ inner ℝ (mgradient I u y) (mgradient I u y) from
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm]
    have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend E v) hgrad_md hgrad_md
    dsimp only at hmc
    rw [FiberBundle.extend_apply_self,
      ← real_inner_comm (mgradient I u x) (leviCivitaConnection I M (mgradient I u) x v),
      ← ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient] at hmc
    linarith
  have hnorm_grad_ρ : ‖mgradient I ρ x‖ ^ 2 = 4 * ‖cov (mgradient I u) x g‖ ^ 2 := by
    have hgrad_ρ : mgradient I ρ x = (2 : ℝ) • cov (mgradient I u) x g := by
      apply ext_inner_right ℝ; intro v
      rw [inner_mgradient, hmv_ρ v, hessian_symm x hu2 v g,
        ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, real_inner_smul_left]
    rw [hgrad_ρ, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hmv_ρ_g : mvfderiv I ρ x g = 2 * ‖g‖ ^ 2 * A := by
    rw [hmv_ρ g]; dsimp only [A]; rw [normalizedHessianGrad_def]
    have hgn' : ‖mgradient I u x‖ ≠ 0 := hgn.ne'
    change 2 * hessian I u x (mgradient I u x) (mgradient I u x) = _
    field_simp [hgn']; rfl
  -- Chain rule for `‖∇u‖^p = (fun t ↦ t ^ (p / 2)) ∘ ρ`.
  let ψ : ℝ → ℝ := fun t ↦ t ^ (p / 2)
  have hψ_cd2 : ContDiffAt ℝ 2 ψ (ρ x) := Real.contDiffAt_rpow_const (n := 2) (Or.inl hgn2.ne')
  have hψ_d1 : deriv ψ (ρ x) = (p / 2) * ‖g‖ ^ (p - 2) := by
    rw [show deriv ψ (ρ x) = (p / 2) * (‖g‖ ^ 2) ^ (p / 2 - 1) from
      (Real.hasDerivAt_rpow_const (Or.inl hgn2.ne')).deriv,
      ← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul hgn.le]
    congr 2; ring
  have hψ_d2 : deriv (deriv ψ) (ρ x) = (p * (p - 2) / 4) * ‖g‖ ^ (p - 4) := by
    have hd_ev : deriv ψ =ᶠ[𝓝 (ρ x)] fun t ↦ (p / 2) * t ^ (p / 2 - 1) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hgn2] with t ht
      exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).deriv
    rw [hd_ev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (Or.inl hgn2.ne')).const_mul (p / 2))).deriv,
      ← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul hgn.le,
      show (2 : ℕ) * (p / 2 - 1 - 1) = p - 4 by norm_num; ring]
    ring
  have hpow_fun : (fun y ↦ ‖mgradient I u y‖ ^ p) = ψ ∘ ρ := by
    ext y
    simp only [Function.comp_apply, ψ, ρ, ← Real.rpow_natCast ‖mgradient I u y‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; norm_num; ring
  -- Key identity: `H_ρ(g, g) = 2 d(H_u(∇u, ∇u))(g) - 2 ‖∇_g g‖²`.
  have hHuu_md : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ hessian I u y (mgradient I u y) (mgradient I u y)) x := by
    obtain ⟨V, hVx, -, hV⟩ := hu.contMDiffOn (m := 3) le_rfl (by simp)
    rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] at hVx
    obtain ⟨U, hUV, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hVx
    exact (contMDiffAt_hessian_pair (n := 1) (m := ∞) (k := ∞) (by simp) (by simp)
      hU_open (hV.mono hUV) hxU (hgrad_cd2.of_le one_le_two) (hgrad_cd2.of_le one_le_two))
      |>.mdifferentiableAt one_ne_zero
  have hH_ρ_gg : hessian I ρ x g g =
      2 * mvfderiv I (fun y ↦ hessian I u y (mgradient I u y) (mgradient I u y)) x g -
        2 * ‖cov (mgradient I u) x g‖ ^ 2 := by
    have h1 := hessian_apply_eq_mvfderiv_sub x hρ_cd2 (mgradient I u) (mgradient I u) hgrad_md
    have hmv_eq : (fun y ↦ mvfderiv I ρ y (mgradient I u y)) =ᶠ[𝓝 x]
        fun y ↦ (2 : ℝ) * hessian I u y (mgradient I u y) (mgradient I u y) := by
      filter_upwards [hgrad_cd2.eventually_mdifferentiableAt (by norm_num)] with y hgm
      rw [show ρ = fun z ↦ inner ℝ (mgradient I u z) (mgradient I u z) from
        funext fun z ↦ (real_inner_self_eq_norm_sq _).symm]
      have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
        (mgradient I u) hgm hgm
      dsimp only at hmc
      rw [← real_inner_comm (mgradient I u y)
        (leviCivitaConnection I M (mgradient I u) y (mgradient I u y)),
        ← ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient] at hmc
      linarith
    have h2 : mvfderiv I (fun y ↦ mvfderiv I ρ y (mgradient I u y)) x g =
        2 * mvfderiv I (fun y ↦ hessian I u y (mgradient I u y) (mgradient I u y)) x g := by
      rw [hmv_eq.mvfderiv_eq,
        show (fun y ↦ (2 : ℝ) * hessian I u y (mgradient I u y) (mgradient I u y)) =
          (2 : ℝ) • fun y ↦ hessian I u y (mgradient I u y) (mgradient I u y) from rfl,
        mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    have h3 : mvfderiv I ρ x (cov (mgradient I u) x g) = 2 * ‖cov (mgradient I u) x g‖ ^ 2 := by
      rw [hmv_ρ, hessian_symm x hu2 _ g,
        ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient,
        real_inner_self_eq_norm_sq]
    rw [h1, h2, h3]
  -- Differentiate `Δ_p u = ρ ^ ((p - 2) / 2) * (Δ u + (p - 2) * (H_u(∇u, ∇u) / ρ))` along `∇u`.
  let φ_p : ℝ → ℝ := fun t ↦ t ^ ((p - 2) / 2)
  have hφp_d : HasDerivAt φ_p (((p - 2) / 2) * ‖g‖ ^ (p - 4)) (ρ x) := by
    convert Real.hasDerivAt_rpow_const (p := (p - 2) / 2) (Or.inl hgn2.ne') using 1
    rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul hgn.le]; congr 2; norm_num; ring
  have hΔp_ev : pLaplaceBeltrami I p u =ᶠ[𝓝 x]
      fun y ↦ φ_p (ρ y) * (laplaceBeltrami I u y +
        (p - 2) * (hessian I u y (mgradient I u y) (mgradient I u y) / ρ y)) := by
    filter_upwards [] with y
    rw [pLaplaceBeltrami_def]
    simp only [φ_p, ρ, ← Real.rpow_natCast ‖mgradient I u y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 2; norm_num; ring
  have hlap_md : MDifferentiableAt I 𝓘(ℝ) (laplaceBeltrami I u) x :=
    (contMDiffAt_laplaceBeltrami_of_smooth (n := 1) (hu.of_le (by norm_num))).mdifferentiableAt
      one_ne_zero
  have hA_md : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ hessian I u y (mgradient I u y) (mgradient I u y) / ρ y) x :=
    hHuu_md.div hρ_md hgn2.ne'
  have hpow_p4 : ‖g‖ ^ (p - 4) * ‖g‖ ^ 2 = ‖g‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_add hgn]; congr 1; ring
  have hmv_φρ : mvfderiv I (fun y ↦ φ_p (ρ y)) x g = (p - 2) * ‖g‖ ^ (p - 2) * A := by
    have hcomp := mvfderiv_comp_apply_of_differentiableAt hφp_d.differentiableAt hρ_md g
    rw [hφp_d.hasFDerivAt.fderiv] at hcomp
    simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      hmv_ρ_g] at hcomp
    rw [hcomp]; linear_combination (p - 2) * A * hpow_p4
  have hmv_A : mvfderiv I (fun y ↦ hessian I u y (mgradient I u y) (mgradient I u y) / ρ y) x g =
      (1 / 2) * hessian I ρ x g g / ‖g‖ ^ 2 + ‖cov (mgradient I u) x g‖ ^ 2 / ‖g‖ ^ 2 -
        2 * A ^ 2 := by
    have hinv : mvfderiv I (fun y ↦ (ρ y)⁻¹) x g = -((‖g‖ ^ 2) ^ 2)⁻¹ * mvfderiv I ρ x g := by
      simpa only [Function.comp_def, fderiv_inv, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, mul_comm, ρ, show mgradient I u x = g from rfl] using
        mvfderiv_comp_apply_of_differentiableAt (differentiableAt_inv (x := ρ x) hgn2.ne') hρ_md g
    have hρ_inv_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (ρ y)⁻¹) x := hρ_md.inv hgn2.ne'
    rw [show (fun y ↦ hessian I u y (mgradient I u y) (mgradient I u y) / ρ y) =
      fun y ↦ hessian I u y (mgradient I u y) (mgradient I u y) * (ρ y)⁻¹ from
      funext fun y ↦ div_eq_mul_inv _ _,
      mvfderiv_fun_mul hHuu_md hρ_inv_md]
    simp only [add_apply, smul_apply, smul_eq_mul, hinv, hmv_ρ_g]
    have hHgg : hessian I u x g g = ‖g‖ ^ 2 * A := by
      dsimp only [A]; rw [normalizedHessianGrad_def]
      have hgn' : ‖mgradient I u x‖ ≠ 0 := hgn.ne'
      change hessian I u x (mgradient I u x) (mgradient I u x) = _
      field_simp [hgn']; rfl
    have hH_mv : mvfderiv I (fun y ↦ hessian I u y (mgradient I u y) (mgradient I u y)) x g =
        (1 / 2) * hessian I ρ x g g + ‖cov (mgradient I u) x g‖ ^ 2 := by linarith
    have hρx : ρ x = ‖g‖ ^ 2 := rfl
    rw [hHgg, hH_mv, hρx]; field_simp [hgn2.ne']; ring
  have hmv_Δp : mvfderiv I (pLaplaceBeltrami I p u) x g =
      (p - 2) * A * pLaplaceBeltrami I p u x +
        ‖g‖ ^ (p - 2) * (mvfderiv I (laplaceBeltrami I u) x g +
          (p - 2) * ((1 / 2) * hessian I ρ x g g / ‖g‖ ^ 2 +
            ‖cov (mgradient I u) x g‖ ^ 2 / ‖g‖ ^ 2 - 2 * A ^ 2)) := by
    have hφρ_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ φ_p (ρ y)) x :=
      hφp_d.differentiableAt.comp_mdifferentiableAt hρ_md
    have hpA_md : MDifferentiableAt I 𝓘(ℝ)
        (fun y ↦ (p - 2) * (hessian I u y (mgradient I u y) (mgradient I u y) / ρ y)) x :=
      mdifferentiableAt_const.mul hA_md
    have hsum_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ laplaceBeltrami I u y +
        (p - 2) * (hessian I u y (mgradient I u y) (mgradient I u y) / ρ y)) x :=
      hlap_md.add hpA_md
    rw [hΔp_ev.mvfderiv_eq, mvfderiv_fun_mul hφρ_md hsum_md]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [show (fun y ↦ laplaceBeltrami I u y +
        (p - 2) * (hessian I u y (mgradient I u y) (mgradient I u y) / ρ y)) =
      laplaceBeltrami I u +
        fun y ↦ (p - 2) * (hessian I u y (mgradient I u y) (mgradient I u y) / ρ y) from rfl,
      mvfderiv_add hlap_md hpA_md, add_apply,
      show (fun y ↦ (p - 2) * (hessian I u y (mgradient I u y) (mgradient I u y) / ρ y)) =
        (p - 2) • fun y ↦ hessian I u y (mgradient I u y) (mgradient I u y) / ρ y from rfl,
      mvfderiv_const_smul_field, smul_apply, smul_eq_mul, hmv_A, hmv_φρ]
    have hφρ_val : φ_p (ρ x) = ‖g‖ ^ (p - 2) := by
      change (‖g‖ ^ 2) ^ ((p - 2) / 2) = ‖g‖ ^ (p - 2)
      rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul hgn.le]
      congr 1; norm_num; ring
    have hΔp_val : pLaplaceBeltrami I p u x =
        ‖g‖ ^ (p - 2) * (laplaceBeltrami I u x + (p - 2) * A) := by
      rw [pLaplaceBeltrami_def]; rfl
    rw [hφρ_val, hΔp_val]; dsimp only [A]; rw [normalizedHessianGrad_def]; ring
  -- Assemble the `p`-Bochner identity from the local `C³` Bochner formula.
  have hboch := laplaceBeltrami_norm_sq_mgradient_of_contMDiffAt_three hx hu
    (stdOrthonormalBasis ℝ (TangentSpace I x))
  rw [← hessianSqNorm_def, inner_mgradient] at hboch
  rw [linearizedPLaplaceII_def, hpow_fun, laplaceBeltrami_comp_of_contDiffAt hψ_cd2 hρ_cd2,
    hessian_comp hψ_cd2 hρ_cd2, hψ_d1, hψ_d2, hnorm_grad_ρ, hmv_ρ_g, inner_mgradient, hmv_Δp]
  have hpow_2p4 : ‖g‖ ^ (2 * (p - 2)) = (‖g‖ ^ (p - 2)) ^ 2 := by
    rw [sq, ← Real.rpow_add hgn]; congr 1; ring
  have hpow_inv : ‖g‖ ^ (2 - p) * ‖g‖ ^ (p - 2) = 1 := by rw [← Real.rpow_add hgn]; simp
  have hpow_p4_eq : ‖g‖ ^ (p - 4) = ‖g‖ ^ (p - 2) / ‖g‖ ^ 2 := by
    rw [eq_div_iff hgn2.ne']; exact hpow_p4
  rw [hpow_2p4, hpow_p4_eq,
    show ‖g‖ ^ (2 - p) * ((p - 2) * A * pLaplaceBeltrami I p u x +
        ‖g‖ ^ (p - 2) * (mvfderiv I (laplaceBeltrami I u) x g +
          (p - 2) * ((1 / 2) * hessian I ρ x g g / ‖g‖ ^ 2 +
            ‖cov (mgradient I u) x g‖ ^ 2 / ‖g‖ ^ 2 - 2 * A ^ 2)) -
        (p - 2) * A * pLaplaceBeltrami I p u x) =
      mvfderiv I (laplaceBeltrami I u) x g +
        (p - 2) * ((1 / 2) * hessian I ρ x g g / ‖g‖ ^ 2 +
          ‖cov (mgradient I u) x g‖ ^ 2 / ‖g‖ ^ 2 - 2 * A ^ 2) by
      linear_combination (mvfderiv I (laplaceBeltrami I u) x g +
        (p - 2) * ((1 / 2) * hessian I ρ x g g / ‖g‖ ^ 2 +
          ‖cov (mgradient I u) x g‖ ^ 2 / ‖g‖ ^ 2 - 2 * A ^ 2)) * hpow_inv,
    show laplaceBeltrami I ρ x =
      2 * (hessianSqNorm I u x + mvfderiv I (laplaceBeltrami I u) x g + cov.ricciTensor x g g) by
      linarith [hboch]]
  field_simp [hgn2.ne']
  ring

/-- The `1 / p`-normalized form of the pointwise `p`-Bochner identity for `p ≠ 0`. -/
theorem pBochner_identity_div [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : ℝ} (hp : p ≠ 0) {u : M → ℝ} {x : M} (hx : x ∉ I.boundary M)
    (hu : ContMDiffAt I 𝓘(ℝ) 3 u x) (hgrad : mgradient I u x ≠ 0) :
    (1 / p) * linearizedPLaplaceII I p u (fun y ↦ ‖mgradient I u y‖ ^ p) x =
      ‖mgradient I u x‖ ^ (2 * (p - 2)) *
        (‖mgradient I u x‖ ^ (2 - p) *
          (inner ℝ (mgradient I (pLaplaceBeltrami I p u) x) (mgradient I u x) -
            (p - 2) * normalizedHessianGrad I u x * pLaplaceBeltrami I p u x) +
          hessianSqNorm I u x + p * (p - 2) * normalizedHessianGrad I u x ^ 2 +
          (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x)) := by
  rw [pBochner_identity p hx hu hgrad]
  field_simp [hp]

end PBochner

end TauCeti.Manifold
