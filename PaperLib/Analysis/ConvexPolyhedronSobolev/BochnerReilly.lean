module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Pointwise Bochner--Reilly Differential Identity and Rellich Vector Field

This module establishes the pointwise Bochner--Reilly--Grisvard differential identity
$\mathrm{tr}(D\mathcal{B}_u(x)) = (\Delta u(x))^2 - \lVert D(\nabla u)(x) \rVert_{\mathrm{HS}}^2$
for the Bochner--Reilly vector field
$\mathcal{B}_u(x) = \Delta u(x)\,\nabla u(x) - D(\nabla u)(x)\,\nabla u(x)$ of a $C^3$ scalar
function on a finite-dimensional real Hilbert space, proves its boundary normal vanishing on flat
hyperplanes under tangential Dirichlet constancy or Neumann vanishing and its boundary normal
nonnegativity on convex $C^2$ level sets under Dirichlet vanishing, and records the pointwise
divergence and flat-facet normal flux of the Rellich radial multiplier field
$\mathcal{R}_{u, x_0}(x) = \langle x - x_0, \nabla u(x) \rangle \nabla u(x)
- \frac{1}{2}\lVert \nabla u(x) \rVert^2 (x - x_0)$.

## Main declarations

* `TauCeti.bochnerReillyField`, `TauCeti.bochnerReillyField_def`,
  `TauCeti.bochnerReillyField_apply`, `TauCeti.contDiffAt_bochnerReillyField`,
  `TauCeti.contDiffOn_bochnerReillyField`, `TauCeti.contDiff_bochnerReillyField`: the
  Bochner--Reilly vector field $\mathcal{B}_u(x)$ and its $C^1$ regularity for $u \in C^3$.
* `TauCeti.trace_fderiv_bochnerReillyField`: pointwise Bochner--Reilly divergence identity
  $\mathrm{tr}(D\mathcal{B}_u(x)) = (\Delta u(x))^2 - \lVert D(\nabla u)(x) \rVert_{\mathrm{HS}}^2$.
* `TauCeti.inner_bochnerReillyField_eq_zero_of_const_on_hyperplane`,
  `TauCeti.inner_bochnerReillyField_eq_zero_of_normalDeriv_eq_zero_on_hyperplane`,
  `TauCeti.inner_bochnerReillyField_eq_zero_on_hyperplane`: vanishing of
  $\langle \mathcal{B}_u(x), \nu \rangle$ at interior points of flat hyperplane patches under
  constant Dirichlet or zero Neumann boundary conditions.
* `TauCeti.inner_bochnerReillyField_nonneg_of_convexOn_levelSet`: nonnegativity
  $\langle \mathcal{B}_u(x), \nu(x) \rangle \ge 0$ along nondegenerate level sets of convex $C^2$
  defining functions $\psi$ when $u = 0$ on $\{\psi = 0\}$.
* `TauCeti.rellichVectorField`, `TauCeti.rellichVectorField_def`,
  `TauCeti.rellichVectorField_apply`, `TauCeti.contDiff_rellichVectorField`,
  `TauCeti.trace_fderiv_rellichVectorField`,
  `TauCeti.inner_rellichVectorField_eq_on_hyperplane_of_const`: pointwise Rellich multiplier field,
  its divergence $\langle x - x_0, \nabla u(x) \rangle \Delta u(x)
  - \frac{n - 2}{2}\lVert \nabla u(x) \rVert^2$, and its normal flux on flat hyperplanes where $u$
  is locally constant.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

section BochnerReilly

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The **Bochner--Reilly vector field**
`𝓑_u x = Δ u x • ∇ u x - iteratedGradientChain u 1 x (∇ u x)` associated with a scalar function
`u : F → ℝ`. -/
def bochnerReillyField (u : F → ℝ) (x : F) : F :=
  Δ u x • ∇ u x - iteratedGradientChain u 1 x (∇ u x)

/-- Explicit definition of `TauCeti.bochnerReillyField`. -/
theorem bochnerReillyField_def (u : F → ℝ) :
    bochnerReillyField u = fun x => Δ u x • ∇ u x - iteratedGradientChain u 1 x (∇ u x) :=
  rfl

/-- Pointwise evaluation of `TauCeti.bochnerReillyField`. -/
@[simp, grind =]
theorem bochnerReillyField_apply (u : F → ℝ) (x : F) :
    bochnerReillyField u x = Δ u x • ∇ u x - iteratedGradientChain u 1 x (∇ u x) :=
  rfl

/-- Helper: `ContDiffAt ℝ m (∇ u) x` when `u` is `C^{m+1}` at `x`. -/
private lemma contDiffAt_gradient_of_le {u : F → ℝ} {x : F} {m n : ℕ} (hu : ContDiffAt ℝ n u x)
    (hmn : (m : WithTop ℕ∞) + 1 ≤ n) : ContDiffAt ℝ m (∇ u) x := by
  have h0 : ContDiffAt ℝ m (iteratedGradientChain u 0) x :=
    contDiffAt_iteratedGradientChain (m := m) (j := 0) hu (by simpa using hmn)
  rwa [iteratedGradientChain_zero] at h0

/-- Helper: `HasFDerivAt (∇ u) (iteratedGradientChain u 1 x) x` when `u` is `C^2` at `x`. -/
private lemma hasFDerivAt_gradient_iteratedGradientChain {u : F → ℝ} {x : F}
    (hu : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (∇ u) (iteratedGradientChain u 1 x) x := by
  have hd : DifferentiableAt ℝ (∇ u) x :=
    (contDiffAt_gradient_of_le (m := 1) (n := 2) hu (by norm_num)).differentiableAt one_ne_zero
  have heq : iteratedGradientChain u 1 x = fderiv ℝ (∇ u) x := by
    rw [iteratedGradientChain_succ, iteratedGradientChain_zero]
  rw [heq]
  exact hd.hasFDerivAt

/-- Symmetry of the Hessian endomorphism `iteratedGradientChain u 1 x` for `u` twice continuously
differentiable at `x`: `⟪iteratedGradientChain u 1 x v, w⟫ = ⟪v, iteratedGradientChain u 1 x w⟫`. -/
theorem inner_iteratedGradientChain_one_comm {u : F → ℝ} {x : F} (hu : ContDiffAt ℝ 2 u x)
    (v w : F) :
    ⟪iteratedGradientChain u 1 x v, w⟫ = ⟪v, iteratedGradientChain u 1 x w⟫ := by
  have hgrad : gradient u = (toDual ℝ F).symm.toContinuousLinearEquiv ∘ fderiv ℝ u := by
    funext y
    simp only [gradient, Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  have hD : iteratedGradientChain u 1 x =
      (toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ u) x) := by
    rw [iteratedGradientChain_succ, iteratedGradientChain_zero, hgrad,
      ContinuousLinearEquiv.comp_fderiv]
  rw [hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ⟪(toDual ℝ F).symm (fderiv ℝ (fderiv ℝ u) x v), w⟫ =
    ⟪v, (toDual ℝ F).symm (fderiv ℝ (fderiv ℝ u) x w)⟫
  have hcomm : ⟪v, (toDual ℝ F).symm (fderiv ℝ (fderiv ℝ u) x w)⟫ =
      ⟪(toDual ℝ F).symm (fderiv ℝ (fderiv ℝ u) x w), v⟫ := real_inner_comm _ _
  rw [hcomm, toDual_symm_apply, toDual_symm_apply]
  exact (ContDiffAt.isSymmSndFDerivAt hu (by simp)).eq v w

/-- Squared Hilbert--Schmidt norm of any continuous linear endomorphism on `F` equals the double
sum of squared matrix entries in any orthonormal basis `b`. -/
theorem sq_hilbertSchmidtNorm_eq_sum {ι : Type*} [Fintype ι] (T : F →L[ℝ] F)
    (b : OrthonormalBasis ι ℝ F) :
    T.hilbertSchmidtNorm ^ 2 = ∑ i : ι, ∑ j : ι, ⟪b j, T (b i)⟫ ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm b.toHilbertBasis,
    T.hilbertSchmidtEnergy_eq_tsum_tsum b.toHilbertBasis b.toHilbertBasis]
  simp only [tsum_fintype, b.coe_toHilbertBasis, ← ofReal_norm, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h1 : ∀ i : ι, (∑ j : ι, ENNReal.ofReal (⟪b j, T (b i)⟫ ^ 2)) =
      ENNReal.ofReal (∑ j : ι, ⟪b j, T (b i)⟫ ^ 2) :=
    fun _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
  simp_rw [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
  exact ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Trace splitting of a linear endomorphism `T : F →ₗ[ℝ] F` along a unit vector `ν` and an
orthonormal basis of `(ℝ ∙ ν)ᗮ`. -/
private lemma trace_orthogonal_split {ν : F} (hν : ‖ν‖ = 1) (T : F →ₗ[ℝ] F) :
    LinearMap.trace ℝ F T =
      ⟪ν, T ν⟫ + ∑ i : Fin (finrank ℝ (ℝ ∙ ν)ᗮ),
        ⟪(stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F), T (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F)⟫ := by
  set bW := stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ
  let v : Unit ⊕ Fin (finrank ℝ (ℝ ∙ ν)ᗮ) → F
    | Sum.inl () => ν
    | Sum.inr i => (bW i : F)
  have hv_ortho : Orthonormal ℝ v := by
    refine ⟨fun k => ?_, fun k₁ k₂ hne => ?_⟩
    · cases k with
      | inl _ => exact hν
      | inr i => exact bW.orthonormal.1 i
    · cases k₁ with
      | inl u₁ =>
        cases k₂ with
        | inl u₂ => cases u₁; cases u₂; exact absurd rfl hne
        | inr j =>
          rw [real_inner_comm]
          exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (bW j).property
      | inr i =>
        cases k₂ with
        | inl _ => exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (bW i).property
        | inr j => exact bW.orthonormal.2 fun h => hne (congrArg Sum.inr h)
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (hν ▸ one_ne_zero)
  have : Nontrivial F := ⟨⟨ν, 0, hν0⟩⟩
  have : Fact (finrank ℝ F = finrank ℝ F - 1 + 1) := ⟨(Nat.sub_add_cancel finrank_pos).symm⟩
  have hcard : Fintype.card (Unit ⊕ Fin (finrank ℝ (ℝ ∙ ν)ᗮ)) = finrank ℝ F := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      Submodule.finrank_orthogonal_span_singleton (n := finrank ℝ F - 1) hν0, add_comm,
      Nat.sub_add_cancel finrank_pos]
  let b_lin : Basis (Unit ⊕ Fin (finrank ℝ (ℝ ∙ ν)ᗮ)) ℝ F :=
    basisOfLinearIndependentOfCardEqFinrank hv_ortho.linearIndependent hcard
  let bF : OrthonormalBasis (Unit ⊕ Fin (finrank ℝ (ℝ ∙ ν)ᗮ)) ℝ F :=
    b_lin.toOrthonormalBasis (by simpa [b_lin] using hv_ortho)
  have hbF_apply : ∀ k, bF k = v k := by
    intro k
    rw [← bF.coe_toBasis, b_lin.toBasis_toOrthonormalBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [LinearMap.trace_eq_sum_inner T bF, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  simp only [hbF_apply, v]

/-- If `u` is `C^3` at `x`, then `bochnerReillyField u` is `C^1` at `x`. -/
theorem contDiffAt_bochnerReillyField {u : F → ℝ} {x : F} (hu : ContDiffAt ℝ 3 u x) :
    ContDiffAt ℝ 1 (bochnerReillyField u) x := by
  have hgrad1 : ContDiffAt ℝ 1 (∇ u) x :=
    (contDiffAt_gradient_of_le (m := 2) (n := 3) hu (by norm_num)).of_le one_le_two
  have h1 : ContDiffAt ℝ 1 (iteratedGradientChain u 1) x :=
    contDiffAt_iteratedGradientChain (m := 1) (j := 1) hu (by norm_num)
  let b := stdOrthonormalBasis ℝ F
  have hΔ : ContDiffAt ℝ 1 (Δ u) x := by
    have heq : Δ u = fun y => ∑ i, ⟪b i, iteratedGradientChain u 1 y (b i)⟫ := by
      ext y
      rw [laplacian_eq_trace_iteratedGradientChain_one, LinearMap.trace_eq_sum_inner _ b]
      rfl
    rw [heq]
    exact ContDiffAt.sum fun i _ => contDiffAt_const.inner ℝ (h1.clm_apply contDiffAt_const)
  exact (hΔ.smul hgrad1).sub (h1.clm_apply hgrad1)

/-- If `u` is `C^3` on an open set `U`, then `bochnerReillyField u` is `C^1` on `U`. -/
theorem contDiffOn_bochnerReillyField {u : F → ℝ} {U : Set F} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 3 u U) : ContDiffOn ℝ 1 (bochnerReillyField u) U :=
  fun _ hx => (contDiffAt_bochnerReillyField (hu.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt

/-- If `u` is globally `C^3` on `F`, then `bochnerReillyField u` is globally `C^1` on `F`. -/
theorem contDiff_bochnerReillyField {u : F → ℝ} (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 1 (bochnerReillyField u) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_bochnerReillyField hu.contDiffAt

/-- **Pointwise Bochner--Reilly differential identity.** For every scalar function `u` that is
`C^3` at `x ∈ F`, the divergence of `bochnerReillyField u` at `x` equals
`(Δ u x)^2 - ‖iteratedGradientChain u 1 x‖_HS^2`. -/
theorem trace_fderiv_bochnerReillyField {u : F → ℝ} {x : F} (hu : ContDiffAt ℝ 3 u x) :
    LinearMap.trace ℝ F (fderiv ℝ (bochnerReillyField u) x : F →ₗ[ℝ] F) =
      (Δ u x) ^ 2 - (iteratedGradientChain u 1 x).hilbertSchmidtNorm ^ 2 := by
  let b := stdOrthonormalBasis ℝ F
  have h0 : ContDiffAt ℝ 2 (∇ u) x :=
    contDiffAt_gradient_of_le (m := 2) (n := 3) hu (by norm_num)
  have h1 : ContDiffAt ℝ 1 (iteratedGradientChain u 1) x :=
    contDiffAt_iteratedGradientChain (m := 1) (j := 1) hu (by norm_num)
  have hd_grad : HasFDerivAt (∇ u) (iteratedGradientChain u 1 x) x :=
    hasFDerivAt_gradient_iteratedGradientChain (hu.of_le (by norm_num))
  have hd_H : DifferentiableAt ℝ (iteratedGradientChain u 1) x := h1.differentiableAt one_ne_zero
  have hΔ_eq : Δ u = fun y => ∑ k, ⟪b k, iteratedGradientChain u 1 y (b k)⟫ := by
    ext y
    rw [laplacian_eq_trace_iteratedGradientChain_one, LinearMap.trace_eq_sum_inner _ b]
    rfl
  have hd_Δ_sum : HasFDerivAt (Δ u)
      (∑ k, (innerSL ℝ (b k)).comp ((ContinuousLinearMap.apply ℝ F (b k)).comp
        (fderiv ℝ (iteratedGradientChain u 1) x))) x := by
    have hfn : Δ u = ∑ k, ((innerSL ℝ (b k)) ∘ (ContinuousLinearMap.apply ℝ F (b k)) ∘
        iteratedGradientChain u 1) := by
      ext y; rw [hΔ_eq, Finset.sum_apply]; rfl
    rw [hfn]
    exact HasFDerivAt.sum fun k _ => (innerSL ℝ (b k)).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ F (b k)).hasFDerivAt.comp x hd_H.hasFDerivAt)
  have hsymm_D2 : IsSymmSndFDerivAt ℝ (∇ u) x := h0.isSymmSndFDerivAt (by simp)
  have hthird_swap : ∀ i k,
      (fderiv ℝ (iteratedGradientChain u 1) x (b i)) (b k) =
        (fderiv ℝ (iteratedGradientChain u 1) x (b k)) (b i) := by
    intro i k
    have heq : iteratedGradientChain u 1 = fderiv ℝ (∇ u) := by
      rw [iteratedGradientChain_succ, iteratedGradientChain_zero]
    rw [heq]
    exact hsymm_D2.eq (b i) (b k)
  have hB_fderiv : HasFDerivAt (bochnerReillyField u)
      ((Δ u x • iteratedGradientChain u 1 x + (fderiv ℝ (Δ u) x).smulRight (∇ u x)) -
        ((iteratedGradientChain u 1 x).comp (iteratedGradientChain u 1 x) +
          (fderiv ℝ (iteratedGradientChain u 1) x).flip (∇ u x))) x :=
    (hd_Δ_sum.smul hd_grad).sub (hd_H.hasFDerivAt.clm_apply hd_grad) |> fun h => by
      rwa [hd_Δ_sum.fderiv]
  rw [hB_fderiv.fderiv, LinearMap.trace_eq_sum_inner _ b,
    sq_hilbertSchmidtNorm_eq_sum (iteratedGradientChain u 1 x) b]
  have hΔ_fderiv : ∀ v, fderiv ℝ (Δ u) x v =
      ∑ k, ⟪b k, (fderiv ℝ (iteratedGradientChain u 1) x v) (b k)⟫ := by
    intro v
    rw [hd_Δ_sum.fderiv, FunLike.coe_sum, Finset.sum_apply]
    rfl
  have hsum1 : ∑ i, ⟪b i, ((fderiv ℝ (Δ u) x).smulRight (∇ u x)) (b i)⟫ =
      ∑ i, ∑ k, ⟪b i, ∇ u x⟫ * ⟪b k, (fderiv ℝ (iteratedGradientChain u 1) x (b i)) (b k)⟫ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, inner_smul_right, hΔ_fderiv (b i), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hsum2 : ∑ i, ⟪b i, (Δ u x • iteratedGradientChain u 1 x) (b i)⟫ = (Δ u x) ^ 2 := by
    have htr : ∑ i, ⟪b i, iteratedGradientChain u 1 x (b i)⟫ = Δ u x := by
      rw [laplacian_eq_trace_iteratedGradientChain_one, LinearMap.trace_eq_sum_inner _ b]
      rfl
    calc ∑ i, ⟪b i, (Δ u x • iteratedGradientChain u 1 x) (b i)⟫
        = Δ u x * ∑ i, ⟪b i, iteratedGradientChain u 1 x (b i)⟫ := by
            simp [inner_smul_right, Finset.mul_sum]
      _ = (Δ u x) ^ 2 := by rw [htr, sq]
  have hsum3 : ∑ i, ⟪b i, ((fderiv ℝ (iteratedGradientChain u 1) x).flip (∇ u x)) (b i)⟫ =
      ∑ i, ∑ k, ⟪b i, ∇ u x⟫ * ⟪b k, (fderiv ℝ (iteratedGradientChain u 1) x (b i)) (b k)⟫ := by
    calc ∑ i, ⟪b i, ((fderiv ℝ (iteratedGradientChain u 1) x) (b i)) (∇ u x)⟫
        = ∑ k, ⟪b k, ((fderiv ℝ (iteratedGradientChain u 1) x) (b k))
            (∑ i, ⟪b i, ∇ u x⟫ • b i)⟫ := by rw [b.sum_repr']
      _ = ∑ k, ∑ i, ⟪b i, ∇ u x⟫ *
            ⟪b k, ((fderiv ℝ (iteratedGradientChain u 1) x) (b k)) (b i)⟫ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_sum, inner_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, inner_smul_right]
      _ = ∑ i, ∑ k, ⟪b i, ∇ u x⟫ *
            ⟪b k, ((fderiv ℝ (iteratedGradientChain u 1) x) (b i)) (b k)⟫ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hthird_swap k i]
  have hsum4 : ∑ i, ⟪b i, (iteratedGradientChain u 1 x) (iteratedGradientChain u 1 x (b i))⟫ =
      ∑ i, ∑ j, ⟪b j, iteratedGradientChain u 1 x (b i)⟫ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, inner_iteratedGradientChain_one_comm (hu.of_le (by norm_num)),
      ← b.sum_inner_mul_inner (iteratedGradientChain u 1 x (b i))
        (iteratedGradientChain u 1 x (b i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (iteratedGradientChain u 1 x (b i)) (b j), sq]
  have hlin : ∑ i, ⟪b i, (((Δ u x • iteratedGradientChain u 1 x +
      (fderiv ℝ (Δ u) x).smulRight (∇ u x)) -
      ((iteratedGradientChain u 1 x).comp (iteratedGradientChain u 1 x) +
        (fderiv ℝ (iteratedGradientChain u 1) x).flip (∇ u x))) : F →L[ℝ] F) (b i)⟫ =
      ((∑ i, ⟪b i, (Δ u x • iteratedGradientChain u 1 x) (b i)⟫) +
       (∑ i, ⟪b i, ((fderiv ℝ (Δ u) x).smulRight (∇ u x)) (b i)⟫)) -
      ((∑ i, ⟪b i, (iteratedGradientChain u 1 x) (iteratedGradientChain u 1 x (b i))⟫) +
       (∑ i, ⟪b i, ((fderiv ℝ (iteratedGradientChain u 1) x).flip (∇ u x)) (b i)⟫)) := by
    simp only [sub_apply, add_apply, inner_sub_right, inner_add_right, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rfl
  change ∑ i, ⟪b i, (((Δ u x • iteratedGradientChain u 1 x +
      (fderiv ℝ (Δ u) x).smulRight (∇ u x)) -
      ((iteratedGradientChain u 1 x).comp (iteratedGradientChain u 1 x) +
        (fderiv ℝ (iteratedGradientChain u 1) x).flip (∇ u x))) : F →L[ℝ] F) (b i)⟫ = _
  rw [hlin, hsum2, hsum1, hsum4, hsum3]
  ring

/-! ### Flat-hyperplane vanishing and convex level-set nonnegativity -/

/-- If `u` is constant on `U ∩ {z | ⟪z, ν⟫ = c}` around `x ∈ U ∩ {z | ⟪z, ν⟫ = c}` and `u` is
differentiable at `x`, then `∇ u x = ⟪∇ u x, ν⟫ • ν`. -/
theorem gradient_eq_inner_smul_of_const_on_hyperplane {u : F → ℝ} {ν x : F} {c : ℝ} {U : Set F}
    (hν : ‖ν‖ = 1) (hU : IsOpen U) (hxU : x ∈ U) (hxc : ⟪x, ν⟫ = c)
    (hu : DifferentiableAt ℝ u x) (hconst : ∀ z ∈ U ∩ {z : F | ⟪z, ν⟫ = c}, u z = u x) :
    ∇ u x = ⟪∇ u x, ν⟫ • ν := by
  have horth : ∀ w : (ℝ ∙ ν)ᗮ, ⟪∇ u x, (w : F)⟫ = 0 := by
    intro w
    have hcurve : HasDerivAt (fun t : ℝ => u (x + t • (w : F))) ⟪∇ u x, (w : F)⟫ 0 := by
      have hline : HasDerivAt (fun t : ℝ => x + t • (w : F)) (w : F) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w : F)).const_add x
      have hc := HasFDerivAt.comp_hasDerivAt_of_eq 0 hu.hasGradientAt.hasFDerivAt hline (by simp)
      have hval : (toDual ℝ F (∇ u x)) (w : F) = ⟪∇ u x, (w : F)⟫ := rfl
      exact (hc.congr_deriv hval).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hev : (fun t : ℝ => u (x + t • (w : F))) =ᶠ[𝓝 0] fun _ => u x := by
      have hcont : Continuous fun t : ℝ => x + t • (w : F) := by fun_prop
      filter_upwards [hcont.tendsto' 0 x (by simp) (hU.mem_nhds hxU)] with t htU
      have htx : ⟪x + t • (w : F), ν⟫ = c := by
        have hw0 : ⟪(w : F), ν⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property
        simp [inner_add_left, real_inner_smul_left, hxc, hw0]
      exact hconst _ ⟨htU, htx⟩
    exact (hcurve.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 0 (u x))
  have hmem : ∇ u x - ⟪∇ u x, ν⟫ • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  have h0 : ⟪∇ u x, ∇ u x - ⟪∇ u x, ν⟫ • ν⟫ = 0 := horth ⟨∇ u x - ⟪∇ u x, ν⟫ • ν, hmem⟩
  have hw0 : ⟪ν, ∇ u x - ⟪∇ u x, ν⟫ • ν⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 hmem
  have hself : ⟪∇ u x - ⟪∇ u x, ν⟫ • ν, ∇ u x - ⟪∇ u x, ν⟫ • ν⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, h0, hw0, mul_zero, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hself)

/-- **Flat-hyperplane boundary vanishing (Dirichlet constancy case).** If `u` is `C^2` at `x` and
constant on a relatively open neighborhood `U ∩ {z | ⟪z, ν⟫ = c}` of `x` in the hyperplane
`{z | ⟪z, ν⟫ = c}` (`‖ν‖ = 1`), then `⟪bochnerReillyField u x, ν⟫ = 0`. -/
theorem inner_bochnerReillyField_eq_zero_of_const_on_hyperplane {u : F → ℝ} {ν x : F} {c : ℝ}
    {U : Set F} (hν : ‖ν‖ = 1) (hU : IsOpen U) (hxU : x ∈ U) (hxc : ⟪x, ν⟫ = c)
    (hu : ContDiffAt ℝ 2 u x) (hconst : ∀ z ∈ U ∩ {z : F | ⟪z, ν⟫ = c}, u z = u x) :
    ⟪bochnerReillyField u x, ν⟫ = 0 := by
  obtain ⟨U₁, hU₁_nhds, hu_U₁⟩ := hu.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨W, hWU₁, hW_open, hxW⟩ := _root_.mem_nhds_iff.1 hU₁_nhds
  set V : Set F := U ∩ W
  have hV_open : IsOpen V := hU.inter hW_open
  have hxV : x ∈ V := ⟨hxU, hxW⟩
  have hgrad_orth : ∀ y ∈ V ∩ {z : F | ⟪z, ν⟫ = c}, ∀ w : (ℝ ∙ ν)ᗮ, ⟪∇ u y, (w : F)⟫ = 0 := by
    intro y hy w
    have hy_diff : DifferentiableAt ℝ u y :=
      ((hu_U₁.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (Filter.mem_of_superset (hV_open.mem_nhds hy.1) (inter_subset_right.trans hWU₁))
    have hgrad_y := gradient_eq_inner_smul_of_const_on_hyperplane hν hV_open hy.1 hy.2 hy_diff
      fun z hz => (hconst z ⟨hz.1.1, hz.2⟩).trans (hconst y ⟨hy.1.1, hy.2⟩).symm
    have hw0 : ⟪ν, (w : F)⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property
    rw [hgrad_y, real_inner_smul_left, hw0, mul_zero]
  have hH_orth : ∀ w : (ℝ ∙ ν)ᗮ, ⟪iteratedGradientChain u 1 x (w : F), (w : F)⟫ = 0 := by
    intro w
    have hd_grad : HasFDerivAt (∇ u) (iteratedGradientChain u 1 x) x :=
      hasFDerivAt_gradient_iteratedGradientChain hu
    have hline : HasDerivAt (fun t : ℝ => x + t • (w : F)) (w : F) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w : F)).const_add x
    have hcurve : HasDerivAt (fun t : ℝ => ⟪∇ u (x + t • (w : F)), (w : F)⟫)
        ⟪iteratedGradientChain u 1 x (w : F), (w : F)⟫ 0 := by
      have hc := (innerSL ℝ (w : F)).hasFDerivAt.comp_hasDerivAt 0
        (HasFDerivAt.comp_hasDerivAt_of_eq 0 hd_grad hline (by simp))
      refine (hc.congr_deriv (real_inner_comm _ _)).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun t => real_inner_comm _ _
    have hev0 : (fun t : ℝ => ⟪∇ u (x + t • (w : F)), (w : F)⟫) =ᶠ[𝓝 0] fun _ => 0 := by
      have hcont : Continuous fun t : ℝ => x + t • (w : F) := by fun_prop
      filter_upwards [hcont.tendsto' 0 x (by simp) (hV_open.mem_nhds hxV)] with t htV
      have htx : ⟪x + t • (w : F), ν⟫ = c := by
        have hw0 : ⟪(w : F), ν⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property
        simp [inner_add_left, real_inner_smul_left, hxc, hw0]
      exact hgrad_orth _ ⟨htV, htx⟩ w
    exact (hcurve.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const 0 0)
  have hgrad_x : ∇ u x = ⟪∇ u x, ν⟫ • ν :=
    gradient_eq_inner_smul_of_const_on_hyperplane hν hU hxU hxc
      ((hu.of_le one_le_two).differentiableAt one_ne_zero) hconst
  have hΔ_x : Δ u x = ⟪ν, iteratedGradientChain u 1 x ν⟫ := by
    rw [laplacian_eq_trace_iteratedGradientChain_one,
      trace_orthogonal_split hν (iteratedGradientChain u 1 x : F →ₗ[ℝ] F)]
    have hsum0 : ∑ i : Fin (finrank ℝ (ℝ ∙ ν)ᗮ),
        ⟪(stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F),
          (iteratedGradientChain u 1 x : F →ₗ[ℝ] F)
            (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F)⟫ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      change ⟪(stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F),
        iteratedGradientChain u 1 x (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F)⟫ = 0
      rw [real_inner_comm]
      exact hH_orth (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i)
    rw [hsum0, add_zero]
    rfl
  rw [bochnerReillyField_apply, inner_sub_left, real_inner_smul_left, hΔ_x]
  conv_lhs => rhs; rw [hgrad_x, map_smul, real_inner_smul_left]
  rw [real_inner_comm (iteratedGradientChain u 1 x ν) ν]
  ring

/-- **Flat-hyperplane boundary vanishing (Neumann vanishing case).** If `u` is `C^2` at `x` and
`⟪∇ u z, ν⟫ = 0` on a relatively open neighborhood `U ∩ {z | ⟪z, ν⟫ = c}` of `x` in the
hyperplane `{z | ⟪z, ν⟫ = c}`, then `⟪bochnerReillyField u x, ν⟫ = 0`. -/
theorem inner_bochnerReillyField_eq_zero_of_normalDeriv_eq_zero_on_hyperplane {u : F → ℝ}
    {ν x : F} {c : ℝ} {U : Set F} (hU : IsOpen U) (hxU : x ∈ U) (hxc : ⟪x, ν⟫ = c)
    (hu : ContDiffAt ℝ 2 u x) (hneumann : ∀ z ∈ U ∩ {z : F | ⟪z, ν⟫ = c}, ⟪∇ u z, ν⟫ = 0) :
    ⟪bochnerReillyField u x, ν⟫ = 0 := by
  have hgx0 : ⟪∇ u x, ν⟫ = 0 := hneumann x ⟨hxU, hxc⟩
  have hd_grad : HasFDerivAt (∇ u) (iteratedGradientChain u 1 x) x :=
    hasFDerivAt_gradient_iteratedGradientChain hu
  have hline : HasDerivAt (fun t : ℝ => x + t • ∇ u x) (∇ u x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (∇ u x)).const_add x
  have hcurve : HasDerivAt (fun t : ℝ => ⟪∇ u (x + t • ∇ u x), ν⟫)
      ⟪iteratedGradientChain u 1 x (∇ u x), ν⟫ 0 := by
    have hc := (innerSL ℝ ν).hasFDerivAt.comp_hasDerivAt 0
      (HasFDerivAt.comp_hasDerivAt_of_eq 0 hd_grad hline (by simp))
    refine (hc.congr_deriv (real_inner_comm _ _)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t => real_inner_comm _ _
  have hev0 : (fun t : ℝ => ⟪∇ u (x + t • ∇ u x), ν⟫) =ᶠ[𝓝 0] fun _ => 0 := by
    have hcont : Continuous fun t : ℝ => x + t • ∇ u x := by fun_prop
    filter_upwards [hcont.tendsto' 0 x (by simp) (hU.mem_nhds hxU)] with t htU
    have htx : ⟪x + t • ∇ u x, ν⟫ = c := by
      simp [inner_add_left, real_inner_smul_left, hxc, hgx0]
    exact hneumann _ ⟨htU, htx⟩
  have hH0 : ⟪iteratedGradientChain u 1 x (∇ u x), ν⟫ = 0 :=
    (hcurve.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const 0 0)
  rw [bochnerReillyField_apply, inner_sub_left, real_inner_smul_left, hgx0, mul_zero, hH0,
    sub_zero]

/-- Combined flat-hyperplane boundary vanishing under either tangential constancy of `u` or
tangential vanishing of `⟪∇ u, ν⟫`. -/
theorem inner_bochnerReillyField_eq_zero_on_hyperplane {u : F → ℝ} {ν x : F} {c : ℝ} {U : Set F}
    (hν : ‖ν‖ = 1) (hU : IsOpen U) (hxU : x ∈ U) (hxc : ⟪x, ν⟫ = c) (hu : ContDiffAt ℝ 2 u x)
    (hbc : (∀ z ∈ U ∩ {z : F | ⟪z, ν⟫ = c}, u z = u x) ∨
      (∀ z ∈ U ∩ {z : F | ⟪z, ν⟫ = c}, ⟪∇ u z, ν⟫ = 0)) :
    ⟪bochnerReillyField u x, ν⟫ = 0 := by
  rcases hbc with hconst | hneumann
  · exact inner_bochnerReillyField_eq_zero_of_const_on_hyperplane hν hU hxU hxc hu hconst
  · exact inner_bochnerReillyField_eq_zero_of_normalDeriv_eq_zero_on_hyperplane hU hxU hxc hu
      hneumann

/-- Second derivative of `g(x + s • w + τ(s) • ν)` at `s = 0` when `τ 0 = 0`, `τ' 0 = 0`, and
`⟪∇ g x, ν⟫ = 0`. -/
private lemma second_deriv_along_tangent_curve {g : F → ℝ} {x w ν : F} {τ : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hτ0 : τ 0 = 0) (hτ' : HasDerivAt τ 0 0)
    (hτ_smooth : ContDiffAt ℝ 2 τ 0) (hg_orth : ⟪∇ g x, ν⟫ = 0) :
    HasDerivAt (deriv (fun s : ℝ => g (x + s • w + τ s • ν)))
      ⟪iteratedGradientChain g 1 x w, w⟫ 0 := by
  let σ : ℝ → F := fun s => x + s • w + τ s • ν
  have hσ0 : σ 0 = x := by simp [σ, hτ0]
  have hσ_smooth : ContDiffAt ℝ 2 σ 0 :=
    ((contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add
      (hτ_smooth.smul contDiffAt_const))
  have hσ_d1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt σ (w + deriv τ s • ν) s := by
    obtain ⟨Uτ, hUτ_nhds, hτ_on⟩ := hτ_smooth.contDiffOn (m := 2) (by norm_num) (by simp)
    obtain ⟨V, hVU, hV_open, h0V⟩ := _root_.mem_nhds_iff.1 hUτ_nhds
    filter_upwards [hV_open.mem_nhds h0V] with s hsV
    have hdτ : HasDerivAt τ (deriv τ s) s :=
      ((hτ_on.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (Filter.mem_of_superset (hV_open.mem_nhds hsV) hVU) |>.hasDerivAt
    have hd1 : HasDerivAt (fun t : ℝ => x + t • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    exact HasDerivAt.add hd1 (hdτ.smul_const ν)
  obtain ⟨Ug, hUg_nhds, hg_on⟩ := hg.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨Wg, hWgU, hWg_open, hxWg⟩ := _root_.mem_nhds_iff.1 hUg_nhds
  have hev_Wg : ∀ᶠ s in 𝓝 (0 : ℝ), σ s ∈ Wg :=
    hσ_smooth.continuousAt.tendsto (by simpa [hσ0] using hWg_open.mem_nhds hxWg)
  have hderiv_eq : deriv (fun s => g (σ s)) =ᶠ[𝓝 0]
      fun s => ⟪∇ g (σ s), w⟫ + deriv τ s * ⟪∇ g (σ s), ν⟫ := by
    filter_upwards [hσ_d1, hev_Wg] with s hs_σ hs_Wg
    have hdg : DifferentiableAt ℝ g (σ s) :=
      ((hg_on.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (Filter.mem_of_superset (hWg_open.mem_nhds hs_Wg) hWgU)
    have hcomp := hdg.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hs_σ
    change deriv (g ∘ σ) s = _
    rw [hcomp.deriv, toDual_apply_apply, inner_add_right, real_inner_smul_right]
  have hd_grad : HasFDerivAt (∇ g) (iteratedGradientChain g 1 x) x :=
    hasFDerivAt_gradient_iteratedGradientChain hg
  have hσ0_deriv : HasDerivAt σ w 0 := by
    have hd1 : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hsum := HasDerivAt.add hd1 (hτ'.smul_const ν)
    exact (hsum.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hd_grad_σ : HasDerivAt (fun s => ∇ g (σ s)) (iteratedGradientChain g 1 x w) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hd_grad hσ0_deriv hσ0.symm
  have hterm1 : HasDerivAt (fun s => ⟪∇ g (σ s), w⟫) ⟪iteratedGradientChain g 1 x w, w⟫ 0 := by
    have hc := (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt 0 hd_grad_σ
    refine (hc.congr_deriv (real_inner_comm _ _)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun s => real_inner_comm _ _
  have hd_dτ : DifferentiableAt ℝ (deriv τ) 0 := by
    have hτ1 : ContDiffAt ℝ 1 (deriv τ) 0 := hτ_smooth.derivWithin (m := 1) (by norm_num)
    exact hτ1.differentiableAt one_ne_zero
  have hterm2_inner : HasDerivAt (fun s => ⟪∇ g (σ s), ν⟫)
      ⟪iteratedGradientChain g 1 x w, ν⟫ 0 := by
    have hc := (innerSL ℝ ν).hasFDerivAt.comp_hasDerivAt 0 hd_grad_σ
    refine (hc.congr_deriv (real_inner_comm _ _)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun s => real_inner_comm _ _
  have hterm2 : HasDerivAt (fun s => deriv τ s * ⟪∇ g (σ s), ν⟫) 0 0 := by
    have hm := HasDerivAt.mul hd_dτ.hasDerivAt hterm2_inner
    have hd0 : deriv τ 0 = 0 := hτ'.deriv
    have hval : deriv (deriv τ) 0 * ⟪∇ g (σ 0), ν⟫ + deriv τ 0 *
        ⟪iteratedGradientChain g 1 x w, ν⟫ = 0 := by
      rw [hσ0, hg_orth, hd0, mul_zero, zero_mul, add_zero]
    exact hm.congr_deriv hval
  have hsum : HasDerivAt (fun s => ⟪∇ g (σ s), w⟫ + deriv τ s * ⟪∇ g (σ s), ν⟫)
      ⟪iteratedGradientChain g 1 x w, w⟫ 0 :=
    ((HasDerivAt.add hterm1 hterm2).congr_deriv (add_zero _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  exact hsum.congr_of_eventuallyEq hderiv_eq

/-- **Convex level-set boundary nonnegativity.** Let `ψ` be `C^2` and convex on an open
neighborhood `U` of `x ∈ F` with `ψ x = 0` and `∇ ψ x ≠ 0`, and set
`ν := ‖∇ ψ x‖⁻¹ • ∇ ψ x`. For every `u` that is `C^2` on `U` and vanishes on `{z ∈ U | ψ z = 0}`,
`0 ≤ ⟪bochnerReillyField u x, ν⟫`. -/
theorem inner_bochnerReillyField_nonneg_of_convexOn_levelSet {U : Set F} (hU : IsOpen U)
    {ψ u : F → ℝ} {x : F} (hxU : x ∈ U) (hψ : ContDiffOn ℝ 2 ψ U) (hψ_conv : ConvexOn ℝ U ψ)
    (hψ0 : ψ x = 0) (hgψ : ∇ ψ x ≠ 0) (hu : ContDiffOn ℝ 2 u U)
    (hu0 : ∀ z ∈ U, ψ z = 0 → u z = 0) :
    0 ≤ ⟪bochnerReillyField u x, ‖∇ ψ x‖⁻¹ • ∇ ψ x⟫ := by
  set ν : F := ‖∇ ψ x‖⁻¹ • ∇ ψ x
  have hnorm_pos : 0 < ‖∇ ψ x‖ := norm_pos_iff.2 hgψ
  have hν_unit : ‖ν‖ = 1 := by
    simp [ν, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le), hnorm_pos.ne']
  have hψ_at : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt (hU.mem_nhds hxU)
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hU.mem_nhds hxU)
  have hcurve_exists : ∀ w : (ℝ ∙ ν)ᗮ, ∃ τ : ℝ → ℝ,
      τ 0 = 0 ∧ HasDerivAt τ 0 0 ∧ ContDiffAt ℝ 2 τ 0 ∧
      (∀ᶠ s in 𝓝 0, x + s • (w : F) + τ s • ν ∈ U ∧ ψ (x + s • (w : F) + τ s • ν) = 0) := by
    intro w
    let Φ : ℝ × ℝ → F := fun p => x + p.1 • (w : F) + p.2 • ν
    let P : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ψ (Φ p))
    have hΦ_smooth : ContDiff ℝ 2 Φ :=
      ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
        (contDiff_snd.smul contDiff_const))
    have hΦ0 : Φ (0, 0) = x := by simp [Φ]
    have hψ_Φ0 : ContDiffAt ℝ 2 ψ (Φ (0, 0)) := hΦ0.symm ▸ hψ_at
    have hP_smooth : ContDiffAt ℝ 2 P (0, 0) :=
      contDiffAt_fst.prodMk (hψ_Φ0.comp (0, 0) hΦ_smooth.contDiffAt)
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ‖∇ ψ x‖ hnorm_pos.ne'))
    have hψ_strict : HasStrictFDerivAt ψ (toDual ℝ F (∇ ψ x)) x :=
      hψ_at.hasStrictFDerivAt
        ((hψ_at.of_le one_le_two).differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
        two_ne_zero
    have hΦ_strict : HasStrictFDerivAt Φ
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w : F) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν) (0, 0) := by
      have h1_raw := HasStrictFDerivAt.add (hasStrictFDerivAt_const x ((0 : ℝ), (0 : ℝ)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.smul_const (w : F))
      have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => x + p.1 • (w : F))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w : F)) (0, 0) :=
        h1_raw.congr_fderiv (zero_add _)
      have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ => p.2 • ν)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν) (0, 0) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.smul_const ν
      exact HasStrictFDerivAt.add h1 h2
    have hP_strict : HasStrictFDerivAt P (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
      have hψ_Φ0_strict : HasStrictFDerivAt ψ (toDual ℝ F (∇ ψ x)) (Φ (0, 0)) :=
        hΦ0.symm ▸ hψ_strict
      have hcomp := hψ_Φ0_strict.comp (0, 0) hΦ_strict
      have hpair := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk hcomp
      refine hpair.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, toDual_apply_apply, L,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodCongr_apply]
      have hp1 : ContinuousLinearMap.fst ℝ ℝ ℝ p = p.1 := rfl
      have hp2 : ContinuousLinearMap.snd ℝ ℝ ℝ p = p.2 := rfl
      have hL2 : ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ‖∇ ψ x‖ hnorm_pos.ne') p.2 =
          ‖∇ ψ x‖ * p.2 := by
        simp [mul_comm]
      rw [hp1, hp2]
      change ⟪∇ ψ x, p.1 • (w : F) + p.2 • ν⟫ =
        ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ‖∇ ψ x‖ hnorm_pos.ne') p.2
      rw [hL2]
      have hg_eq : ∇ ψ x = ‖∇ ψ x‖ • ν := by simp [ν, smul_smul, hnorm_pos.ne']
      have hw0 : ⟪ν, (w : F)⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property
      have hvv : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν_unit, one_pow]
      conv_lhs => rw [hg_eq]
      rw [inner_add_right, real_inner_smul_left, inner_smul_right, hw0, mul_zero, mul_zero,
        zero_add, real_inner_smul_left, inner_smul_right, hvv]
      ring
    have hP0 : P (0, 0) = (0, 0) := by simp [P, Φ, hψ0]
    let Q := hP_smooth.toOpenPartialHomeomorph P hP_strict.hasFDerivAt two_ne_zero
    have hmem_src : ((0 : ℝ), (0 : ℝ)) ∈ Q.source :=
      hP_smooth.mem_toOpenPartialHomeomorph_source hP_strict.hasFDerivAt two_ne_zero
    have hmem_tgt : ((0 : ℝ), (0 : ℝ)) ∈ Q.target := by
      simpa [hP0] using
        hP_smooth.image_mem_toOpenPartialHomeomorph_target hP_strict.hasFDerivAt two_ne_zero
    have hQ_inv : ContDiffAt ℝ 2 Q.symm (0, 0) := by
      have hloc := hP_smooth.to_localInverse hP_strict.hasFDerivAt two_ne_zero
      rw [hP0] at hloc
      exact hloc
    let ι₀ : ℝ → ℝ × ℝ := fun s => (s, 0)
    have hι₀_smooth : ContDiffAt ℝ 2 ι₀ 0 := contDiffAt_id.prodMk contDiffAt_const
    let τ : ℝ → ℝ := fun s => (Q.symm (ι₀ s)).2
    have hQ_inv' : ContDiffAt ℝ 2 Q.symm (ι₀ 0) := hQ_inv
    have hτ_smooth : ContDiffAt ℝ 2 τ 0 :=
      contDiffAt_snd.comp 0 (hQ_inv'.comp 0 hι₀_smooth)
    have hQ0 : Q.symm (0, 0) = (0, 0) := by
      have := Q.left_inv hmem_src
      simpa [Q, ContDiffAt.toOpenPartialHomeomorph_coe, hP0] using this
    have hτ0 : τ 0 = 0 := by simp [τ, ι₀, hQ0]
    have hev_tgt : ∀ᶠ s in 𝓝 (0 : ℝ), (s, (0 : ℝ)) ∈ Q.target :=
      (continuous_id.prodMk continuous_const).tendsto' 0 (0, 0) (by simp)
        (Q.open_target.mem_nhds hmem_tgt)
    have hev_U : ∀ᶠ s in 𝓝 (0 : ℝ), Φ (Q.symm (s, 0)) ∈ U := by
      have hcont : ContinuousAt (fun s : ℝ => Φ (Q.symm (s, 0))) 0 :=
        hΦ_smooth.continuous.continuousAt.comp
          (hQ_inv'.continuousAt.comp hι₀_smooth.continuousAt)
      exact hcont.tendsto (by simpa [hQ0, hΦ0] using hU.mem_nhds hxU)
    have hev_eq : ∀ᶠ s in 𝓝 (0 : ℝ), x + s • (w : F) + τ s • ν ∈ U ∧
        ψ (x + s • (w : F) + τ s • ν) = 0 := by
      filter_upwards [hev_tgt, hev_U] with s hs_tgt hsU
      have hright : P (Q.symm (s, 0)) = (s, 0) := by
        simpa [Q, ContDiffAt.toOpenPartialHomeomorph_coe] using Q.right_inv hs_tgt
      have h1 : (Q.symm (s, 0)).1 = s := congrArg Prod.fst hright
      have h2 : ψ (Φ (Q.symm (s, 0))) = 0 := congrArg Prod.snd hright
      have hΦ_eq : Φ (Q.symm (s, 0)) = x + s • (w : F) + τ s • ν := by simp [Φ, h1, τ, ι₀]
      exact ⟨hΦ_eq ▸ hsU, hΦ_eq ▸ h2⟩
    have hτ_deriv : HasDerivAt τ 0 0 := by
      have hτ_diff : DifferentiableAt ℝ τ 0 :=
        (hτ_smooth.of_le one_le_two).differentiableAt one_ne_zero
      have hσ_d0 : HasDerivAt (fun s : ℝ => x + s • (w : F) + τ s • ν)
          ((w : F) + deriv τ 0 • ν) 0 := by
        have hd1 : HasDerivAt (fun s : ℝ => x + s • (w : F)) (w : F) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w : F)).const_add x
        exact (HasDerivAt.add hd1 (hτ_diff.hasDerivAt.smul_const ν)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
      have hψ_comp := HasFDerivAt.comp_hasDerivAt_of_eq 0 hψ_strict.hasFDerivAt hσ_d0
        (by simp [hτ0])
      have hev_ψ0 : (ψ ∘ fun s : ℝ => x + s • (w : F) + τ s • ν) =ᶠ[𝓝 0] fun _ => 0 :=
        hev_eq.mono fun s hs => hs.2
      have h0 := (hψ_comp.congr_of_eventuallyEq hev_ψ0.symm).unique (hasDerivAt_const 0 0)
      have hg_eq : ∇ ψ x = ‖∇ ψ x‖ • ν := by simp [ν, smul_smul, hnorm_pos.ne']
      have hw0 : ⟪ν, (w : F)⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property
      have hvv : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν_unit, one_pow]
      have hcalc : (toDual ℝ F (∇ ψ x)) ((w : F) + deriv τ 0 • ν) = ‖∇ ψ x‖ * deriv τ 0 := by
        rw [toDual_apply_apply]
        conv_lhs => rw [hg_eq]
        rw [inner_add_right, real_inner_smul_left, hw0, mul_zero, zero_add,
          real_inner_smul_left, inner_smul_right, hvv]
        ring
      have hdτ0 : deriv τ 0 = 0 :=
        (mul_eq_zero.1 (hcalc.symm.trans h0)).resolve_left hnorm_pos.ne'
      exact hτ_diff.hasDerivAt.congr_deriv hdτ0
    exact ⟨τ, hτ0, hτ_deriv, hτ_smooth, hev_eq⟩
  have hu_orth : ∀ w : (ℝ ∙ ν)ᗮ, ⟪∇ u x, (w : F)⟫ = 0 := by
    intro w
    obtain ⟨τ, hτ0, hτ', -, hev⟩ := hcurve_exists w
    have hσ_deriv : HasDerivAt (fun s : ℝ => x + s • (w : F) + τ s • ν) (w : F) 0 := by
      have hd1 : HasDerivAt (fun s : ℝ => x + s • (w : F)) (w : F) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w : F)).const_add x
      exact ((HasDerivAt.add hd1 (hτ'.smul_const ν)).congr_deriv
        (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hdu : DifferentiableAt ℝ u x := (hu_at.of_le one_le_two).differentiableAt one_ne_zero
    have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0 hdu.hasGradientAt.hasFDerivAt hσ_deriv
      (by simp [hτ0])
    have hev_u0 : (u ∘ fun s : ℝ => x + s • (w : F) + τ s • ν) =ᶠ[𝓝 0] fun _ => 0 :=
      hev.mono fun s hs => hu0 _ hs.1 hs.2
    have h0 := (hcomp.congr_of_eventuallyEq hev_u0.symm).unique (hasDerivAt_const 0 0)
    simpa [toDual_apply_apply] using h0
  have hgrad_u : ∇ u x = ⟪∇ u x, ν⟫ • ν := by
    have hmem : ∇ u x - ⟪∇ u x, ν⟫ • ν ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν_unit]
      ring
    have h0 : ⟪∇ u x, ∇ u x - ⟪∇ u x, ν⟫ • ν⟫ = 0 := hu_orth ⟨∇ u x - ⟪∇ u x, ν⟫ • ν, hmem⟩
    have hw0 : ⟪ν, ∇ u x - ⟪∇ u x, ν⟫ • ν⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 hmem
    have hself : ⟪∇ u x - ⟪∇ u x, ν⟫ • ν, ∇ u x - ⟪∇ u x, ν⟫ • ν⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, h0, hw0, mul_zero, sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 hself)
  -- Set `lam := ‖∇ ψ x‖⁻¹ * ⟪∇ u x, ν⟫` and `g := u - lam • ψ`, with `∇ g x = 0` and `g ∘ σ = 0`.
  set lam : ℝ := ‖∇ ψ x‖⁻¹ * ⟪∇ u x, ν⟫
  set g : F → ℝ := fun z => u z - lam * ψ z
  have hg_at : ContDiffAt ℝ 2 g x := hu_at.sub (contDiffAt_const.mul hψ_at)
  have hgrad_g_x : ∇ g x = 0 := by
    have hdu : DifferentiableAt ℝ u x := (hu_at.of_le one_le_two).differentiableAt one_ne_zero
    have hdψ : DifferentiableAt ℝ ψ x := (hψ_at.of_le one_le_two).differentiableAt one_ne_zero
    have hdg : HasGradientAt g (∇ u x - lam • ∇ ψ x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hf := HasFDerivAt.sub hdu.hasGradientAt.hasFDerivAt
        (hdψ.hasGradientAt.hasFDerivAt.const_smul lam)
      exact (hf.congr_fderiv (by simp only [map_sub, map_smul])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    rw [hdg.gradient, hgrad_u]
    simp only [lam, ν, smul_smul]
    rw [mul_comm ⟪∇ u x, ‖∇ ψ x‖⁻¹ • ∇ ψ x⟫ ‖∇ ψ x‖⁻¹, sub_self]
  have hH_rel : ∀ w : (ℝ ∙ ν)ᗮ,
      ⟪iteratedGradientChain u 1 x (w : F), (w : F)⟫ =
        lam * ⟪iteratedGradientChain ψ 1 x (w : F), (w : F)⟫ := by
    intro w
    obtain ⟨τ, hτ0, hτ', hτ_smooth, hev⟩ := hcurve_exists w
    have h2nd := second_deriv_along_tangent_curve (w := (w : F)) (ν := ν) hg_at hτ0 hτ' hτ_smooth
      (by simp [hgrad_g_x])
    have hev_g0 : (fun s : ℝ => g (x + s • (w : F) + τ s • ν)) =ᶠ[𝓝 0] fun _ => 0 :=
      hev.mono fun s hs => by simp [g, hu0 _ hs.1 hs.2, hs.2]
    have hd_ev0 : deriv (fun s : ℝ => g (x + s • (w : F) + τ s • ν)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hev_g0.deriv] with s hs
      simpa using hs
    have hHg_zero : ⟪iteratedGradientChain g 1 x (w : F), (w : F)⟫ = 0 :=
      (h2nd.congr_of_eventuallyEq hd_ev0.symm).unique (hasDerivAt_const 0 0)
    -- Express `iteratedGradientChain g 1 x` as `H_u x - lam • H_ψ x`.
    have hgrad_g_eq : ∇ g =ᶠ[𝓝 x] fun z => ∇ u z - lam • ∇ ψ z := by
      filter_upwards [hU.mem_nhds hxU] with z hzU
      have hdu_z : DifferentiableAt ℝ u z :=
        ((hu.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hzU)
      have hdψ_z : DifferentiableAt ℝ ψ z :=
        ((hψ.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hzU)
      have hdg_z : HasGradientAt g (∇ u z - lam • ∇ ψ z) z := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hf := HasFDerivAt.sub hdu_z.hasGradientAt.hasFDerivAt
          (hdψ_z.hasGradientAt.hasFDerivAt.const_smul lam)
        exact (hf.congr_fderiv (by simp only [map_sub, map_smul])).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
      exact hdg_z.gradient
    have hd_gu : HasFDerivAt (∇ u) (iteratedGradientChain u 1 x) x :=
      hasFDerivAt_gradient_iteratedGradientChain hu_at
    have hd_gψ : HasFDerivAt (∇ ψ) (iteratedGradientChain ψ 1 x) x :=
      hasFDerivAt_gradient_iteratedGradientChain hψ_at
    have hHg_eq : iteratedGradientChain g 1 x =
        iteratedGradientChain u 1 x - lam • iteratedGradientChain ψ 1 x := by
      have hsub := HasFDerivAt.sub hd_gu (hd_gψ.const_smul lam)
      have hcg : HasFDerivAt (∇ g)
          (iteratedGradientChain u 1 x - lam • iteratedGradientChain ψ 1 x) x :=
        hsub.congr_of_eventuallyEq hgrad_g_eq
      rw [iteratedGradientChain_succ, iteratedGradientChain_zero, hcg.fderiv]
    rw [hHg_eq, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left,
      sub_eq_zero] at hHg_zero
    exact hHg_zero
  have hψ_pos : ∀ v : F, 0 ≤ ⟪iteratedGradientChain ψ 1 x v, v⟫ := by
    have hd_near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ y := by
      filter_upwards [hU.mem_nhds hxU] with y hyU
      exact ((hψ.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hyU)
    have hHψ : HasFDerivAt (∇ ψ) (iteratedGradientChain ψ 1 x) x :=
      hasFDerivAt_gradient_iteratedGradientChain hψ_at
    exact (hψ_conv.isPositive_of_hasFDerivAt_gradient (hU.mem_nhds hxU) hd_near hHψ).2
  have hBu : ⟪bochnerReillyField u x, ν⟫ =
      ⟪∇ u x, ν⟫ * ∑ i : Fin (finrank ℝ (ℝ ∙ ν)ᗮ),
        ⟪iteratedGradientChain u 1 x (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F),
          (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F)⟫ := by
    rw [bochnerReillyField_apply, inner_sub_left, real_inner_smul_left,
      laplacian_eq_trace_iteratedGradientChain_one,
      trace_orthogonal_split hν_unit (iteratedGradientChain u 1 x : F →ₗ[ℝ] F)]
    conv_lhs => rhs; rw [hgrad_u, map_smul, real_inner_smul_left]
    have hsymm : ∀ i : Fin (finrank ℝ (ℝ ∙ ν)ᗮ),
        ⟪(stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F),
          (iteratedGradientChain u 1 x : F →ₗ[ℝ] F) (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F)⟫ =
        ⟪iteratedGradientChain u 1 x (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F),
          (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F)⟫ :=
      fun _ => real_inner_comm _ _
    have hcomm_ν : ⟪ν, (iteratedGradientChain u 1 x : F →ₗ[ℝ] F) ν⟫ =
        ⟪iteratedGradientChain u 1 x ν, ν⟫ := real_inner_comm _ _
    simp only [hsymm, hcomm_ν]
    ring
  rw [hBu]
  have hsum_eq : (∑ i : Fin (finrank ℝ (ℝ ∙ ν)ᗮ),
      ⟪iteratedGradientChain u 1 x (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F),
        (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F)⟫) =
      lam * ∑ i : Fin (finrank ℝ (ℝ ∙ ν)ᗮ),
        ⟪iteratedGradientChain ψ 1 x (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F),
          (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i : F)⟫ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hH_rel (stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ i)
  rw [hsum_eq]
  have hcoeff : ⟪∇ u x, ν⟫ * lam = ‖∇ ψ x‖⁻¹ * ⟪∇ u x, ν⟫ ^ 2 := by
    simp only [lam]; ring
  rw [← mul_assoc, hcoeff]
  refine mul_nonneg (mul_nonneg (inv_nonneg.2 hnorm_pos.le) (sq_nonneg _)) ?_
  exact Finset.sum_nonneg fun i _ => hψ_pos _

/-! ### Pointwise Rellich radial multiplier field -/

/-- The **Rellich radial multiplier vector field**
`ℛ_{u, x₀} x = ⟪x - x₀, ∇ u x⟫ • ∇ u x - (1 / 2 * ‖∇ u x‖ ^ 2) • (x - x₀)` anchored at
`x₀ ∈ F`. -/
def rellichVectorField (u : F → ℝ) (x₀ x : F) : F :=
  ⟪x - x₀, ∇ u x⟫ • ∇ u x - (1 / 2 * ‖∇ u x‖ ^ 2) • (x - x₀)

/-- Explicit definition of `TauCeti.rellichVectorField`. -/
theorem rellichVectorField_def (u : F → ℝ) (x₀ : F) :
    rellichVectorField u x₀ =
      fun x => ⟪x - x₀, ∇ u x⟫ • ∇ u x - (1 / 2 * ‖∇ u x‖ ^ 2) • (x - x₀) :=
  rfl

/-- Pointwise evaluation of `TauCeti.rellichVectorField`. -/
@[simp, grind =]
theorem rellichVectorField_apply (u : F → ℝ) (x₀ x : F) :
    rellichVectorField u x₀ x =
      ⟪x - x₀, ∇ u x⟫ • ∇ u x - (1 / 2 * ‖∇ u x‖ ^ 2) • (x - x₀) :=
  rfl

/-- If `u` is `C^2` on `F`, then `rellichVectorField u x₀` is `C^1` on `F`. -/
theorem contDiff_rellichVectorField {u : F → ℝ} (hu : ContDiff ℝ 2 u) (x₀ : F) :
    ContDiff ℝ 1 (rellichVectorField u x₀) := by
  have hgrad : ContDiff ℝ 1 (∇ u) :=
    contDiff_iff_contDiffAt.2 fun _ =>
      contDiffAt_gradient_of_le (m := 1) (n := 2) hu.contDiffAt (by norm_num)
  have hsub : ContDiff ℝ 1 (fun x : F => x - x₀) := contDiff_id.sub contDiff_const
  have hinner : ContDiff ℝ 1 (fun x : F => ⟪x - x₀, ∇ u x⟫) := hsub.inner ℝ hgrad
  have hnorm_sq : ContDiff ℝ 1 (fun x : F => 1 / 2 * ‖∇ u x‖ ^ 2) := by
    have heq : (fun x : F => 1 / 2 * ‖∇ u x‖ ^ 2) = fun x => 1 / 2 * ⟪∇ u x, ∇ u x⟫ := by
      ext x; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact contDiff_const.mul (hgrad.inner ℝ hgrad)
  exact (hinner.smul hgrad).sub (hnorm_sq.smul hsub)

/-- **Pointwise divergence of the Rellich vector field.** If `u` is `C^2` at `x ∈ F`, then
`tr (D(rellichVectorField u x₀) x) =
⟪x - x₀, ∇ u x⟫ * Δ u x - ((finrank ℝ F - 2) / 2) * ‖∇ u x‖^2`. -/
theorem trace_fderiv_rellichVectorField {u : F → ℝ} {x : F} (hu : ContDiffAt ℝ 2 u x) (x₀ : F) :
    LinearMap.trace ℝ F (fderiv ℝ (rellichVectorField u x₀) x : F →ₗ[ℝ] F) =
      ⟪x - x₀, ∇ u x⟫ * Δ u x - ((finrank ℝ F : ℝ) - 2) / 2 * ‖∇ u x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ F
  have hd_grad : HasFDerivAt (∇ u) (iteratedGradientChain u 1 x) x :=
    hasFDerivAt_gradient_iteratedGradientChain hu
  have hd_sub : HasFDerivAt (fun y : F => y - x₀) (ContinuousLinearMap.id ℝ F) x :=
    (hasFDerivAt_id x).sub_const x₀
  let L_in : F →L[ℝ] ℝ :=
    (toDual ℝ F (∇ u x)).comp (ContinuousLinearMap.id ℝ F) +
      (toDual ℝ F (x - x₀)).comp (iteratedGradientChain u 1 x)
  have hd_in : HasFDerivAt (fun y : F => ⟪y - x₀, ∇ u y⟫) L_in x := by
    have h := HasFDerivAt.inner ℝ hd_sub hd_grad
    refine h.congr_fderiv ?_
    ext v
    simp only [L_in, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      toDual_apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
    rw [real_inner_comm v (∇ u x), add_comm]
  let L_sq : F →L[ℝ] ℝ := (toDual ℝ F (∇ u x)).comp (iteratedGradientChain u 1 x)
  have hd_sq : HasFDerivAt (fun y : F => 1 / 2 * ‖∇ u y‖ ^ 2) L_sq x := by
    have heq : (fun y : F => 1 / 2 * ‖∇ u y‖ ^ 2) = fun y => (1 / 2 : ℝ) * ⟪∇ u y, ∇ u y⟫ := by
      ext y; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    have h := (HasFDerivAt.inner ℝ hd_grad hd_grad).const_mul (1 / 2 : ℝ)
    refine h.congr_fderiv ?_
    ext v
    simp only [L_sq, ContinuousLinearMap.comp_apply, toDual_apply_apply, smul_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, smul_eq_mul]
    rw [real_inner_comm (iteratedGradientChain u 1 x v) (∇ u x)]
    ring
  have hd_R : HasFDerivAt (rellichVectorField u x₀)
      (⟪x - x₀, ∇ u x⟫ • iteratedGradientChain u 1 x + L_in.smulRight (∇ u x) -
        ((1 / 2 * ‖∇ u x‖ ^ 2) • ContinuousLinearMap.id ℝ F + L_sq.smulRight (x - x₀))) x :=
    (hd_in.smul hd_grad).sub (hd_sq.smul hd_sub)
  rw [hd_R.fderiv, LinearMap.trace_eq_sum_inner _ b]
  have h1 : ∑ i, ⟪b i, (⟪x - x₀, ∇ u x⟫ • iteratedGradientChain u 1 x) (b i)⟫ =
      ⟪x - x₀, ∇ u x⟫ * Δ u x := by
    have htr : ∑ i, ⟪b i, iteratedGradientChain u 1 x (b i)⟫ = Δ u x := by
      rw [laplacian_eq_trace_iteratedGradientChain_one, LinearMap.trace_eq_sum_inner _ b]
      rfl
    calc ∑ i, ⟪b i, (⟪x - x₀, ∇ u x⟫ • iteratedGradientChain u 1 x) (b i)⟫
        = ⟪x - x₀, ∇ u x⟫ * ∑ i, ⟪b i, iteratedGradientChain u 1 x (b i)⟫ := by
            simp [smul_apply, inner_smul_right, Finset.mul_sum]
      _ = ⟪x - x₀, ∇ u x⟫ * Δ u x := by rw [htr]
  have h2 : ∑ i, ⟪b i, (L_in.smulRight (∇ u x)) (b i)⟫ =
      ‖∇ u x‖ ^ 2 + ⟪x - x₀, iteratedGradientChain u 1 x (∇ u x)⟫ := by
    have hsplit : ∀ i, ⟪b i, (L_in.smulRight (∇ u x)) (b i)⟫ =
        ⟪∇ u x, b i⟫ * ⟪b i, ∇ u x⟫ +
          ⟪b i, ∇ u x⟫ * ⟪x - x₀, iteratedGradientChain u 1 x (b i)⟫ := by
      intro i
      simp only [ContinuousLinearMap.smulRight_apply, L_in, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, toDual_apply_apply,
        inner_smul_right]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
    · conv_rhs => rw [← b.sum_repr' (∇ u x), map_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, inner_smul_right]
  have h3 : ∑ i, ⟪b i, ((1 / 2 * ‖∇ u x‖ ^ 2) • ContinuousLinearMap.id ℝ F) (b i)⟫ =
      (finrank ℝ F : ℝ) * (1 / 2 * ‖∇ u x‖ ^ 2) := by
    simp [smul_apply, inner_smul_right, b.orthonormal.1]
  have h4 : ∑ i, ⟪b i, (L_sq.smulRight (x - x₀)) (b i)⟫ =
      ⟪x - x₀, iteratedGradientChain u 1 x (∇ u x)⟫ := by
    have hterm : ∀ i, ⟪b i, (L_sq.smulRight (x - x₀)) (b i)⟫ =
        ⟪x - x₀, b i⟫ * ⟪b i, iteratedGradientChain u 1 x (∇ u x)⟫ := by
      intro i
      simp only [ContinuousLinearMap.smulRight_apply, L_sq, ContinuousLinearMap.comp_apply,
        toDual_apply_apply, inner_smul_right]
      have hcomm1 : ⟪∇ u x, iteratedGradientChain u 1 x (b i)⟫ =
          ⟪iteratedGradientChain u 1 x (b i), ∇ u x⟫ := real_inner_comm _ _
      rw [hcomm1, inner_iteratedGradientChain_one_comm hu (b i) (∇ u x),
        real_inner_comm (b i) (x - x₀)]
      ring
    simp_rw [hterm]
    exact b.sum_inner_mul_inner (x - x₀) (iteratedGradientChain u 1 x (∇ u x))
  have hlin : ∑ i, ⟪b i, ((⟪x - x₀, ∇ u x⟫ • iteratedGradientChain u 1 x +
      L_in.smulRight (∇ u x) -
      ((1 / 2 * ‖∇ u x‖ ^ 2) • ContinuousLinearMap.id ℝ F + L_sq.smulRight (x - x₀))) :
        F →L[ℝ] F) (b i)⟫ =
      (∑ i, ⟪b i, (⟪x - x₀, ∇ u x⟫ • iteratedGradientChain u 1 x) (b i)⟫) +
      (∑ i, ⟪b i, (L_in.smulRight (∇ u x)) (b i)⟫) -
      ((∑ i, ⟪b i, ((1 / 2 * ‖∇ u x‖ ^ 2) • ContinuousLinearMap.id ℝ F) (b i)⟫) +
       (∑ i, ⟪b i, (L_sq.smulRight (x - x₀)) (b i)⟫)) := by
    simp only [sub_apply, add_apply, inner_sub_right, inner_add_right, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  change ∑ i, ⟪b i, ((⟪x - x₀, ∇ u x⟫ • iteratedGradientChain u 1 x +
      L_in.smulRight (∇ u x) -
      ((1 / 2 * ‖∇ u x‖ ^ 2) • ContinuousLinearMap.id ℝ F + L_sq.smulRight (x - x₀))) :
        F →L[ℝ] F) (b i)⟫ = _
  rw [hlin, h1, h2, h3, h4]
  ring

/-- On a flat hyperplane `{z | ⟪z, ν⟫ = c}` (`‖ν‖ = 1`), if `u` is differentiable at `x` and
constant on a neighborhood of `x` in the hyperplane, then the normal component of
`rellichVectorField u x₀ x` simplifies to `(1 / 2) * (c - ⟪x₀, ν⟫) * ⟪∇ u x, ν⟫ ^ 2`. -/
theorem inner_rellichVectorField_eq_on_hyperplane_of_const {u : F → ℝ} {ν x x₀ : F} {c : ℝ}
    {U : Set F} (hν : ‖ν‖ = 1) (hU : IsOpen U) (hxU : x ∈ U) (hxc : ⟪x, ν⟫ = c)
    (hu : DifferentiableAt ℝ u x) (hconst : ∀ z ∈ U ∩ {z : F | ⟪z, ν⟫ = c}, u z = u x) :
    ⟪rellichVectorField u x₀ x, ν⟫ = 1 / 2 * (c - ⟪x₀, ν⟫) * ⟪∇ u x, ν⟫ ^ 2 := by
  have hgrad := gradient_eq_inner_smul_of_const_on_hyperplane hν hU hxU hxc hu hconst
  have hnorm_sq : ‖∇ u x‖ ^ 2 = ⟪∇ u x, ν⟫ ^ 2 := by
    conv_lhs => rw [hgrad]
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
  have hx_nu : ⟪x - x₀, ν⟫ = c - ⟪x₀, ν⟫ := by rw [inner_sub_left, hxc]
  have hx_grad : ⟪x - x₀, ∇ u x⟫ = (c - ⟪x₀, ν⟫) * ⟪∇ u x, ν⟫ := by
    conv_lhs => rw [hgrad]
    rw [inner_smul_right, hx_nu, mul_comm]
  rw [rellichVectorField_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    hx_grad, hnorm_sq, hx_nu]
  ring

end BochnerReilly

end TauCeti

end
