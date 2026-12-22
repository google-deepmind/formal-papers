module

public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import PaperLib.Geometry.Riemannian.PLaplaceBochner

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Structural Hessian Inequality and Weighted Bochner Integration by Parts

This module develops the pointwise algebraic and Riemannian Hessian structural inequality
together with the local $C^3$ weighted Bochner formula and integration-by-parts identities on
weighted Riemannian manifolds $(M, g, e^{-h}\,dV_g)$:

1. **Hessian-gradient vector, $\infty$-Laplacian, and $(1,1)$-tensor Hilbert–Schmidt norm**:
   Defines `hessianGrad` ($\nabla^2 f\,\nabla f$), `infinityLaplacian`
   ($\Delta_\infty f = \mathrm{Hess}\,f(\nabla f, \nabla f)$), and `tensorSqNorm`
   ($|T|_{\mathrm{HS}}^2$), proves their `@[simp]`/`_def` APIs, Cauchy–Schwarz bounds, the identity
   $\nabla|\nabla f|^2 = 2\,\nabla^2 f\,\nabla f$, and the exact Hilbert–Schmidt norm identity and
   upper bound for the covariant derivative of $(|\nabla u|^2 + \varepsilon)^a \nabla u$ (for
   $\varepsilon > 0$ as well as $\varepsilon = 0$ where $\nabla u \neq 0$).
2. **Structural Hessian inequality**:
   Proves the sharp symmetric linear map inequality
   $$|A|_{\mathrm{HS}}^2 |\xi|^4 \ge 2|\xi|^2 |A\xi|^2
     + \frac{(|\xi|^2 \mathrm{tr}\,A - \langle A\xi, \xi\rangle)^2}{n - 1}
     - \langle A\xi, \xi\rangle^2$$
   for $n = \dim V \ge 2$ (with equality when $n = 2$) and specializes it to the Riemannian Hessian.
3. **Local $C^3$ weighted Bochner formula and weighted Bochner integration by parts**:
   Extends the pointwise weighted Bochner formula to functions $h \in C^2$ and $u \in C^3$ at an
   interior point, establishes a local weighted divergence theorem for $C^1$ fields supported in an
   open set $U$, and proves the weighted Bochner integration-by-parts identity and its split form
   when $\Delta_h u = |\nabla u|^2 - Q$.

## Main declarations

* `TauCeti.Manifold.hessianGrad`,
  `TauCeti.Manifold.mgradient_norm_sq_mgradient_eq_two_smul_hessianGrad`,
  `TauCeti.Manifold.norm_hessianGrad_sq_le_hessianSqNorm_mul_norm_sq`
* `TauCeti.Manifold.infinityLaplacian`,
  `TauCeti.Manifold.infinityLaplacian_sq_le_hessianSqNorm_mul_norm_pow_four`
* `TauCeti.Manifold.tensorSqNorm`, `TauCeti.Manifold.tensorSqNorm_eq_sum_of_orthonormalBasis`,
  `TauCeti.Manifold.tensorSqNorm_leviCivita_mgradient_eq_hessianSqNorm`,
  `TauCeti.Manifold.leviCivitaConnection_sq_add_rpow_smul_mgradient_apply`,
  `TauCeti.Manifold.tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_eq`,
  `TauCeti.Manifold.tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_le`,
  `TauCeti.Manifold.leviCivitaConnection_rpow_smul_mgradient_apply`,
  `TauCeti.Manifold.tensorSqNorm_leviCivita_rpow_smul_mgradient_eq`,
  `TauCeti.Manifold.tensorSqNorm_leviCivita_rpow_smul_mgradient_le`
* `TauCeti.Manifold.sum_inner_sq_mul_norm_pow_four_ge`,
  `TauCeti.Manifold.sum_inner_sq_mul_norm_pow_four_eq_of_finrank_eq_two`,
  `TauCeti.Manifold.hessianSqNorm_mul_norm_mgradient_pow_four_ge`,
  `TauCeti.Manifold.hessianSqNorm_mul_norm_mgradient_pow_four_eq_of_finrank_eq_two`
* `TauCeti.Manifold.weightedLaplacian_norm_sq_mgradient_of_contMDiffAt_three`,
  `TauCeti.Manifold.integral_weightedDivergence_eq_zero_of_contMDiffOn`,
  `TauCeti.Manifold.integral_hessianSqNorm_mul_weighted_eq`,
  `TauCeti.Manifold.integral_hessianSqNorm_add_bakryEmeryRicci_eq_of_weightedLaplacian_eq_sub`

## References

* Jiayin Liu, Shijin Zhang, Yuan Zhou, *A quantitative second order estimate for (weighted)
  $p$-harmonic functions in manifolds under curvature-dimension condition*, arXiv:2112.07470
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle CovariantDerivative Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti.Manifold

private lemma sum_inner_sq_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (v : V) :
    ∑ i, inner ℝ v (b i) ^ 2 = ‖v‖ ^ 2 := by
  calc
    ∑ i, inner ℝ v (b i) ^ 2
        = ∑ i, inner ℝ v (inner ℝ (b i) v • b i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_right, real_inner_comm (b i) v, sq]
    _ = inner ℝ v (∑ i, inner ℝ (b i) v • b i) := (inner_sum _ _ _).symm
    _ = inner ℝ v v := by rw [b.sum_repr' v]
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

private lemma sum_inner_sq_basis_independent {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (A : V →L[ℝ] V)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ V) (b₂ : OrthonormalBasis ι₂ ℝ V) :
    ∑ i, ∑ j, inner ℝ (A (b₁ i)) (b₁ j) ^ 2 = ∑ i, ∑ j, inner ℝ (A (b₂ i)) (b₂ j) ^ 2 := by
  have h1 := ContinuousLinearMap.hilbertSchmidtInner_eq_sum_sum_inner_mul_inner A A b₁ b₁
  have h2 := ContinuousLinearMap.hilbertSchmidtInner_eq_sum_sum_inner_mul_inner A A b₂ b₂
  simp_rw [← sq] at h1 h2
  exact h1.symm.trans h2

/-! ### 1. Hessian-gradient vector, $\infty$-Laplacian, and $(1,1)$-tensor Hilbert–Schmidt norm -/

section HessianGradAndTensorNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section TensorSqNormBasic

/-- The squared **Hilbert–Schmidt norm**
$|T(x)|_{\mathrm{HS}}^2 = \sum_{i, j} \langle T(x) e_i, e_j\rangle^2$
of a field of $(1, 1)$-tensors $T_x : T_x M \to_{\mathbb{R}} T_x M$. -/
def tensorSqNorm (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, ∑ j, inner ℝ (T x (b i)) (b j) ^ 2

/-- Definitional unfolding of `TauCeti.Manifold.tensorSqNorm`. -/
theorem tensorSqNorm_def (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    tensorSqNorm I T x =
      let b := stdOrthonormalBasis ℝ (TangentSpace I x)
      ∑ i, ∑ j, inner ℝ (T x (b i)) (b j) ^ 2 :=
  rfl

/-- The squared Hilbert–Schmidt norm of a $(1, 1)$-tensor is nonnegative. -/
theorem tensorSqNorm_nonneg (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    0 ≤ tensorSqNorm I T x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Basis independence of `TauCeti.Manifold.tensorSqNorm`: it equals
$\sum_{i, j} \langle T_x b_i, b_j\rangle^2$ for every orthonormal basis $b$ of $T_x M$. -/
theorem tensorSqNorm_eq_sum_of_orthonormalBasis
    (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    tensorSqNorm I T x = ∑ i, ∑ j, inner ℝ (T x (b i)) (b j) ^ 2 :=
  sum_inner_sq_basis_independent (T x).toContinuousLinearMap
    (stdOrthonormalBasis ℝ (TangentSpace I x)) b

variable {I} in
private lemma rpow_smul_mgradient_eq_sq_add_zero_smul [IsManifold I 2 M] (a : ℝ) (u : M → ℝ) :
    (fun z ↦ ‖mgradient I u z‖ ^ (2 * a) • mgradient I u z) =
      fun z ↦ (‖mgradient I u z‖ ^ 2 + 0) ^ a • mgradient I u z := by
  ext z
  rw [add_zero, ← Real.rpow_natCast ‖mgradient I u z‖ 2, ← Real.rpow_mul (norm_nonneg _),
    Nat.cast_ofNat]

end TensorSqNormBasic

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **Hessian-gradient vector**
$(\nabla^2 f\,\nabla f)(x) = \nabla_{\nabla f(x)}\nabla f \in T_x M$,
representing the linear functional $v \mapsto \mathrm{Hess}\,f(x)(\nabla f(x), v)$ with respect to
the Riemannian metric. -/
def hessianGrad (f : M → ℝ) (x : M) : TangentSpace I x :=
  (leviCivitaConnection I M) (mgradient I f) x (mgradient I f x)

/-- Definitional unfolding of `TauCeti.Manifold.hessianGrad`. -/
theorem hessianGrad_def (f : M → ℝ) (x : M) :
    hessianGrad I f x = (leviCivitaConnection I M) (mgradient I f) x (mgradient I f x) :=
  rfl

/-- Metric pairing of the Hessian-gradient vector with any tangent vector:
$\langle \nabla^2 f\,\nabla f, v\rangle = \mathrm{Hess}\,f(\nabla f, v)$. -/
@[simp]
theorem inner_hessianGrad (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    inner ℝ (hessianGrad I f x) v = hessian I f x (mgradient I f x) v := by
  rw [hessianGrad_def, I.hessian_eq_inner_leviCivitaConnection_mgradient]

/-- The Hessian-gradient vector of a constant function vanishes identically. -/
@[simp]
theorem hessianGrad_const (c : ℝ) (x : M) :
    hessianGrad I (fun _ : M ↦ c) x = 0 := by
  simp [hessianGrad_def]

/-- The Hessian-gradient vector of the zero function vanishes identically. -/
@[simp, grind =]
theorem hessianGrad_zero (x : M) :
    hessianGrad I (0 : M → ℝ) x = 0 :=
  hessianGrad_const I 0 x

variable {I} in
/-- For a function $f$ that is $C^2$ at $x$, the gradient of $|\nabla f|^2$ equals twice the
Hessian-gradient vector: $\nabla(|\nabla f|^2)(x) = 2\,\nabla^2 f(x)\,\nabla f(x)$. -/
theorem mgradient_norm_sq_mgradient_eq_two_smul_hessianGrad {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) x = 2 • hessianGrad I f x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hgrad_md : MDiffAt (T% (mgradient I f)) x :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, two_smul, inner_add_left, inner_hessianGrad,
    show (fun y ↦ ‖mgradient I f y‖ ^ 2) = fun y ↦ inner ℝ (mgradient I f y) (mgradient I f y) from
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm]
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E v) hgrad_md hgrad_md
  dsimp only at hmc
  rw [FiberBundle.extend_apply_self, ← real_inner_comm (mgradient I f x),
    ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
    hessian_symm x hf v (mgradient I f x)] at hmc
  linarith

/-- Cauchy–Schwarz bound for the Hessian-gradient vector in terms of the Hilbert–Schmidt Hessian
norm: $|\nabla^2 f\,\nabla f|^2 \le |\mathrm{Hess}\,f|_{\mathrm{HS}}^2\,|\nabla f|^2$. -/
theorem norm_hessianGrad_sq_le_hessianSqNorm_mul_norm_sq (f : M → ℝ) (x : M) :
    ‖hessianGrad I f x‖ ^ 2 ≤ hessianSqNorm I f x * ‖mgradient I f x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let g := mgradient I f x
  let A := leviCivitaConnection I M (mgradient I f) x
  have hAg : hessianGrad I f x = A g := rfl
  have hg_repr : g = ∑ i, inner ℝ (b i) g • b i := (b.sum_repr' g).symm
  have hcoord (j) : inner ℝ (A g) (b j) = ∑ i, inner ℝ (b i) g * hessian I f x (b i) (b j) := by
    conv_lhs => rw [hg_repr, map_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left, I.hessian_eq_inner_leviCivitaConnection_mgradient]
  have hcs (j) : inner ℝ (A g) (b j) ^ 2 ≤
      (∑ i, inner ℝ g (b i) ^ 2) * ∑ i, hessian I f x (b i) (b j) ^ 2 := by
    rw [hcoord j]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ inner ℝ (b i) g)
      (fun i ↦ hessian I f x (b i) (b j))).trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
  calc
    ‖hessianGrad I f x‖ ^ 2 = ∑ j, inner ℝ (A g) (b j) ^ 2 := by
      rw [hAg, sum_inner_sq_norm_sq b (A g)]
    _ ≤ ∑ j, ‖g‖ ^ 2 * ∑ i, hessian I f x (b i) (b j) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa only [sum_inner_sq_norm_sq b g] using hcs j
    _ = ‖g‖ ^ 2 * ∑ j, ∑ i, hessian I f x (b i) (b j) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = hessianSqNorm I f x * ‖g‖ ^ 2 := by
      rw [Finset.sum_comm, ← hessianSqNorm_def, mul_comm]

/-- The **$\infty$-Laplacian** $\Delta_\infty f(x) = \mathrm{Hess}\,f(x)(\nabla f(x), \nabla f(x))$
on a Riemannian manifold. -/
def infinityLaplacian (f : M → ℝ) (x : M) : ℝ :=
  hessian I f x (mgradient I f x) (mgradient I f x)

/-- Definitional unfolding of `TauCeti.Manifold.infinityLaplacian`. -/
theorem infinityLaplacian_def (f : M → ℝ) (x : M) :
    infinityLaplacian I f x = hessian I f x (mgradient I f x) (mgradient I f x) :=
  rfl

/-- Expressing the $\infty$-Laplacian via the Hessian-gradient vector:
$\Delta_\infty f(x) = \langle \nabla^2 f(x)\,\nabla f(x), \nabla f(x)\rangle$. -/
theorem infinityLaplacian_eq_inner_hessianGrad (f : M → ℝ) (x : M) :
    infinityLaplacian I f x = inner ℝ (hessianGrad I f x) (mgradient I f x) := by
  rw [infinityLaplacian_def, inner_hessianGrad]

/-- The $\infty$-Laplacian of a constant function vanishes identically. -/
@[simp]
theorem infinityLaplacian_const (c : ℝ) (x : M) :
    infinityLaplacian I (fun _ : M ↦ c) x = 0 := by
  simp [infinityLaplacian_def]

/-- The $\infty$-Laplacian of the zero function vanishes identically. -/
@[simp, grind =]
theorem infinityLaplacian_zero (x : M) :
    infinityLaplacian I (0 : M → ℝ) x = 0 :=
  infinityLaplacian_const I 0 x

/-- Cauchy–Schwarz bound $|\Delta_\infty f(x)| \le |\nabla^2 f(x)\,\nabla f(x)|\,|\nabla f(x)|$. -/
theorem abs_infinityLaplacian_le_norm_hessianGrad_mul_norm (f : M → ℝ) (x : M) :
    |infinityLaplacian I f x| ≤ ‖hessianGrad I f x‖ * ‖mgradient I f x‖ := by
  rw [infinityLaplacian_eq_inner_hessianGrad]
  exact abs_real_inner_le_norm _ _

/-- Squared Cauchy–Schwarz bound
$(\Delta_\infty f(x))^2 \le |\nabla^2 f(x)\,\nabla f(x)|^2 |\nabla f(x)|^2$. -/
theorem infinityLaplacian_sq_le_norm_hessianGrad_sq_mul_norm_sq (f : M → ℝ) (x : M) :
    infinityLaplacian I f x ^ 2 ≤ ‖hessianGrad I f x‖ ^ 2 * ‖mgradient I f x‖ ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (abs_infinityLaplacian_le_norm_hessianGrad_mul_norm I f x) 2
  simpa [sq_abs, mul_pow] using h

/-- Pointwise bound
$(\Delta_\infty f(x))^2 \le |\mathrm{Hess}\,f(x)|_{\mathrm{HS}}^2\,|\nabla f(x)|^4$. -/
theorem infinityLaplacian_sq_le_hessianSqNorm_mul_norm_pow_four (f : M → ℝ) (x : M) :
    infinityLaplacian I f x ^ 2 ≤ hessianSqNorm I f x * ‖mgradient I f x‖ ^ 4 := by
  calc
    infinityLaplacian I f x ^ 2
        ≤ ‖hessianGrad I f x‖ ^ 2 * ‖mgradient I f x‖ ^ 2 :=
          infinityLaplacian_sq_le_norm_hessianGrad_sq_mul_norm_sq I f x
    _ ≤ (hessianSqNorm I f x * ‖mgradient I f x‖ ^ 2) * ‖mgradient I f x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (norm_hessianGrad_sq_le_hessianSqNorm_mul_norm_sq I f x)
            (sq_nonneg _)
    _ = hessianSqNorm I f x * ‖mgradient I f x‖ ^ 4 := by ring

/-- The squared Hilbert–Schmidt norm of $\nabla(\nabla u)$ equals `hessianSqNorm I u`. -/
theorem tensorSqNorm_leviCivita_mgradient_eq_hessianSqNorm (u : M → ℝ) (x : M) :
    tensorSqNorm I
        (fun y ↦ (leviCivitaConnection I M (mgradient I u) y).toLinearMap) x =
      hessianSqNorm I u x := by
  rw [tensorSqNorm_def, hessianSqNorm_def]
  simp_rw [ContinuousLinearMap.coe_coe, I.hessian_eq_inner_leviCivitaConnection_mgradient]

variable {I} in
private lemma leviCivitaConnection_sq_add_rpow_smul_mgradient_apply_of_pos
    {u : M → ℝ} {x : M} (a ε : ℝ) (hpos : 0 < ‖mgradient I u x‖ ^ 2 + ε)
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) (v : TangentSpace I x) :
    leviCivitaConnection I M (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a • mgradient I u z) x v =
      (‖mgradient I u x‖ ^ 2 + ε) ^ a • leviCivitaConnection I M (mgradient I u) x v +
        (2 * a * (‖mgradient I u x‖ ^ 2 + ε) ^ (a - 1) * inner ℝ (hessianGrad I u x) v) •
          mgradient I u x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hgrad_cd1 : ContMDiffAt I I.tangent 1 (T% (mgradient I u)) x :=
    contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu)
  have hgrad_md : MDiffAt (T% (mgradient I u)) x := hgrad_cd1.mdifferentiableAt one_ne_zero
  have hρ_cd1 : ContMDiffAt I 𝓘(ℝ) 1 (fun z ↦ ‖mgradient I u z‖ ^ 2) x := by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgrad_cd1 hgrad_cd1
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hρ_md : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ ‖mgradient I u z‖ ^ 2) x :=
    hρ_cd1.mdifferentiableAt one_ne_zero
  let ψ : ℝ → ℝ := fun t ↦ (t + ε) ^ a
  have hψ_deriv : HasDerivAt ψ (a * (‖mgradient I u x‖ ^ 2 + ε) ^ (a - 1))
      (‖mgradient I u x‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + ε) 1 (‖mgradient I u x‖ ^ 2) :=
      (hasDerivAt_id _).add_const ε
    simpa only [mul_one, Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := a) (Or.inl hpos.ne')).comp (‖mgradient I u x‖ ^ 2) h1
  have hφ_md : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a) x :=
    hψ_deriv.differentiableAt.comp_mdifferentiableAt (f := fun z ↦ ‖mgradient I u z‖ ^ 2) hρ_md
  have hφ_mv : mvfderiv I (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a) x v =
      2 * a * (‖mgradient I u x‖ ^ 2 + ε) ^ (a - 1) * inner ℝ (hessianGrad I u x) v := by
    have hcomp := mvfderiv_comp_apply_of_differentiableAt
      (g := fun z ↦ ‖mgradient I u z‖ ^ 2) hψ_deriv.differentiableAt hρ_md v
    change mvfderiv I (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a) x v = _ at hcomp
    rw [hcomp, hψ_deriv.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ← inner_mgradient,
      mgradient_norm_sq_mgradient_eq_two_smul_hessianGrad hu, two_smul, inner_add_left]
    ring
  change leviCivitaConnection I M
    ((fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a) • mgradient I u) x v = _
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz_apply hgrad_md hφ_md v]
  change (‖mgradient I u x‖ ^ 2 + ε) ^ a • leviCivitaConnection I M (mgradient I u) x v +
      mvfderiv I (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a) x v • mgradient I u x = _
  rw [hφ_mv]

variable {I} in
private lemma tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_eq_of_pos
    {u : M → ℝ} {x : M} (a ε : ℝ) (hpos : 0 < ‖mgradient I u x‖ ^ 2 + ε)
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    tensorSqNorm I (fun y ↦
        (leviCivitaConnection I M (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a • mgradient I u z)
          y).toLinearMap) x =
      (‖mgradient I u x‖ ^ 2 + ε) ^ (2 * a) *
        (hessianSqNorm I u x +
          4 * a * ‖hessianGrad I u x‖ ^ 2 / (‖mgradient I u x‖ ^ 2 + ε) +
          4 * a ^ 2 * ‖mgradient I u x‖ ^ 2 * ‖hessianGrad I u x‖ ^ 2 /
            (‖mgradient I u x‖ ^ 2 + ε) ^ 2) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set W : ℝ := ‖mgradient I u x‖ ^ 2 + ε
  set g : TangentSpace I x := mgradient I u x
  set hg : TangentSpace I x := hessianGrad I u x
  set T₀ := leviCivitaConnection I M (mgradient I u) x
  have hWne : W ≠ 0 := hpos.ne'
  have hpow2a : (W ^ a) ^ 2 = W ^ (2 * a) := by
    rw [← Real.rpow_natCast (W ^ a) 2, ← Real.rpow_mul hpos.le, Nat.cast_ofNat, mul_comm a 2]
  have hpow_am1 : W ^ a * W ^ (a - 1) = W ^ (2 * a) / W := by
    rw [← Real.rpow_add hpos, eq_div_iff hWne, ← Real.rpow_add_one hWne]
    congr 1
    ring
  have hpow_2am2 : (W ^ (a - 1)) ^ 2 = W ^ (2 * a) / W ^ 2 := by
    rw [← Real.rpow_natCast (W ^ (a - 1)) 2, ← Real.rpow_mul hpos.le,
      eq_div_iff (pow_ne_zero 2 hWne), ← Real.rpow_natCast W 2, ← Real.rpow_add hpos]
    congr 1
    norm_num
    ring
  have hcoord (i j) :
      inner ℝ ((leviCivitaConnection I M
          (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a • mgradient I u z) x) (b i)) (b j) =
        W ^ a * hessian I u x (b i) (b j) +
          2 * a * W ^ (a - 1) * inner ℝ hg (b i) * inner ℝ g (b j) := by
    rw [leviCivitaConnection_sq_add_rpow_smul_mgradient_apply_of_pos a ε hpos hu (b i),
      inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient]
  have hsum_j (i) : ∑ j, hessian I u x (b i) (b j) * inner ℝ g (b j) = inner ℝ hg (b i) := by
    calc
      ∑ j, hessian I u x (b i) (b j) * inner ℝ g (b j)
          = ∑ j, inner ℝ (T₀ (b i)) (b j) * inner ℝ g (b j) := by
            dsimp only [T₀]
            simp_rw [I.hessian_eq_inner_leviCivitaConnection_mgradient]
      _ = ∑ j, inner ℝ (T₀ (b i)) (inner ℝ (b j) g • b j) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [real_inner_smul_right, real_inner_comm (b j) g, mul_comm]
      _ = inner ℝ (T₀ (b i)) (∑ j, inner ℝ (b j) g • b j) := (inner_sum _ _ _).symm
      _ = inner ℝ (T₀ (b i)) g := by rw [b.sum_repr' g]
      _ = hessian I u x (b i) g :=
            (I.hessian_eq_inner_leviCivitaConnection_mgradient u x (b i) g).symm
      _ = hessian I u x g (b i) := hessian_symm x hu (b i) g
      _ = inner ℝ hg (b i) := (inner_hessianGrad I u x (b i)).symm
  have hsq (i j) :
      (W ^ a * hessian I u x (b i) (b j) +
          2 * a * W ^ (a - 1) * inner ℝ hg (b i) * inner ℝ g (b j)) ^ 2 =
        (W ^ a) ^ 2 * hessian I u x (b i) (b j) ^ 2 +
          4 * a * (W ^ a * W ^ (a - 1)) * inner ℝ hg (b i) *
            (hessian I u x (b i) (b j) * inner ℝ g (b j)) +
          4 * a ^ 2 * (W ^ (a - 1)) ^ 2 * (inner ℝ hg (b i) ^ 2 * inner ℝ g (b j) ^ 2) := by
    ring
  rw [tensorSqNorm_def]
  dsimp only
  have hrew :
      (∑ i, ∑ j, inner ℝ
          ((leviCivitaConnection I M (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a • mgradient I u z)
            x).toLinearMap (b i)) (b j) ^ 2) =
        ∑ i, ∑ j,
          ((W ^ a) ^ 2 * hessian I u x (b i) (b j) ^ 2 +
            4 * a * (W ^ a * W ^ (a - 1)) * inner ℝ hg (b i) *
              (hessian I u x (b i) (b j) * inner ℝ g (b j)) +
            4 * a ^ 2 * (W ^ (a - 1)) ^ 2 * (inner ℝ hg (b i) ^ 2 * inner ℝ g (b j) ^ 2)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [ContinuousLinearMap.coe_coe, hcoord i j, hsq i j]
  rw [hrew]
  simp only [Finset.sum_add_distrib]
  have hT1 :
      ∑ i, ∑ j, (W ^ a) ^ 2 * hessian I u x (b i) (b j) ^ 2 =
        W ^ (2 * a) * hessianSqNorm I u x := by
    simp_rw [← Finset.mul_sum]
    rw [← hessianSqNorm_def, hpow2a]
  have hT2 :
      ∑ i, ∑ j, 4 * a * (W ^ a * W ^ (a - 1)) * inner ℝ hg (b i) *
          (hessian I u x (b i) (b j) * inner ℝ g (b j)) =
        W ^ (2 * a) * (4 * a * ‖hg‖ ^ 2 / W) := by
    simp_rw [← Finset.mul_sum, hsum_j, mul_assoc (4 * a * (W ^ a * W ^ (a - 1))), ← sq,
      ← Finset.mul_sum]
    rw [sum_inner_sq_norm_sq b hg, hpow_am1]
    ring
  have hT3 :
      ∑ i, ∑ j, 4 * a ^ 2 * (W ^ (a - 1)) ^ 2 * (inner ℝ hg (b i) ^ 2 * inner ℝ g (b j) ^ 2) =
        W ^ (2 * a) * (4 * a ^ 2 * ‖g‖ ^ 2 * ‖hg‖ ^ 2 / W ^ 2) := by
    simp_rw [← Finset.mul_sum, sum_inner_sq_norm_sq b g, ← Finset.sum_mul,
      sum_inner_sq_norm_sq b hg, hpow_2am2]
    ring
  rw [hT1, hT2, hT3]
  ring

variable {I} in
private lemma tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_le_of_pos
    {u : M → ℝ} {x : M} (a ε : ℝ) (hε : 0 ≤ ε) (hpos : 0 < ‖mgradient I u x‖ ^ 2 + ε)
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    tensorSqNorm I (fun y ↦
        (leviCivitaConnection I M (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a • mgradient I u z)
          y).toLinearMap) x ≤
      (1 + 2 * |a|) ^ 2 * (‖mgradient I u x‖ ^ 2 + ε) ^ (2 * a) * hessianSqNorm I u x := by
  rw [tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_eq_of_pos a ε hpos hu]
  set W : ℝ := ‖mgradient I u x‖ ^ 2 + ε
  set g := mgradient I u x
  set hg := hessianGrad I u x
  have hH_nn : 0 ≤ hessianSqNorm I u x := hessianSqNorm_nonneg I u x
  have hgn_le : ‖g‖ ^ 2 ≤ W := le_add_of_nonneg_right hε
  have hhg : ‖hg‖ ^ 2 ≤ hessianSqNorm I u x * ‖g‖ ^ 2 :=
    norm_hessianGrad_sq_le_hessianSqNorm_mul_norm_sq I u x
  have hterm1 : ‖hg‖ ^ 2 / W ≤ hessianSqNorm I u x := by
    rw [div_le_iff₀ hpos]
    exact hhg.trans (mul_le_mul_of_nonneg_left hgn_le hH_nn)
  have hterm2 : ‖g‖ ^ 2 * ‖hg‖ ^ 2 / W ^ 2 ≤ hessianSqNorm I u x := by
    rw [div_le_iff₀ (pow_pos hpos 2)]
    have h1 : ‖g‖ ^ 2 * ‖hg‖ ^ 2 ≤ hessianSqNorm I u x * (‖g‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ‖g‖]
    have h2 : (‖g‖ ^ 2) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hgn_le 2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hH_nn)
  have hmid :
      hessianSqNorm I u x + 4 * a * ‖hg‖ ^ 2 / W + 4 * a ^ 2 * ‖g‖ ^ 2 * ‖hg‖ ^ 2 / W ^ 2 ≤
        (1 + 2 * |a|) ^ 2 * hessianSqNorm I u x := by
    have h4a : 4 * a * ‖hg‖ ^ 2 / W ≤ 4 * |a| * hessianSqNorm I u x := by
      have ha1 : 4 * a * (‖hg‖ ^ 2 / W) ≤ 4 * |a| * (‖hg‖ ^ 2 / W) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self a]) (div_nonneg (sq_nonneg _) hpos.le)
      have ha2 : 4 * |a| * (‖hg‖ ^ 2 / W) ≤ 4 * |a| * hessianSqNorm I u x :=
        mul_le_mul_of_nonneg_left hterm1 (by positivity)
      linarith [show 4 * a * ‖hg‖ ^ 2 / W = 4 * a * (‖hg‖ ^ 2 / W) by ring]
    have h4a2 : 4 * a ^ 2 * ‖g‖ ^ 2 * ‖hg‖ ^ 2 / W ^ 2 ≤ 4 * |a| ^ 2 * hessianSqNorm I u x := by
      have h' : 4 * a ^ 2 * (‖g‖ ^ 2 * ‖hg‖ ^ 2 / W ^ 2) ≤ 4 * |a| ^ 2 * hessianSqNorm I u x := by
        rw [sq_abs]
        exact mul_le_mul_of_nonneg_left hterm2 (by positivity)
      linarith [show 4 * a ^ 2 * ‖g‖ ^ 2 * ‖hg‖ ^ 2 / W ^ 2 =
        4 * a ^ 2 * (‖g‖ ^ 2 * ‖hg‖ ^ 2 / W ^ 2) by ring]
    linarith [show (1 + 2 * |a|) ^ 2 * hessianSqNorm I u x =
      hessianSqNorm I u x + 4 * |a| * hessianSqNorm I u x + 4 * |a| ^ 2 * hessianSqNorm I u x
      by ring]
  exact (mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg hpos.le _)).trans_eq (by ring)

variable {I} in
/-- Pointwise covariant derivative formula for the regularized power-gradient field
$z \mapsto (|\nabla u(z)|^2 + \varepsilon)^a \nabla u(z)$ with $\varepsilon > 0$ at a $C^2$ point
$x$:
$$\nabla_v\bigl((|\nabla u|^2 + \varepsilon)^a \nabla u\bigr)(x) =
  (|\nabla u(x)|^2 + \varepsilon)^a \nabla_v\nabla u(x) +
  2a(|\nabla u(x)|^2 + \varepsilon)^{a - 1} \langle \nabla^2 u(x)\,\nabla u(x), v\rangle\,
    \nabla u(x).$$ -/
theorem leviCivitaConnection_sq_add_rpow_smul_mgradient_apply
    {u : M → ℝ} {x : M} (a : ℝ) {ε : ℝ} (hε : 0 < ε) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (v : TangentSpace I x) :
    leviCivitaConnection I M (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a • mgradient I u z) x v =
      (‖mgradient I u x‖ ^ 2 + ε) ^ a • leviCivitaConnection I M (mgradient I u) x v +
        (2 * a * (‖mgradient I u x‖ ^ 2 + ε) ^ (a - 1) * inner ℝ (hessianGrad I u x) v) •
          mgradient I u x :=
  leviCivitaConnection_sq_add_rpow_smul_mgradient_apply_of_pos a ε
    (add_pos_of_nonneg_of_pos (sq_nonneg _) hε) hu v

variable {I} in
/-- Exact Hilbert–Schmidt squared norm identity for the covariant derivative of the regularized
power-gradient field $z \mapsto (|\nabla u(z)|^2 + \varepsilon)^a \nabla u(z)$ with
$\varepsilon > 0$ at a $C^2$ point $x$. -/
theorem tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_eq
    {u : M → ℝ} {x : M} (a : ℝ) {ε : ℝ} (hε : 0 < ε) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    tensorSqNorm I (fun y ↦
        (leviCivitaConnection I M (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a • mgradient I u z)
          y).toLinearMap) x =
      (‖mgradient I u x‖ ^ 2 + ε) ^ (2 * a) *
        (hessianSqNorm I u x +
          4 * a * ‖hessianGrad I u x‖ ^ 2 / (‖mgradient I u x‖ ^ 2 + ε) +
          4 * a ^ 2 * ‖mgradient I u x‖ ^ 2 * ‖hessianGrad I u x‖ ^ 2 /
            (‖mgradient I u x‖ ^ 2 + ε) ^ 2) :=
  tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_eq_of_pos a ε
    (add_pos_of_nonneg_of_pos (sq_nonneg _) hε) hu

variable {I} in
/-- Upper bound on the Hilbert–Schmidt squared norm of the covariant derivative of
$z \mapsto (|\nabla u(z)|^2 + \varepsilon)^a \nabla u(z)$ for $\varepsilon > 0$ at a $C^2$ point:
$|\nabla((|\nabla u|^2 + \varepsilon)^a \nabla u)|_{\mathrm{HS}}^2 \le
(1 + 2|a|)^2 (|\nabla u|^2 + \varepsilon)^{2a} |\mathrm{Hess}\,u|_{\mathrm{HS}}^2$. -/
theorem tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_le
    {u : M → ℝ} {x : M} (a : ℝ) {ε : ℝ} (hε : 0 < ε) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    tensorSqNorm I (fun y ↦
        (leviCivitaConnection I M (fun z ↦ (‖mgradient I u z‖ ^ 2 + ε) ^ a • mgradient I u z)
          y).toLinearMap) x ≤
      (1 + 2 * |a|) ^ 2 * (‖mgradient I u x‖ ^ 2 + ε) ^ (2 * a) * hessianSqNorm I u x :=
  tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_le_of_pos a ε hε.le
    (add_pos_of_nonneg_of_pos (sq_nonneg _) hε) hu

variable {I} in
/-- Pointwise covariant derivative formula for $z \mapsto |\nabla u(z)|^{2a} \nabla u(z)$
(the $\varepsilon = 0$ case) at a $C^2$ point $x$ where $\nabla u(x) \neq 0$. -/
theorem leviCivitaConnection_rpow_smul_mgradient_apply
    {u : M → ℝ} {x : M} (a : ℝ) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hgrad : mgradient I u x ≠ 0) (v : TangentSpace I x) :
    leviCivitaConnection I M (fun z ↦ ‖mgradient I u z‖ ^ (2 * a) • mgradient I u z) x v =
      ‖mgradient I u x‖ ^ (2 * a) • leviCivitaConnection I M (mgradient I u) x v +
        (2 * a * ‖mgradient I u x‖ ^ (2 * a - 2) * inner ℝ (hessianGrad I u x) v) •
          mgradient I u x := by
  have hgn : 0 < ‖mgradient I u x‖ := norm_pos_iff.mpr hgrad
  have hgn2 : 0 < ‖mgradient I u x‖ ^ 2 + 0 := by positivity
  rw [rpow_smul_mgradient_eq_sq_add_zero_smul a u,
    leviCivitaConnection_sq_add_rpow_smul_mgradient_apply_of_pos a 0 hgn2 hu v,
    add_zero, ← Real.rpow_natCast ‖mgradient I u x‖ 2, ← Real.rpow_mul hgn.le,
    ← Real.rpow_mul hgn.le, Nat.cast_ofNat,
    show 2 * (a - 1) = 2 * a - 2 by ring]

variable {I} in
/-- Exact Hilbert–Schmidt squared norm identity for the covariant derivative of
$z \mapsto |\nabla u(z)|^{2a} \nabla u(z)$ (the $\varepsilon = 0$ case) at a $C^2$ point $x$
where $\nabla u(x) \neq 0$. -/
theorem tensorSqNorm_leviCivita_rpow_smul_mgradient_eq
    {u : M → ℝ} {x : M} (a : ℝ) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hgrad : mgradient I u x ≠ 0) :
    tensorSqNorm I (fun y ↦
        (leviCivitaConnection I M (fun z ↦ ‖mgradient I u z‖ ^ (2 * a) • mgradient I u z)
          y).toLinearMap) x =
      ‖mgradient I u x‖ ^ (4 * a) *
        (hessianSqNorm I u x +
          4 * a * (a + 1) * ‖hessianGrad I u x‖ ^ 2 / ‖mgradient I u x‖ ^ 2) := by
  have hgn : 0 < ‖mgradient I u x‖ := norm_pos_iff.mpr hgrad
  have hgn2 : 0 < ‖mgradient I u x‖ ^ 2 + 0 := by positivity
  rw [rpow_smul_mgradient_eq_sq_add_zero_smul a u,
    tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_eq_of_pos a 0 hgn2 hu,
    add_zero, ← Real.rpow_natCast ‖mgradient I u x‖ 2, ← Real.rpow_mul hgn.le,
    show ((2 : ℕ) : ℝ) * (2 * a) = 4 * a by norm_num; ring]
  congr 1
  field_simp [hgn.ne']
  ring

variable {I} in
/-- Upper bound on the Hilbert–Schmidt squared norm of the covariant derivative of
$z \mapsto |\nabla u(z)|^{2a} \nabla u(z)$ (the $\varepsilon = 0$ case) at a $C^2$ point $x$
where $\nabla u(x) \neq 0$:
$|\nabla(|\nabla u|^{2a} \nabla u)|_{\mathrm{HS}}^2 \le
(1 + 2|a|)^2 |\nabla u|^{4a} |\mathrm{Hess}\,u|_{\mathrm{HS}}^2$. -/
theorem tensorSqNorm_leviCivita_rpow_smul_mgradient_le
    {u : M → ℝ} {x : M} (a : ℝ) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hgrad : mgradient I u x ≠ 0) :
    tensorSqNorm I (fun y ↦
        (leviCivitaConnection I M (fun z ↦ ‖mgradient I u z‖ ^ (2 * a) • mgradient I u z)
          y).toLinearMap) x ≤
      (1 + 2 * |a|) ^ 2 * ‖mgradient I u x‖ ^ (4 * a) * hessianSqNorm I u x := by
  have hgn : 0 < ‖mgradient I u x‖ := norm_pos_iff.mpr hgrad
  have hgn2 : 0 < ‖mgradient I u x‖ ^ 2 + 0 := by positivity
  rw [rpow_smul_mgradient_eq_sq_add_zero_smul a u]
  have hle := tensorSqNorm_leviCivita_sq_add_rpow_smul_mgradient_le_of_pos a 0 le_rfl hgn2 hu
  rwa [add_zero, ← Real.rpow_natCast ‖mgradient I u x‖ 2, ← Real.rpow_mul hgn.le,
    show ((2 : ℕ) : ℝ) * (2 * a) = 4 * a by norm_num; ring] at hle

end HessianGradAndTensorNorm

/-! ### 2. Symmetric linear map and Riemannian Hessian structural inequality -/

section StructuralInequality

private lemma exists_orthonormalBasis_mem_of_norm_eq_one {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ν : V) (hν : ‖ν‖ = 1) :
    ∃ (uFin : Finset V) (b : OrthonormalBasis uFin ℝ V) (i₀ : uFin), b i₀ = ν := by
  classical
  have horth : Orthonormal ℝ ((↑) : ({ν} : Set V) → V) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨c, hc⟩
    simp only [Set.mem_singleton_iff] at ha hc
    subst ha hc
    simp [hν]
  obtain ⟨uFin, b, hsub, hb⟩ := horth.exists_orthonormalBasis_extension
  exact ⟨uFin, b, ⟨ν, hsub (Set.mem_singleton ν)⟩, by simpa using congrFun hb ⟨ν, hsub rfl⟩⟩

private lemma sum_inner_sq_unit_decomp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A : V →L[ℝ] V}
    (hA : A.toLinearMap.IsSymmetric) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (ν : V) (he0 : e i₀ = ν) :
    ∑ i, ∑ j, inner ℝ (A (e i)) (e j) ^ 2 =
      2 * ‖A ν‖ ^ 2 - inner ℝ (A ν) ν ^ 2 +
        ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀,
          inner ℝ (A (e i)) (e j) ^ 2 := by
  set rest : Finset ι := Finset.univ.erase i₀
  have hsplit_i (F : ι → ℝ) : ∑ i, F i = F i₀ + ∑ i ∈ rest, F i :=
    (Finset.add_sum_erase Finset.univ F (Finset.mem_univ i₀)).symm
  have hnorm_Anu : ‖A ν‖ ^ 2 = inner ℝ (A ν) ν ^ 2 + ∑ j ∈ rest, inner ℝ (A ν) (e j) ^ 2 := by
    rw [← sum_inner_sq_norm_sq e (A ν), hsplit_i (fun j ↦ inner ℝ (A ν) (e j) ^ 2), he0]
  have hsym (i : ι) : inner ℝ (A (e i)) ν = inner ℝ (A ν) (e i) := by
    simpa only [ContinuousLinearMap.coe_coe, real_inner_comm (e i) (A ν)] using hA (e i) ν
  rw [hsplit_i (fun i ↦ ∑ j, inner ℝ (A (e i)) (e j) ^ 2)]
  simp_rw [hsplit_i (fun j ↦ inner ℝ (A (e _)) (e j) ^ 2), Finset.sum_add_distrib, he0, hsym]
  linarith

/-- **Structural inequality for symmetric linear maps** on a finite-dimensional real inner product
space of dimension $n \ge 2$: for every symmetric $A : V \to_L V$, orthonormal basis $b$, and
$\xi \in V$,
$$|A|_{\mathrm{HS}}^2 |\xi|^4 \ge 2|\xi|^2 |A\xi|^2
  + \frac{(|\xi|^2 \mathrm{tr}\,A - \langle A\xi, \xi\rangle)^2}{n - 1}
  - \langle A\xi, \xi\rangle^2.$$ -/
theorem sum_inner_sq_mul_norm_pow_four_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : 2 ≤ Module.finrank ℝ V)
    (A : V →L[ℝ] V) (hA : A.toLinearMap.IsSymmetric)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (ξ : V) :
    (∑ i, ∑ j, inner ℝ (A (b i)) (b j) ^ 2) * ‖ξ‖ ^ 4 ≥
      2 * ‖ξ‖ ^ 2 * ‖A ξ‖ ^ 2 +
        (‖ξ‖ ^ 2 * LinearMap.trace ℝ V A.toLinearMap - inner ℝ (A ξ) ξ) ^ 2 /
          ((Module.finrank ℝ V : ℝ) - 1) -
        (inner ℝ (A ξ) ξ) ^ 2 := by
  classical
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp
  · have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    set ν : V := ‖ξ‖⁻¹ • ξ
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξn), inv_mul_cancel₀ hξn.ne']
    have hξ_eq : ξ = ‖ξ‖ • ν := by
      simp [ν, smul_smul, mul_inv_cancel₀ hξn.ne']
    obtain ⟨uFin, e, i₀, he0⟩ := exists_orthonormalBasis_mem_of_norm_eq_one ν hν_norm
    set rest : Finset uFin := Finset.univ.erase i₀
    have hcard : rest.card + 1 = Module.finrank ℝ V := by
      have htot : Fintype.card uFin = Module.finrank ℝ V :=
        (Module.finrank_eq_card_basis e.toBasis).symm
      simpa only [rest, Finset.card_univ, htot] using Finset.card_erase_add_one (Finset.mem_univ i₀)
    have hrest_pos : 0 < (rest.card : ℝ) := by
      have : 1 ≤ rest.card := by omega
      exact_mod_cast this
    have hrest_eq : (rest.card : ℝ) = (Module.finrank ℝ V : ℝ) - 1 := by
      have : (rest.card : ℝ) + 1 = (Module.finrank ℝ V : ℝ) := by exact_mod_cast hcard
      linarith
    have htr : LinearMap.trace ℝ V A.toLinearMap - inner ℝ (A ν) ν =
        ∑ i ∈ rest, inner ℝ (A (e i)) (e i) := by
      rw [LinearMap.trace_eq_sum_inner A.toLinearMap e,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), he0, ContinuousLinearMap.coe_coe,
        real_inner_comm ν (A ν)]
      simp_rw [real_inner_comm (e _)]
      ring
    have hdiag :
        (∑ i ∈ rest, inner ℝ (A (e i)) (e i)) ^ 2 / ((Module.finrank ℝ V : ℝ) - 1) ≤
          ∑ i ∈ rest, ∑ j ∈ rest, inner ℝ (A (e i)) (e j) ^ 2 := by
      rw [← hrest_eq, div_le_iff₀ hrest_pos, mul_comm]
      refine (sq_sum_le_card_mul_sum_sq (s := rest)
        (f := fun i : uFin ↦ inner ℝ (A (e i)) (e i))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hrest_pos.le
      exact Finset.sum_le_sum fun i hi ↦
        Finset.single_le_sum (f := fun j ↦ inner ℝ (A (e i)) (e j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hi
    have hunit :
        2 * ‖A ν‖ ^ 2 +
            (LinearMap.trace ℝ V A.toLinearMap - inner ℝ (A ν) ν) ^ 2 /
              ((Module.finrank ℝ V : ℝ) - 1) -
            (inner ℝ (A ν) ν) ^ 2 ≤
          ∑ i, ∑ j, inner ℝ (A (b i)) (b j) ^ 2 := by
      rw [sum_inner_sq_basis_independent A b e, sum_inner_sq_unit_decomp hA e i₀ ν he0, htr]
      have hdiag' :
          (∑ i ∈ rest, inner ℝ (A (e i)) (e i)) ^ 2 / ((Module.finrank ℝ V : ℝ) - 1) ≤
            ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀,
              inner ℝ (A (e i)) (e j) ^ 2 :=
        hdiag
      linarith
    have hscale := mul_le_mul_of_nonneg_right hunit (pow_nonneg hξn.le 4)
    have hAξ : A ξ = ‖ξ‖ • A ν := by conv_lhs => rw [hξ_eq, map_smul]
    have hnormA : ‖A ξ‖ ^ 2 = ‖ξ‖ ^ 2 * ‖A ν‖ ^ 2 := by
      rw [hAξ, norm_smul, Real.norm_eq_abs, abs_of_pos hξn]; ring
    have hinnerA : inner ℝ (A ξ) ξ = ‖ξ‖ ^ 2 * inner ℝ (A ν) ν := by
      conv_lhs => rw [hξ_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    refine le_trans ?_ hscale
    rw [hnormA, hinnerA]
    apply le_of_eq
    have hdim1 : ((Module.finrank ℝ V : ℝ) - 1) ≠ 0 := by
      rw [← hrest_eq]
      exact hrest_pos.ne'
    field_simp [hdim1]

/-- Equality case of `TauCeti.Manifold.sum_inner_sq_mul_norm_pow_four_ge` when
$\dim V = 2$:
$$|A|_{\mathrm{HS}}^2 |\xi|^4 = 2|\xi|^2 |A\xi|^2
  + (|\xi|^2 \mathrm{tr}\,A - \langle A\xi, \xi\rangle)^2
  - \langle A\xi, \xi\rangle^2.$$ -/
theorem sum_inner_sq_mul_norm_pow_four_eq_of_finrank_eq_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (A : V →L[ℝ] V) (hA : A.toLinearMap.IsSymmetric)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (ξ : V) :
    (∑ i, ∑ j, inner ℝ (A (b i)) (b j) ^ 2) * ‖ξ‖ ^ 4 =
      2 * ‖ξ‖ ^ 2 * ‖A ξ‖ ^ 2 +
        (‖ξ‖ ^ 2 * LinearMap.trace ℝ V A.toLinearMap - inner ℝ (A ξ) ξ) ^ 2 /
          ((Module.finrank ℝ V : ℝ) - 1) -
        (inner ℝ (A ξ) ξ) ^ 2 := by
  classical
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp
  · have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    set ν : V := ‖ξ‖⁻¹ • ξ
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξn), inv_mul_cancel₀ hξn.ne']
    have hξ_eq : ξ = ‖ξ‖ • ν := by
      simp [ν, smul_smul, mul_inv_cancel₀ hξn.ne']
    obtain ⟨uFin, e, i₀, he0⟩ := exists_orthonormalBasis_mem_of_norm_eq_one ν hν_norm
    set rest : Finset uFin := Finset.univ.erase i₀
    have hcard : rest.card = 1 := by
      have htot : Fintype.card uFin = 2 := by
        rw [← Module.finrank_eq_card_basis e.toBasis, hdim]
      have hc := Finset.card_erase_add_one (Finset.mem_univ i₀)
      rw [Finset.card_univ, htot] at hc
      change rest.card + 1 = 2 at hc
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
    have htr : LinearMap.trace ℝ V A.toLinearMap - inner ℝ (A ν) ν =
        inner ℝ (A (e j₀)) (e j₀) := by
      have hj₀' : Finset.univ.erase i₀ = {j₀} := hj₀
      rw [LinearMap.trace_eq_sum_inner A.toLinearMap e,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), he0, ContinuousLinearMap.coe_coe,
        hj₀', Finset.sum_singleton, real_inner_comm ν, real_inner_comm (e j₀)]
      ring
    have hunit :
        (∑ i, ∑ j, inner ℝ (A (b i)) (b j) ^ 2) =
          2 * ‖A ν‖ ^ 2 +
            (LinearMap.trace ℝ V A.toLinearMap - inner ℝ (A ν) ν) ^ 2 /
              ((Module.finrank ℝ V : ℝ) - 1) -
            (inner ℝ (A ν) ν) ^ 2 := by
      rw [sum_inner_sq_basis_independent A b e, sum_inner_sq_unit_decomp hA e i₀ ν he0, htr]
      change 2 * ‖A ν‖ ^ 2 - inner ℝ (A ν) ν ^ 2 +
          ∑ i ∈ rest, ∑ j ∈ rest, inner ℝ (A (e i)) (e j) ^ 2 = _
      rw [hj₀, Finset.sum_singleton, Finset.sum_singleton, hdim]
      norm_num
      ring
    have hAξ : A ξ = ‖ξ‖ • A ν := by conv_lhs => rw [hξ_eq, map_smul]
    have hnormA : ‖A ξ‖ ^ 2 = ‖ξ‖ ^ 2 * ‖A ν‖ ^ 2 := by
      rw [hAξ, norm_smul, Real.norm_eq_abs, abs_of_pos hξn]; ring
    have hinnerA : inner ℝ (A ξ) ξ = ‖ξ‖ ^ 2 * inner ℝ (A ν) ν := by
      conv_lhs => rw [hξ_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hunit, hnormA, hinnerA, hdim]
    norm_num
    ring

section RiemannianStructural

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma leviCivita_mgradient_isSymmetric {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    (leviCivitaConnection I M (mgradient I f) x).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (leviCivitaConnection I M (mgradient I f) x u) v =
    inner ℝ u (leviCivitaConnection I M (mgradient I f) x v)
  rw [← I.hessian_eq_inner_leviCivitaConnection_mgradient, hessian_symm x hf u v,
    I.hessian_eq_inner_leviCivitaConnection_mgradient, real_inner_comm]

/-- **Riemannian Hessian structural inequality**: on a manifold of dimension $n \ge 2$, for any
function $f$ that is $C^2$ at $x$,
$$|\mathrm{Hess}\,f|_{\mathrm{HS}}^2 |\nabla f|^4 \ge
  2 |\nabla f|^2 |\nabla^2 f\,\nabla f|^2
  + \frac{(|\nabla f|^2 \Delta f - \Delta_\infty f)^2}{n - 1}
  - (\Delta_\infty f)^2.$$ -/
theorem hessianSqNorm_mul_norm_mgradient_pow_four_ge (hdim : 2 ≤ Module.finrank ℝ E)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    hessianSqNorm I f x * ‖mgradient I f x‖ ^ 4 ≥
      2 * ‖mgradient I f x‖ ^ 2 * ‖hessianGrad I f x‖ ^ 2 +
        (‖mgradient I f x‖ ^ 2 * laplaceBeltrami I f x - infinityLaplacian I f x) ^ 2 /
          ((Module.finrank ℝ E : ℝ) - 1) -
        infinityLaplacian I f x ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let A := leviCivitaConnection I M (mgradient I f) x
  have h := sum_inner_sq_mul_norm_pow_four_ge (V := TangentSpace I x) hdim A
    (leviCivita_mgradient_isSymmetric hf) b (mgradient I f x)
  rw [hessianSqNorm_def, laplaceBeltrami_def, divergence_def,
    infinityLaplacian_eq_inner_hessianGrad, hessianGrad_def]
  simp_rw [I.hessian_eq_inner_leviCivitaConnection_mgradient]
  exact h

/-- **Two-dimensional Riemannian Hessian structural identity**: when $\dim M = 2$ and $f$ is $C^2$
at $x$, equality holds in `TauCeti.Manifold.hessianSqNorm_mul_norm_mgradient_pow_four_ge`. -/
theorem hessianSqNorm_mul_norm_mgradient_pow_four_eq_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    hessianSqNorm I f x * ‖mgradient I f x‖ ^ 4 =
      2 * ‖mgradient I f x‖ ^ 2 * ‖hessianGrad I f x‖ ^ 2 +
        (‖mgradient I f x‖ ^ 2 * laplaceBeltrami I f x - infinityLaplacian I f x) ^ 2 /
          ((Module.finrank ℝ E : ℝ) - 1) -
        infinityLaplacian I f x ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let A := leviCivitaConnection I M (mgradient I f) x
  have h := sum_inner_sq_mul_norm_pow_four_eq_of_finrank_eq_two (V := TangentSpace I x) hdim A
    (leviCivita_mgradient_isSymmetric hf) b (mgradient I f x)
  rw [hessianSqNorm_def, laplaceBeltrami_def, divergence_def,
    infinityLaplacian_eq_inner_hessianGrad, hessianGrad_def]
  simp_rw [I.hessian_eq_inner_leviCivitaConnection_mgradient]
  exact h

end RiemannianStructural

end StructuralInequality

/-! ### 3. Local $C^3$ weighted Bochner formula and integration-by-parts identities -/

section LocalWeightedBochnerAndIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma contMDiffAt_divergence_local [IsManifold I ∞ M]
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
    rw [← eh.contMDiffOn_section_iff hUeb (by simp [eh])]
    exact hA.mono inter_subset_left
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

private lemma contMDiffAt_laplaceBeltrami_local [IsManifold I ∞ M]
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
  exact contMDiffAt_divergence_local (n := n) hgrad

private lemma contMDiffAt_inner_mgradient_local [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) ((n : ℕ∞ω) + 1) f x)
    (hg : ContMDiffAt I 𝓘(ℝ) ((n : ℕ∞ω) + 1) g x) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ inner ℝ (mgradient I f y) (mgradient I g y)) x := by
  let _ : IsManifold I ((n : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
    (contMDiffAt_mgradient hf) (contMDiffAt_mgradient hg)

/-- **Local $C^3$ weighted Bochner formula** at an interior point: if $x \notin \partial M$,
$h$ is $C^2$ at $x$, and $u$ is $C^3$ at $x$, then
$$\frac{1}{2}\Delta_h|\nabla u|^2(x) = |\mathrm{Hess}\,u(x)|_{\mathrm{HS}}^2
  + \langle \nabla u(x), \nabla(\Delta_h u)(x)\rangle
  + \mathrm{Ric}_h(x)(\nabla u(x), \nabla u(x)).$$ -/
theorem weightedLaplacian_norm_sq_mgradient_of_contMDiffAt_three [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {h u : M → ℝ} {x : M} (hx : x ∉ I.boundary M)
    (hh : ContMDiffAt I 𝓘(ℝ) 2 h x) (hu : ContMDiffAt I 𝓘(ℝ) 3 u x) :
    (1 / 2 : ℝ) * weightedLaplacian I h (fun y ↦ ‖mgradient I u y‖ ^ 2) x =
      hessianSqNorm I u x +
        inner ℝ (mgradient I u x) (mgradient I (weightedLaplacian I h u) x) +
        bakryEmeryRicci I h x (mgradient I u x) (mgradient I u x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hu2 : ContMDiffAt I 𝓘(ℝ) 2 u x := hu.of_le (by norm_num)
  have hH_cd1 : ContMDiffAt I I.tangent 1 (T% (mgradient I h)) x :=
    contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hh)
  have hU_cd1 : ContMDiffAt I I.tangent 1 (T% (mgradient I u)) x :=
    contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu2)
  have hHd : MDiffAt (T% (mgradient I h)) x := hH_cd1.mdifferentiableAt one_ne_zero
  have hUd : MDiffAt (T% (mgradient I u)) x := hU_cd1.mdifferentiableAt one_ne_zero
  have hdHU : mvfderiv I (fun y ↦ inner ℝ (mgradient I h y) (mgradient I u y)) x
      (mgradient I u x) =
      hessian I h x (mgradient I u x) (mgradient I u x) +
        hessian I u x (mgradient I u x) (mgradient I h x) := by
    have hmc := hcov.mvfderiv_inner_eq (mgradient I u) hHd hUd
    simpa only [I.hessian_eq_inner_leviCivitaConnection_mgradient,
      real_inner_comm (mgradient I h x)] using hmc
  have hdUU : mvfderiv I (fun y ↦ ‖mgradient I u y‖ ^ 2) x (mgradient I h x) =
      2 * hessian I u x (mgradient I u x) (mgradient I h x) := by
    have hfun : (fun y ↦ ‖mgradient I u y‖ ^ 2) =
        fun y ↦ inner ℝ (mgradient I u y) (mgradient I u y) :=
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    have hmc := hcov.mvfderiv_inner_eq (mgradient I h) hUd hUd
    rw [hfun, hmc]
    dsimp only
    rw [real_inner_comm _ (mgradient I u x), ← two_mul,
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient, hessian_symm x hu2]
  have hu3 : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 2) u x := by
    simpa only [show (1 : ℕ∞ω) + 2 = 3 by norm_num] using hu
  have hLdiff : MDiffAt (laplaceBeltrami I u) x :=
    (contMDiffAt_laplaceBeltrami_local (n := 1) hu3).mdifferentiableAt one_ne_zero
  have hIdiff : MDiffAt (fun y ↦ inner ℝ (mgradient I h y) (mgradient I u y)) x :=
    (contMDiffAt_inner_mgradient_local (n := 1)
      (by simpa only [Nat.cast_one, one_add_one_eq_two] using hh)
      (by simpa only [Nat.cast_one, one_add_one_eq_two] using hu2)).mdifferentiableAt one_ne_zero
  have hdW : inner ℝ (mgradient I u x) (mgradient I (weightedLaplacian I h u) x) =
      mvfderiv I (laplaceBeltrami I u) x (mgradient I u x) -
        (hessian I h x (mgradient I u x) (mgradient I u x) +
          hessian I u x (mgradient I u x) (mgradient I h x)) := by
    have hweq : weightedLaplacian I h u =
        laplaceBeltrami I u - fun y ↦ inner ℝ (mgradient I h y) (mgradient I u y) :=
      funext (weightedLaplacian_def I h u)
    rw [inner_mgradient_right, hweq, mvfderiv_sub hLdiff hIdiff, sub_apply, hdHU]
  have hboch := laplaceBeltrami_norm_sq_mgradient_of_contMDiffAt_three hx hu
    (stdOrthonormalBasis ℝ (TangentSpace I x))
  rw [← hessianSqNorm_def] at hboch
  rw [weightedLaplacian_def, inner_mgradient_right (mgradient I h x), hdUU, hdW,
    bakryEmeryRicci_apply, ← inner_mgradient]
  linarith

private lemma mgradient_eq_zero_of_notMem_tsupport_local [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {ψ : M → ℝ} {x : M}
    (hx : x ∉ tsupport ψ) : mgradient I ψ x = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact mgradient_eq_zero_iff.2 <|
    (notMem_tsupport_iff_eventuallyEq.1 hx).mvfderiv_eq.trans mvfderiv_zero

omit [FiniteDimensional ℝ E] in
private lemma contMDiffOn_exp_neg_smul_section [IsManifold I ∞ M]
    {h : M → ℝ} {X : (x : M) → TangentSpace I x} {U : Set M} (hU : IsOpen U)
    (hh : ContMDiffOn I 𝓘(ℝ) 1 h U) (hX : ContMDiffOn I I.tangent 1 (T% X) U)
    (hXU : tsupport (α := E) X ⊆ U) :
    ContMDiff I I.tangent 1 (T% (fun y ↦ Real.exp (-h y) • X y)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hexp : ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ Real.exp (-h y)) U :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn hh.neg
  have hY_on : ContMDiffOn I I.tangent 1 (T% (fun y ↦ Real.exp (-h y) • X y)) U :=
    hexp.smul_section hX
  intro x
  by_cases hx : x ∈ U
  · exact hY_on.contMDiffAt (hU.mem_nhds hx)
  · have hx_not : x ∉ tsupport (α := E) X := fun hm ↦ hx (hXU hm)
    have hev : (T% (fun y ↦ Real.exp (-h y) • X y)) =ᶠ[𝓝 x] zeroSection E (TangentSpace I) := by
      filter_upwards [(isClosed_tsupport (α := E) X).isOpen_compl.mem_nhds hx_not] with y hy
      have hXy : X y = 0 := image_eq_zero_of_notMem_tsupport (α := E) hy
      simp [hXy, zeroSection]
    exact (contMDiffAt_zeroSection (IB := I) (F := E) (E := TangentSpace I) ℝ).congr_of_eventuallyEq
      hev

section LocalRegularity

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma contMDiffOn_mgradient_local {U : Set M} (hU : IsOpen U) {n : ℕ}
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) ((n : ℕ∞ω) + 1) f U) :
    ContMDiffOn I I.tangent n (T% (mgradient I f)) U := by
  let _ : IsManifold I ((n : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact fun x hx ↦
    (contMDiffAt_mgradient (n := n) (hf.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

private lemma continuousAt_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (x : α) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (Filter.Eventually.of_forall fun y ↦ (Finset.sum_insert (f := fun i ↦ f i y) ha).symm)

private lemma continuousOn_hessianSqNorm_of_contMDiffOn {U : Set M} (hU : IsOpen U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) :
    ContinuousOn (hessianSqNorm I u) U := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x hx
  let e := trivializationAt E (TangentSpace I) x
  let c := Module.finBasis ℝ E
  let hb (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
    if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y, hy⟩ i else 0
  have hb_cd (i : Fin (Module.finrank ℝ E)) : ContMDiffAt I I.tangent 0 (T% (hb i)) x :=
    (e.contMDiffOn_orthonormalBasis (I := I) (n := 0) c i).contMDiffAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x))
  have hterm_cd (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ) 0 (fun y ↦ hessian I u y (hb i y) (hb j y) ^ 2) x :=
    (contMDiffAt_hessian_pair (n := 0) (m := ∞) (k := ∞) (by simp) (by simp) hU hu hx
      (hb_cd i) (hb_cd j)).pow 2
  have hsum_cont : ContinuousAt
      (fun y ↦ ∑ i, ∑ j, hessian I u y (hb i y) (hb j y) ^ 2) x :=
    continuousAt_finset_sum_local _ _ x fun i _ ↦
      continuousAt_finset_sum_local _ _ x fun j _ ↦ (hterm_cd i j).continuousAt
  have hev : (fun y ↦ ∑ i, ∑ j, hessian I u y (hb i y) (hb j y) ^ 2) =ᶠ[𝓝 x]
      hessianSqNorm I u := by
    filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x)]
      with y hy
    have hby : ∀ i, hb i y = e.orthonormalBasis c ⟨y, hy⟩ i := fun i ↦ dite_eq_left hy
    simp_rw [hby]
    exact (hessianSqNorm_eq_sum_of_orthonormalBasis I u y (e.orthonormalBasis c ⟨y, hy⟩)).symm
  exact (hsum_cont.congr_of_eventuallyEq hev.symm).continuousWithinAt

private lemma contMDiffOn_weightedLaplacian_local {U : Set M} (hU : IsOpen U)
    {h u : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) 2 h U) (hu : ContMDiffOn I 𝓘(ℝ) 3 u U) :
    ContMDiffOn I 𝓘(ℝ) 1 (weightedLaplacian I h u) U := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x hx
  have hu3 : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 2) u x := by
    simpa only [show (1 : ℕ∞ω) + 2 = 3 by norm_num] using hu.contMDiffAt (hU.mem_nhds hx)
  have hL : ContMDiffAt I 𝓘(ℝ) 1 (laplaceBeltrami I u) x :=
    contMDiffAt_laplaceBeltrami_local (n := 1) hu3
  have hh2 : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) h x := by
    simpa only [one_add_one_eq_two] using hh.contMDiffAt (hU.mem_nhds hx)
  have hu2 : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) u x := by
    simpa only [one_add_one_eq_two] using (hu.of_le (by norm_num)).contMDiffAt (hU.mem_nhds hx)
  have hI : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ inner ℝ (mgradient I h y) (mgradient I u y)) x :=
    contMDiffAt_inner_mgradient_local (n := 1) (by simpa only [Nat.cast_one] using hh2)
      (by simpa only [Nat.cast_one] using hu2)
  exact (hL.sub hI).contMDiffWithinAt

private lemma contMDiffOn_mgradient_two_of_three_local {U : Set M} (hU : IsOpen U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 3 u U) :
    ContMDiffOn I I.tangent 2 (T% (mgradient I u)) U := by
  let _ : IsManifold I ((2 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hu3 : ContMDiffOn I 𝓘(ℝ) (((2 : ℕ) : ℕ∞ω) + 1) u U := by
    simpa only [Nat.cast_ofNat, show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hu
  exact contMDiffOn_mgradient_local hU (n := 2) hu3

private lemma contMDiffOn_hessianGrad_local {U : Set M} (hU : IsOpen U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 3 u U) :
    ContMDiffOn I I.tangent 1 (T% (hessianGrad I u)) U := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad_cd2 := contMDiffOn_mgradient_two_of_three_local hU hu
  have hA := contMDiffOn_leviCivitaConnection (I := I) (n := 1) (m := ∞) (k := ∞)
    hU (by simp) (by simp) hgrad_cd2
  intro x hx
  exact ((hA.contMDiffAt (hU.mem_nhds hx)).clm_bundle_apply
    ((hgrad_cd2.of_le one_le_two).contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

private lemma continuousOn_bakryEmeryRicci_mgradient_local [T2Space M] {U : Set M} (hU : IsOpen U)
    {h u : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) 2 h U) (hu : ContMDiffOn I 𝓘(ℝ) 3 u U) :
    ContinuousOn (fun x ↦ bakryEmeryRicci I h x (mgradient I u x) (mgradient I u x)) U := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x hx
  have hU_cd1 : ContMDiffAt I I.tangent 1 (T% (mgradient I u)) x :=
    contMDiffAt_mgradient (n := 1)
      (by simpa [one_add_one_eq_two] using (hu.of_le (by norm_num)).contMDiffAt (hU.mem_nhds hx))
  have hU_md : MDiffAt (T% (mgradient I u)) x := hU_cd1.mdifferentiableAt one_ne_zero
  have hric : ContinuousAt
      (fun y ↦ (leviCivitaConnection I M).ricciTensor y (mgradient I u y) (mgradient I u y)) x :=
    ((leviCivitaConnection I M).mdifferentiableAt_ricciTensor_apply hU_md hU_md).continuousAt
  have hhess : ContinuousAt (fun y ↦ hessian I h y (mgradient I u y) (mgradient I u y)) x :=
    (contMDiffAt_hessian_pair (n := 0) (m := ∞) (k := ∞) (by simp) (by simp) hU hh hx
      (hU_cd1.of_le zero_le_one) (hU_cd1.of_le zero_le_one)).continuousAt
  change ContinuousWithinAt
    (fun y ↦ (leviCivitaConnection I M).ricciTensor y (mgradient I u y) (mgradient I u y) +
      hessian I h y (mgradient I u y) (mgradient I u y)) U x
  exact (hric.add hhess).continuousWithinAt

private lemma continuousOn_mgradient_zero_local {U : Set M}
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) :
    ContinuousOn (fun x ↦ TotalSpace.mk' E x (mgradient I ψ x)) U := by
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact (contMDiff_mgradient (n := 0) (by simpa using hψ)).continuous.continuousOn

end LocalRegularity

section LocalWeightedIBP

variable [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

local instance instContRiemZero_hsi :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := (∞ : ℕ∞ω))

/-- **Local weighted divergence theorem**: on a $\sigma$-compact boundaryless smooth Riemannian
manifold, if $h$ is $C^1$ on an open set $U$ and $X$ is a $C^1$ vector field on $U$ with compact
support contained in $U$, then
$$\int_U \mathrm{div}_h X(x)\,e^{-h(x)}\,dV_g(x) = 0.$$ -/
theorem integral_weightedDivergence_eq_zero_of_contMDiffOn {U : Set M} (hU : IsOpen U)
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) 1 h U)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiffOn I I.tangent 1 (T% X) U)
    (hXc : HasCompactSupport (β := E) X) (hXU : tsupport (α := E) X ⊆ U) :
    ∫ x in U, weightedDivergence I h X x * Real.exp (-h x) ∂riemannianVolume I M = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let Y : (y : M) → TangentSpace I y := fun y ↦ Real.exp (-h y) • X y
  have hY : ContMDiff I I.tangent 1 (T% Y) := contMDiffOn_exp_neg_smul_section hU hh hX hXU
  have hYc : HasCompactSupport (β := E) Y :=
    hXc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hcompl_div : ∀ x ∉ U, divergence I Y x = 0 := fun x hx ↦
    divergence_eq_zero_of_notMem_tsupport I fun hm ↦ hx (hXU (tsupport_smul_subset_right _ _ hm))
  have hpt : ∀ x ∈ U, weightedDivergence I h X x * Real.exp (-h x) = divergence I Y x :=
    fun x hx ↦ by
      have hhm := (hh.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
      have hXm := (hX.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
      rw [divergence_exp_neg_smul hhm hXm, mul_comm]
  rw [setIntegral_congr_fun hU.measurableSet hpt,
    setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_div]
  exact integral_divergence_eq_zero hY hYc

omit [I.Boundaryless] in
private lemma integrableOn_of_continuousOn_of_tsupport_subset {U : Set M} (hU : IsOpen U)
    {K : Set M} (hKc : IsCompact K) (hKU : K ⊆ U) {F : M → ℝ}
    (hFc : ContinuousOn F U) (hF0 : ∀ x ∉ K, F x = 0) :
    IntegrableOn F U (riemannianVolume I M) := by
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact hFc.continuousAt (hU.mem_nhds hx)
    · have hxK : x ∉ K := fun hm ↦ hx (hKU hm)
      have hev : F =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ hF0 y hy
      exact continuousAt_const.congr_of_eventuallyEq hev
  exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hKc hF0)).integrableOn

omit [I.Boundaryless] in
private lemma integrableOn_mul_psi_exp {U : Set M} (hU : IsOpen U) {h ψ F : M → ℝ}
    (hh : ContMDiffOn I 𝓘(ℝ) 2 h U) (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (hFc : ContinuousOn F U) :
    IntegrableOn (fun x ↦ F x * ψ x * Real.exp (-h x)) U (riemannianVolume I M) :=
  integrableOn_of_continuousOn_of_tsupport_subset hU hψc hψU
    ((hFc.mul hψ.continuous.continuousOn).mul
      (Real.continuous_exp.comp_continuousOn hh.continuousOn.neg))
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Weighted Bochner integration-by-parts identity**: on a $\sigma$-compact boundaryless smooth
Riemannian manifold $(M, g)$, for an open set $U \subseteq M$, $h \in C^2(U)$, $u \in C^3(U)$,
and $\psi \in C_c^1(U)$,
$$\int_U |\mathrm{Hess}\,u|^2 \psi\,e^{-h}\,dV_g =
  -\int_U \langle \nabla^2 u\,\nabla u - (\Delta_h u)\nabla u, \nabla\psi\rangle\,e^{-h}\,dV_g
  + \int_U (\Delta_h u)^2 \psi\,e^{-h}\,dV_g
  - \int_U \mathrm{Ric}_h(\nabla u, \nabla u)\,\psi\,e^{-h}\,dV_g.$$ -/
theorem integral_hessianSqNorm_mul_weighted_eq {U : Set M} (hU : IsOpen U)
    {h u ψ : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) 2 h U) (hu : ContMDiffOn I 𝓘(ℝ) 3 u U)
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∫ x in U, hessianSqNorm I u x * ψ x * Real.exp (-h x) ∂riemannianVolume I M =
      -∫ x in U, inner ℝ (hessianGrad I u x - weightedLaplacian I h u x • mgradient I u x)
          (mgradient I ψ x) * Real.exp (-h x) ∂riemannianVolume I M
      + ∫ x in U, (weightedLaplacian I h u x) ^ 2 * ψ x * Real.exp (-h x) ∂riemannianVolume I M
      - ∫ x in U, bakryEmeryRicci I h x (mgradient I u x) (mgradient I u x) * ψ x * Real.exp (-h x)
          ∂riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hu2on : ContMDiffOn I 𝓘(ℝ) 2 u U := hu.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hgrad_cd2 := contMDiffOn_mgradient_two_of_three_local hU hu
  have hgrad_cd1 : ContMDiffOn I I.tangent 1 (T% (mgradient I u)) U := hgrad_cd2.of_le one_le_two
  have hW_cd1 : ContMDiffOn I 𝓘(ℝ) 1 (weightedLaplacian I h u) U :=
    contMDiffOn_weightedLaplacian_local hU hh hu
  have hhg_cd1 : ContMDiffOn I I.tangent 1 (T% (hessianGrad I u)) U :=
    contMDiffOn_hessianGrad_local hU hu
  let Y : (x : M) → TangentSpace I x :=
    fun x ↦ hessianGrad I u x - weightedLaplacian I h u x • mgradient I u x
  let X : (x : M) → TangentSpace I x := fun x ↦ ψ x • Y x
  have hY_cd1 : ContMDiffOn I I.tangent 1 (T% Y) U :=
    hhg_cd1.sub_section (hW_cd1.smul_section hgrad_cd1)
  have hX_cd1 : ContMDiffOn I I.tangent 1 (T% X) U := hψ.contMDiffOn.smul_section hY_cd1
  have hX_tsupp : tsupport (α := E) X ⊆ tsupport ψ :=
    tsupport_smul_subset_left ψ (fun x ↦ (Y x : E))
  have hXc : HasCompactSupport (β := E) X := hψc.of_isClosed_subset (isClosed_tsupport _) hX_tsupp
  have hdiv := integral_weightedDivergence_eq_zero_of_contMDiffOn hU (hh.of_le one_le_two)
    hX_cd1 hXc (hX_tsupp.trans hψU)
  have hpt : ∀ x ∈ U, weightedDivergence I h X x * Real.exp (-h x) =
      hessianSqNorm I u x * ψ x * Real.exp (-h x) +
        inner ℝ (Y x) (mgradient I ψ x) * Real.exp (-h x) -
        (weightedLaplacian I h u x) ^ 2 * ψ x * Real.exp (-h x) +
        bakryEmeryRicci I h x (mgradient I u x) (mgradient I u x) * ψ x * Real.exp (-h x) := by
    intro x hx
    have hxU : U ∈ 𝓝 x := hU.mem_nhds hx
    have hψ_md := (hψ x).mdifferentiableAt one_ne_zero
    have hY_md := (hY_cd1.contMDiffAt hxU).mdifferentiableAt one_ne_zero
    have hW_md := (hW_cd1.contMDiffAt hxU).mdifferentiableAt one_ne_zero
    have hgrad_md := (hgrad_cd1.contMDiffAt hxU).mdifferentiableAt one_ne_zero
    have hhg_md := (hhg_cd1.contMDiffAt hxU).mdifferentiableAt one_ne_zero
    have hWgrad_md : MDiffAt (T% (fun y ↦ weightedLaplacian I h u y • mgradient I u y)) x :=
      hW_md.smul_section hgrad_md
    have hρ2 : ContMDiffAt I 𝓘(ℝ) 2 (fun z ↦ ‖mgradient I u z‖ ^ 2) x := by
      let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (b := id) (hgrad_cd2.contMDiffAt hxU) (hgrad_cd2.contMDiffAt hxU)
      simpa only [real_inner_self_eq_norm_sq] using h1
    have hρ_grad_md : MDiffAt (T% (mgradient I (fun z ↦ ‖mgradient I u z‖ ^ 2))) x :=
      (contMDiffAt_mgradient (n := 1)
        (by simpa only [one_add_one_eq_two] using hρ2)).mdifferentiableAt one_ne_zero
    have hdiv_hg : divergence I (hessianGrad I u) x =
        (1 / 2 : ℝ) * divergence I (mgradient I (fun z ↦ ‖mgradient I u z‖ ^ 2)) x := by
      have hev : hessianGrad I u =ᶠ[𝓝 x]
          fun y ↦ (1 / 2 : ℝ) • mgradient I (fun z ↦ ‖mgradient I u z‖ ^ 2) y := by
        filter_upwards [hxU] with y hy
        rw [mgradient_norm_sq_mgradient_eq_two_smul_hessianGrad
            (hu2on.contMDiffAt (hU.mem_nhds hy)),
          two_smul, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      have hhalf_md :
          MDiffAt (T% (fun y ↦ (1 / 2 : ℝ) • mgradient I (fun z ↦ ‖mgradient I u z‖ ^ 2) y)) x :=
        mdifferentiableAt_const.smul_section hρ_grad_md
      rw [divergence_def,
        (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          hhg_md hhalf_md Filter.univ_mem hev,
        ← divergence_def,
        show (fun y ↦ (1 / 2 : ℝ) • mgradient I (fun z ↦ ‖mgradient I u z‖ ^ 2) y) =
          (1 / 2 : ℝ) • mgradient I (fun z ↦ ‖mgradient I u z‖ ^ 2) from rfl,
        divergence_smul I (1 / 2 : ℝ) _ x hρ_grad_md]
    have hwdiv_hg : weightedDivergence I h (hessianGrad I u) x =
        (1 / 2 : ℝ) * weightedLaplacian I h (fun z ↦ ‖mgradient I u z‖ ^ 2) x := by
      rw [weightedDivergence_def, hdiv_hg, weightedLaplacian_def, laplaceBeltrami_def,
        mgradient_norm_sq_mgradient_eq_two_smul_hessianGrad (hu2on.contMDiffAt hxU),
        two_smul, inner_add_right]
      ring
    have hdiv_Y : weightedDivergence I h Y x =
        hessianSqNorm I u x + bakryEmeryRicci I h x (mgradient I u x) (mgradient I u x) -
          (weightedLaplacian I h u x) ^ 2 := by
      have hsub : Y = hessianGrad I u - (fun y ↦ weightedLaplacian I h u y • mgradient I u y) := rfl
      have hsub_div : divergence I Y x =
          divergence I (hessianGrad I u) x -
            divergence I (fun y ↦ weightedLaplacian I h u y • mgradient I u y) x := by
        rw [hsub, divergence_def,
          (leviCivitaConnection I M).isCovariantDerivativeOnUniv.sub hhg_md hWgrad_md,
          ContinuousLinearMap.toLinearMap_sub, map_sub, divergence_def, divergence_def]
      have hwsub : weightedDivergence I h Y x =
          weightedDivergence I h (hessianGrad I u) x -
            weightedDivergence I h (fun y ↦ weightedLaplacian I h u y • mgradient I u y) x := by
        rw [weightedDivergence_def, weightedDivergence_def, weightedDivergence_def, hsub_div]
        dsimp only [Y]
        rw [inner_sub_right, real_inner_smul_right]
        ring
      have hwprod : weightedDivergence I h (fun y ↦ weightedLaplacian I h u y • mgradient I u y) x =
          (weightedLaplacian I h u x) ^ 2 +
            inner ℝ (mgradient I u x) (mgradient I (weightedLaplacian I h u) x) := by
        change weightedDivergence I h (weightedLaplacian I h u • mgradient I u) x = _
        rw [weightedDivergence_smul_function h (weightedLaplacian I h u) (mgradient I u) x
            hW_md hgrad_md,
          ← weightedLaplacian_eq_weightedDivergence_mgradient, ← inner_mgradient,
          real_inner_comm (mgradient I (weightedLaplacian I h u) x)]
        ring
      have hboch := weightedLaplacian_norm_sq_mgradient_of_contMDiffAt_three
        (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
        (hh.contMDiffAt hxU) (hu.contMDiffAt hxU)
      rw [hwsub, hwdiv_hg, hwprod, hboch]
      ring
    change weightedDivergence I h (ψ • Y) x * Real.exp (-h x) = _
    rw [weightedDivergence_smul_function h ψ Y x hψ_md hY_md, ← inner_mgradient,
      real_inner_comm (mgradient I ψ x), hdiv_Y]
    ring
  have hF1_int := integrableOn_mul_psi_exp hU hh hψ hψc hψU
    (continuousOn_hessianSqNorm_of_contMDiffOn hU hu2on)
  have hF2_int : IntegrableOn (fun x ↦ inner ℝ (Y x) (mgradient I ψ x) * Real.exp (-h x)) U
      (riemannianVolume I M) :=
    integrableOn_of_continuousOn_of_tsupport_subset hU hψc hψU
      ((hY_cd1.continuousOn.inner_bundle (continuousOn_mgradient_zero_local hψ)).mul
        (Real.continuous_exp.comp_continuousOn hh.continuousOn.neg))
      fun x hx ↦ by rw [mgradient_eq_zero_of_notMem_tsupport_local hx, inner_zero_right, zero_mul]
  have hF3_int := integrableOn_mul_psi_exp hU hh hψ hψc hψU
    (F := fun x ↦ (weightedLaplacian I h u x) ^ 2) (hW_cd1.continuousOn.pow 2)
  have hF4_int := integrableOn_mul_psi_exp hU hh hψ hψc hψU
    (continuousOn_bakryEmeryRicci_mgradient_local hU hh hu)
  rw [setIntegral_congr_fun hU.measurableSet hpt] at hdiv
  have h12 := integral_add hF1_int hF2_int
  have h123 := integral_sub (hF1_int.add hF2_int) hF3_int
  have h1234 := integral_add ((hF1_int.add hF2_int).sub hF3_int) hF4_int
  dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234
  linarith

/-- **Split weighted Bochner integration-by-parts identity**: if in addition
$\Delta_h u = |\nabla u|^2 - Q$ on $U$ for a $C^1$ function $Q$ on $U$, then
$$\int_U \bigl(|\mathrm{Hess}\,u|^2 + \mathrm{Ric}_h(\nabla u, \nabla u)\bigr)\,\psi\,e^{-h}\,dV_g =
  -\int_U \langle \nabla^2 u\,\nabla u + Q\,\nabla u, \nabla\psi\rangle\,e^{-h}\,dV_g
  - \int_U \bigl(2\,\Delta_\infty u + Q\,|\nabla u|^2 - Q^2\bigr)\,\psi\,e^{-h}\,dV_g.$$ -/
theorem integral_hessianSqNorm_add_bakryEmeryRicci_eq_of_weightedLaplacian_eq_sub
    {U : Set M} (hU : IsOpen U) {h u Q ψ : M → ℝ}
    (hh : ContMDiffOn I 𝓘(ℝ) 2 h U) (hu : ContMDiffOn I 𝓘(ℝ) 3 u U)
    (hQ : ContMDiffOn I 𝓘(ℝ) 1 Q U) (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hEq : ∀ x ∈ U, weightedLaplacian I h u x = ‖mgradient I u x‖ ^ 2 - Q x) :
    ∫ x in U, (hessianSqNorm I u x + bakryEmeryRicci I h x (mgradient I u x) (mgradient I u x)) *
        ψ x * Real.exp (-h x) ∂riemannianVolume I M =
      -∫ x in U, inner ℝ (hessianGrad I u x + Q x • mgradient I u x) (mgradient I ψ x) *
          Real.exp (-h x) ∂riemannianVolume I M
      - ∫ x in U, (2 * infinityLaplacian I u x + Q x * ‖mgradient I u x‖ ^ 2 - (Q x) ^ 2) *
          ψ x * Real.exp (-h x) ∂riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hu2on : ContMDiffOn I 𝓘(ℝ) 2 u U := hu.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hgrad_cd1 : ContMDiffOn I I.tangent 1 (T% (mgradient I u)) U :=
    (contMDiffOn_mgradient_two_of_three_local hU hu).of_le one_le_two
  have hρ_cd1 : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ ‖mgradient I u x‖ ^ 2) U := by
    have h1 : ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ inner ℝ (mgradient I u y) (mgradient I u y)) U :=
      ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (b := id) hgrad_cd1 hgrad_cd1
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hhg_cd1 : ContMDiffOn I I.tangent 1 (T% (hessianGrad I u)) U :=
    contMDiffOn_hessianGrad_local hU hu
  have hW_cd1 := contMDiffOn_weightedLaplacian_local hU hh hu
  let X : (x : M) → TangentSpace I x := fun x ↦ (ψ x * ‖mgradient I u x‖ ^ 2) • mgradient I u x
  have hX_cd1 : ContMDiffOn I I.tangent 1 (T% X) U :=
    (hψ.contMDiffOn.mul hρ_cd1).smul_section hgrad_cd1
  have hX_tsupp : tsupport (α := E) X ⊆ tsupport ψ :=
    closure_minimal (fun x hx ↦ subset_tsupport ψ fun h0 ↦ hx <| by
      change (ψ x * ‖mgradient I u x‖ ^ 2) • (mgradient I u x : E) = 0; simp [h0])
      (isClosed_tsupport ψ)
  have hXc : HasCompactSupport (β := E) X := hψc.of_isClosed_subset (isClosed_tsupport _) hX_tsupp
  have hdiv := integral_weightedDivergence_eq_zero_of_contMDiffOn hU (hh.of_le one_le_two)
    hX_cd1 hXc (hX_tsupp.trans hψU)
  have hpt_X : ∀ x ∈ U, weightedDivergence I h X x * Real.exp (-h x) =
      (‖mgradient I u x‖ ^ 2 * weightedLaplacian I h u x + 2 * infinityLaplacian I u x) *
        ψ x * Real.exp (-h x) +
      ‖mgradient I u x‖ ^ 2 * inner ℝ (mgradient I u x) (mgradient I ψ x) * Real.exp (-h x) := by
    intro x hx
    have hxU : U ∈ 𝓝 x := hU.mem_nhds hx
    have hψ_md := (hψ x).mdifferentiableAt one_ne_zero
    have hρ_md := (hρ_cd1.contMDiffAt hxU).mdifferentiableAt one_ne_zero
    have hgrad_md := (hgrad_cd1.contMDiffAt hxU).mdifferentiableAt one_ne_zero
    have hmv_prod : mvfderiv I (fun y ↦ ψ y * ‖mgradient I u y‖ ^ 2) x (mgradient I u x) =
        ψ x * (2 * infinityLaplacian I u x) +
          ‖mgradient I u x‖ ^ 2 * inner ℝ (mgradient I u x) (mgradient I ψ x) := by
      rw [mvfderiv_fun_mul hψ_md hρ_md]
      simp only [add_apply, smul_apply, smul_eq_mul, ← inner_mgradient,
        mgradient_norm_sq_mgradient_eq_two_smul_hessianGrad (hu2on.contMDiffAt hxU), two_smul,
        inner_add_left, ← infinityLaplacian_eq_inner_hessianGrad, real_inner_comm (mgradient I ψ x)]
      ring
    change weightedDivergence I h ((fun y ↦ ψ y * ‖mgradient I u y‖ ^ 2) • mgradient I u) x *
        Real.exp (-h x) = _
    rw [weightedDivergence_smul_function h (fun y ↦ ψ y * ‖mgradient I u y‖ ^ 2)
        (mgradient I u) x (hψ_md.mul hρ_md) hgrad_md,
      ← weightedLaplacian_eq_weightedDivergence_mgradient, hmv_prod]
    ring
  have hcont_exp : ContinuousOn (fun x ↦ Real.exp (-h x)) U :=
    Real.continuous_exp.comp_continuousOn hh.continuousOn.neg
  have hcont_grad : ContinuousOn (fun x ↦ TotalSpace.mk' E x (mgradient I u x)) U :=
    hgrad_cd1.continuousOn
  have hcont_gψ : ContinuousOn (fun x ↦ TotalSpace.mk' E x (mgradient I ψ x)) U :=
    continuousOn_mgradient_zero_local hψ
  have hcont_inf : ContinuousOn (infinityLaplacian I u) U := by
    rw [show infinityLaplacian I u = fun x ↦ inner ℝ (hessianGrad I u x) (mgradient I u x) from
      funext (infinityLaplacian_eq_inner_hessianGrad I u)]
    exact hhg_cd1.continuousOn.inner_bundle hcont_grad
  have hI_hess := integrableOn_mul_psi_exp hU hh hψ hψc hψU
    (continuousOn_hessianSqNorm_of_contMDiffOn hU hu2on)
  have hI_ric := integrableOn_mul_psi_exp hU hh hψ hψc hψU
    (continuousOn_bakryEmeryRicci_mgradient_local hU hh hu)
  have hI_ibp2 : IntegrableOn
      (fun x ↦ inner ℝ (hessianGrad I u x + Q x • mgradient I u x) (mgradient I ψ x) *
        Real.exp (-h x)) U (riemannianVolume I M) :=
    integrableOn_of_continuousOn_of_tsupport_subset hU hψc hψU
      (((hhg_cd1.add_section (hQ.smul_section hgrad_cd1)).continuousOn.inner_bundle
        hcont_gψ).mul hcont_exp)
      fun x hx ↦ by rw [mgradient_eq_zero_of_notMem_tsupport_local hx, inner_zero_right, zero_mul]
  have hI_ibp3 : IntegrableOn
      (fun x ↦ ‖mgradient I u x‖ ^ 2 * inner ℝ (mgradient I u x) (mgradient I ψ x) *
        Real.exp (-h x)) U (riemannianVolume I M) :=
    integrableOn_of_continuousOn_of_tsupport_subset hU hψc hψU
      (((hρ_cd1.continuousOn.mul (hcont_grad.inner_bundle hcont_gψ)).mul hcont_exp).congr
        fun _ _ ↦ rfl)
      fun x hx ↦ by
        rw [mgradient_eq_zero_of_notMem_tsupport_local hx, inner_zero_right, mul_zero, zero_mul]
  have hI_W2 := integrableOn_mul_psi_exp hU hh hψ hψc hψU
    (F := fun x ↦ (weightedLaplacian I h u x) ^ 2) (hW_cd1.continuousOn.pow 2)
  have hI_divA := integrableOn_mul_psi_exp hU hh hψ hψc hψU
    (F := fun x ↦ ‖mgradient I u x‖ ^ 2 * weightedLaplacian I h u x + 2 * infinityLaplacian I u x)
    ((hρ_cd1.continuousOn.mul hW_cd1.continuousOn).add
      ((continuousOn_const (c := (2 : ℝ))).mul hcont_inf))
  rw [setIntegral_congr_fun hU.measurableSet hpt_X, integral_add hI_divA hI_ibp3] at hdiv
  have hibp := integral_hessianSqNorm_mul_weighted_eq hU hh hu hψ hψc hψU
  have hcongr_lhs :
      ∫ x in U, (hessianSqNorm I u x + bakryEmeryRicci I h x (mgradient I u x) (mgradient I u x)) *
          ψ x * Real.exp (-h x) ∂riemannianVolume I M =
        (∫ x in U, hessianSqNorm I u x * ψ x * Real.exp (-h x) ∂riemannianVolume I M) +
          ∫ x in U, bakryEmeryRicci I h x (mgradient I u x) (mgradient I u x) *
            ψ x * Real.exp (-h x) ∂riemannianVolume I M :=
    (setIntegral_congr_fun hU.measurableSet fun _ _ ↦ by ring).trans (integral_add hI_hess hI_ric)
  have hcongr_inner :
      ∫ x in U, inner ℝ (hessianGrad I u x - weightedLaplacian I h u x • mgradient I u x)
          (mgradient I ψ x) * Real.exp (-h x) ∂riemannianVolume I M =
        (∫ x in U, inner ℝ (hessianGrad I u x + Q x • mgradient I u x) (mgradient I ψ x) *
            Real.exp (-h x) ∂riemannianVolume I M) -
          ∫ x in U, ‖mgradient I u x‖ ^ 2 * inner ℝ (mgradient I u x) (mgradient I ψ x) *
            Real.exp (-h x) ∂riemannianVolume I M :=
    (setIntegral_congr_fun hU.measurableSet fun x hx ↦ by
      simp only [hEq x hx, sub_smul, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
      ).trans (integral_sub hI_ibp2 hI_ibp3)
  have hcongr_rem :
      (∫ x in U, (weightedLaplacian I h u x) ^ 2 * ψ x * Real.exp (-h x) ∂riemannianVolume I M) -
        (∫ x in U, (‖mgradient I u x‖ ^ 2 * weightedLaplacian I h u x +
            2 * infinityLaplacian I u x) * ψ x * Real.exp (-h x) ∂riemannianVolume I M) =
      -∫ x in U, (2 * infinityLaplacian I u x + Q x * ‖mgradient I u x‖ ^ 2 - (Q x) ^ 2) *
          ψ x * Real.exp (-h x) ∂riemannianVolume I M := by
    rw [← integral_sub hI_W2 hI_divA, ← integral_neg]
    exact setIntegral_congr_fun hU.measurableSet fun x hx ↦ by rw [hEq x hx]; ring
  linarith

end LocalWeightedIBP

end LocalWeightedBochnerAndIBP

end TauCeti.Manifold
