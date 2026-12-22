module

public import PaperLib.Analysis.HyperbolicHarmonic.GeneralizedPoisson
public import PaperLib.Analysis.HyperbolicHarmonic.MobiusExt

import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple

/-!
# The Hyperbolic Laplacian, Möbius Invariance, and Maximum Principle

On a finite-dimensional real inner product space $E$ of dimension $n = \dim_{\mathbb{R}} E$, the
hyperbolic Laplacian of a map $u : E \to F$ into a real normed space $F$ is defined by
$\Delta_h u(x) = (1 - \|x\|^2)^2 \Delta u(x) + 2(n - 2)(1 - \|x\|^2)\,Du(x)(x)$. Up to the constant
conformal factor $4$, $\Delta_h$ coincides on the open unit ball $B(E) = \mathrm{ball}(0, 1)$ with
the Laplace–Beltrami operator of the Poincaré Riemannian metric. When $n = 2$, the drift term
$2(n - 2)(1 - \|x\|^2)\,Du(x)(x)$ vanishes identically, so hyperbolic harmonic maps on open subsets
of $B(E)$ coincide with Euclidean harmonic maps.

By `InnerProductSpace.laplacian_comp_realBallMobius_zero`, $\Delta_h u(x)$ equals the Euclidean
Laplacian $\Delta(u \circ \varphi_x)(0)$ at the origin after precomposition with Stoll's involutive
unit-ball Möbius map $\varphi_x$. Combining origin reduction with orthogonal composition
factorization of $\varphi_a \circ \varphi_z$ yields orthogonal and Möbius covariance of $\Delta_h$
and $\Delta_h$-harmonicity of the hyperbolic Poisson kernel
$x \mapsto P_{n - 1, n - 1}(x, y) = ((1 - \|x\|^2) / \|x - y\|^2)^{n - 1}$. Dividing $\Delta_h$ by
$(1 - \|x\|^2)^2 > 0$ on concentric subballs $\overline{B(0, R)}$ ($0 < R < 1$) expresses $\Delta_h$
as a bounded-drift elliptic operator $\Delta + b \cdot \nabla$ and establishes the weak maximum
principle and Dirichlet uniqueness.

## Main declarations

* `InnerProductSpace.hyperbolicLaplacian`, `InnerProductSpace.hyperbolicLaplacian_def`,
  `InnerProductSpace.hyperbolicLaplacian_zero_pt`,
  `InnerProductSpace.hyperbolicLaplacian_real_eq_gradient`,
  `InnerProductSpace.hyperbolicLaplacian_eq_sum_orthonormalBasis`,
  `InnerProductSpace.hyperbolicLaplacian_real_eq_sum_deriv_orthonormalBasis`,
  `InnerProductSpace.hyperbolicLaplacian_euclideanSpace_eq_sum_deriv`:
  definition of $\Delta_h$, origin coincidence with $\Delta$, gradient form, and coordinate sums.
* `InnerProductSpace.IsHyperbolicHarmonicAt`, `InnerProductSpace.IsHyperbolicHarmonicOn`,
  `InnerProductSpace.IsHyperbolicHarmonic`,
  `InnerProductSpace.isHyperbolicHarmonicOn_iff_forall_isHyperbolicHarmonicAt`,
  `InnerProductSpace.isHyperbolicHarmonicOn_iff_harmonicOnNhd_of_finrank_eq_two`,
  `InnerProductSpace.isHyperbolicHarmonic_iff_harmonicOnNhd_of_finrank_eq_two`:
  germs and open-domain predicates of hyperbolic harmonicity, vector-space closure, dimension-$2$
  equivalence with `InnerProductSpace.HarmonicOnNhd`, and higher-dimensional separation witnesses.
* `InnerProductSpace.hyperbolicLaplacian_eq_laplacian_comp_realBallMobius_zero`,
  `InnerProductSpace.hyperbolicLaplacian_comp_linearIsometryEquiv`,
  `InnerProductSpace.hyperbolicLaplacian_comp_realBallMobius`,
  `InnerProductSpace.hyperbolicLaplacian_comp_continuousLinearMap`,
  `InnerProductSpace.IsHyperbolicHarmonic.comp_linearIsometryEquiv`,
  `InnerProductSpace.IsHyperbolicHarmonic.comp_realBallMobius`,
  `InnerProductSpace.IsHyperbolicHarmonic.comp_continuousLinearMap`:
  origin reduction, orthogonal and Möbius covariance, and continuous linear operator commutation.
* `InnerProductSpace.genPoissonKernel_hyperbolic_eq_pow`,
  `InnerProductSpace.contDiffOn_genPoissonKernel`,
  `InnerProductSpace.hyperbolicLaplacian_genPoissonKernel_hyperbolic`,
  `InnerProductSpace.isHyperbolicHarmonic_genPoissonKernel`:
  smoothness and $\Delta_h$-harmonicity of the hyperbolic Poisson kernel
  $P_{n - 1, n - 1}(\cdot, y)$.
* `InnerProductSpace.le_of_hyperbolicLaplacian_nonneg_on_closedBall`,
  `InnerProductSpace.ge_of_hyperbolicLaplacian_nonpos_on_closedBall`,
  `InnerProductSpace.eqOn_closedBall_of_hyperbolicLaplacian_eq`,
  `InnerProductSpace.eqOn_closedBall_of_isHyperbolicHarmonicOn`:
  weak maximum/minimum principles and Dirichlet uniqueness on concentric subballs
  $\overline{B(0, R)}$ ($0 < R < 1$).

## References

* Adel Khalfallah, Bojana Purtić, Miodrag Mateljević, *Schwarz-Pick Lemma for Harmonic and
  Hyperbolic Harmonic Functions*, arXiv:2111.02618 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Laplacian Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace InnerProductSpace

/-! ### 1. Hyperbolic Laplacian and Hyperbolic Harmonicity -/

section DefAndLinearity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The hyperbolic Laplacian
$\Delta_h u(x) = (1 - \|x\|^2)^2 \Delta u(x) + 2(\dim_{\mathbb{R}} E - 2)(1 - \|x\|^2)\,Du(x)(x)$
of a map $u : E \to F$ on a finite-dimensional real inner product space $E$ with values in a real
normed space $F$. -/
noncomputable def hyperbolicLaplacian (u : E → F) (x : E) : F :=
  (1 - ‖x‖ ^ 2) ^ 2 • Δ u x +
    (2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2)) • fderiv ℝ u x x

/-- Explicit defining formula for `InnerProductSpace.hyperbolicLaplacian`. -/
theorem hyperbolicLaplacian_def (u : E → F) (x : E) :
    hyperbolicLaplacian u x =
      (1 - ‖x‖ ^ 2) ^ 2 • Δ u x +
        (2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2)) • fderiv ℝ u x x := rfl

/-- At the origin $x = 0$, the hyperbolic Laplacian coincides with the Euclidean Laplacian
$\Delta$. -/
@[simp, grind =]
theorem hyperbolicLaplacian_zero_pt (u : E → F) : hyperbolicLaplacian u 0 = Δ u 0 := by
  simp [hyperbolicLaplacian_def]

/-- On the unit sphere $\|x\| = 1$, `hyperbolicLaplacian u x = 0`. -/
theorem hyperbolicLaplacian_of_mem_sphere (u : E → F) {x : E} (hx : x ∈ sphere (0 : E) 1) :
    hyperbolicLaplacian u x = 0 := by
  simp [hyperbolicLaplacian_def, mem_sphere_zero_iff_norm.mp hx]

/-- Scalar gradient representation of `InnerProductSpace.hyperbolicLaplacian` for $u : E \to
\mathbb{R}$: $\Delta_h u(x) = (1 - \|x\|^2)^2 \Delta u(x) + 2(\dim_{\mathbb{R}} E - 2)(1 - \|x\|^2)
\langle \nabla u(x), x\rangle$. -/
theorem hyperbolicLaplacian_real_eq_gradient (u : E → ℝ) (x : E) :
    hyperbolicLaplacian u x =
      (1 - ‖x‖ ^ 2) ^ 2 * Δ u x +
        2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2) * ⟪gradient u x, x⟫ := by
  rw [hyperbolicLaplacian_def, inner_gradient_left, smul_eq_mul, smul_eq_mul]

/-- Expansion of the drift term of `hyperbolicLaplacian` along an orthonormal basis `b` of `E`. -/
theorem hyperbolicLaplacian_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : E → F) (x : E) :
    hyperbolicLaplacian u x =
      (1 - ‖x‖ ^ 2) ^ 2 • Δ u x +
        (2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2)) •
          ∑ i : ι, ⟪b i, x⟫ • fderiv ℝ u x (b i) := by
  have hfx : fderiv ℝ u x x = ∑ i : ι, ⟪b i, x⟫ • fderiv ℝ u x (b i) := by
    conv_lhs => arg 2; rw [← b.sum_repr' x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul (fderiv ℝ u x) ⟪b i, x⟫ (b i)
  rw [hyperbolicLaplacian_def, hfx]

/-- Orthonormal coordinate directional-derivative expansion of `hyperbolicLaplacian u x` for a
differentiable scalar function `u : E → ℝ`. -/
theorem hyperbolicLaplacian_real_eq_sum_deriv_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) :
    hyperbolicLaplacian u x =
      (1 - ‖x‖ ^ 2) ^ 2 * Δ u x +
        2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2) *
          ∑ i : ι, ⟪x, b i⟫ * deriv (fun t : ℝ ↦ u (x + t • b i)) 0 := by
  rw [hyperbolicLaplacian_eq_sum_orthonormalBasis b u x, smul_eq_mul, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • b i) (b i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add x
  have hux : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • b i) := by simpa using hu.hasFDerivAt
  have hd : deriv (fun t : ℝ ↦ u (x + t • b i)) 0 = fderiv ℝ u x (b i) :=
    (hux.comp_hasDerivAt 0 hline).deriv
  rw [hd, real_inner_comm x (b i), smul_eq_mul]

/-- Standard coordinate partial-derivative formula for `hyperbolicLaplacian` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem hyperbolicLaplacian_euclideanSpace_eq_sum_deriv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) :
    hyperbolicLaplacian u x =
      (1 - ‖x‖ ^ 2) ^ 2 * Δ u x +
        2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2) *
          ∑ i : Fin n, x i * deriv (fun t : ℝ ↦ u (x + t • EuclideanSpace.single i 1)) 0 := by
  rw [hyperbolicLaplacian_real_eq_sum_deriv_orthonormalBasis
    (EuclideanSpace.basisFun (Fin n) ℝ) hu, finrank_euclideanSpace_fin]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, real_inner_comm, EuclideanSpace.inner_single_left]; simp

/-- Postcomposition with a continuous linear equivalence `L : F ≃L[ℝ] G` commutes unconditionally
with `InnerProductSpace.hyperbolicLaplacian`. -/
@[simp, grind =]
theorem hyperbolicLaplacian_comp_continuousLinearEquiv (L : F ≃L[ℝ] G) (u : E → F) (x : E) :
    hyperbolicLaplacian (L ∘ u) x = L (hyperbolicLaplacian u x) := by
  have hfd : fderiv ℝ (L ∘ u) x = (L : F →L[ℝ] G).comp (fderiv ℝ u x) := by
    by_cases hu : DifferentiableAt ℝ u x
    · rw [fderiv_comp x L.differentiableAt hu, L.fderiv]
    · have hlu : ¬ DifferentiableAt ℝ (L ∘ u) x := fun h ↦
        hu (by simpa [Function.comp_def] using L.symm.differentiableAt.comp x h)
      rw [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt hlu,
        ContinuousLinearMap.comp_zero]
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def,
    congrFun (laplacian_CLE_comp_left (l := L) (f := u)) x, hfd, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_add, map_smul, map_smul]

/-- The hyperbolic Laplacian of the identically zero map vanishes everywhere. -/
@[simp, grind =]
theorem hyperbolicLaplacian_zero (x : E) : hyperbolicLaplacian (0 : E → F) x = 0 := by
  change hyperbolicLaplacian (fun _ : E ↦ (0 : F)) x = 0; simp [hyperbolicLaplacian_def]

/-- The hyperbolic Laplacian of any constant map vanishes everywhere. -/
@[simp]
theorem hyperbolicLaplacian_const (c : F) (x : E) :
    hyperbolicLaplacian (fun _ : E ↦ c) x = 0 := by simp [hyperbolicLaplacian_def]

/-- Negation commutes unconditionally with `InnerProductSpace.hyperbolicLaplacian`. -/
@[simp, grind =]
theorem hyperbolicLaplacian_neg (u : E → F) (x : E) :
    hyperbolicLaplacian (-u) x = -hyperbolicLaplacian u x := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, congrFun laplacian_neg x, Pi.neg_apply,
    fderiv_neg, neg_apply, smul_neg, smul_neg, neg_add]

/-- Real scalar multiplication commutes unconditionally with `hyperbolicLaplacian`. -/
@[simp, grind =]
theorem hyperbolicLaplacian_smul (c : ℝ) (u : E → F) (x : E) :
    hyperbolicLaplacian (c • u) x = c • hyperbolicLaplacian u x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact hyperbolicLaplacian_comp_continuousLinearEquiv
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)) u x

/-- Additivity of `InnerProductSpace.hyperbolicLaplacian` on maps of class $C^2$ at `x`. -/
theorem hyperbolicLaplacian_add {u₁ u₂ : E → F} {x : E}
    (h₁ : ContDiffAt ℝ 2 u₁ x) (h₂ : ContDiffAt ℝ 2 u₂ x) :
    hyperbolicLaplacian (u₁ + u₂) x = hyperbolicLaplacian u₁ x + hyperbolicLaplacian u₂ x := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hyperbolicLaplacian_def,
    h₁.laplacian_add h₂,
    fderiv_add (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num)),
    add_apply, smul_add, smul_add]
  abel

/-- Subtraction law for `InnerProductSpace.hyperbolicLaplacian` on maps of class $C^2$ at `x`. -/
theorem hyperbolicLaplacian_sub {u₁ u₂ : E → F} {x : E}
    (h₁ : ContDiffAt ℝ 2 u₁ x) (h₂ : ContDiffAt ℝ 2 u₂ x) :
    hyperbolicLaplacian (u₁ - u₂) x = hyperbolicLaplacian u₁ x - hyperbolicLaplacian u₂ x := by
  have h₂' : ContDiffAt ℝ 2 (-u₂) x := h₂.neg
  rw [sub_eq_add_neg, hyperbolicLaplacian_add h₁ h₂', hyperbolicLaplacian_neg, sub_eq_add_neg]

/-- Filter-germ locality of `InnerProductSpace.hyperbolicLaplacian`. -/
theorem hyperbolicLaplacian_eventuallyEq_of_eventuallyEq {u₁ u₂ : E → F} {x : E}
    (h : u₁ =ᶠ[𝓝 x] u₂) : hyperbolicLaplacian u₁ =ᶠ[𝓝 x] hyperbolicLaplacian u₂ := by
  filter_upwards [laplacian_congr_nhds h, h.eventually_nhds] with y hΔ hy
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hΔ, Filter.EventuallyEq.fderiv_eq hy]

/-- Pointwise locality of `InnerProductSpace.hyperbolicLaplacian`. -/
theorem hyperbolicLaplacian_congr_nhds {u₁ u₂ : E → F} {x : E} (h : u₁ =ᶠ[𝓝 x] u₂) :
    hyperbolicLaplacian u₁ x = hyperbolicLaplacian u₂ x :=
  (hyperbolicLaplacian_eventuallyEq_of_eventuallyEq h).eq_of_nhds

/-- For a $C^2$ map on an open set $U$, `hyperbolicLaplacian u` is continuous on $U$. -/
theorem continuousOn_hyperbolicLaplacian {u : E → F} {U : Set E}
    (hu : ContDiffOn ℝ 2 u U) (hU : IsOpen U) : ContinuousOn (hyperbolicLaplacian u) U := by
  have hΔ : ContinuousOn (Δ u) U := hu.continuousOn_laplacian hU
  have hfd : ContinuousOn (fun x : E ↦ fderiv ℝ u x x) U :=
    (hu.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_id
  have hc1 : ContinuousOn (fun x : E ↦ (1 - ‖x‖ ^ 2) ^ 2) U := by fun_prop
  have hc2 : ContinuousOn
      (fun x : E ↦ 2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2)) U := by fun_prop
  exact (hc1.smul hΔ).add (hc2.smul hfd)

/-- For a globally $C^2$ map $u : E \to F$, `hyperbolicLaplacian u` is continuous. -/
theorem continuous_hyperbolicLaplacian {u : E → F} (hu : ContDiff ℝ 2 u) :
    Continuous (hyperbolicLaplacian u) :=
  continuousOn_univ.mp (continuousOn_hyperbolicLaplacian hu.contDiffOn isOpen_univ)

/-! ### Predicates `IsHyperbolicHarmonicAt`, `IsHyperbolicHarmonicOn`, `IsHyperbolicHarmonic` -/

/-- A map $u : E \to F$ is hyperbolic harmonic at $x \in E$ if it is $C^2$ at $x$ and
`hyperbolicLaplacian u` vanishes in a neighborhood of $x$. -/
def IsHyperbolicHarmonicAt (u : E → F) (x : E) : Prop :=
  ContDiffAt ℝ 2 u x ∧ hyperbolicLaplacian u =ᶠ[𝓝 x] 0

/-- Explicit defining formula for `InnerProductSpace.IsHyperbolicHarmonicAt`. -/
theorem isHyperbolicHarmonicAt_def (u : E → F) (x : E) :
    IsHyperbolicHarmonicAt u x = (ContDiffAt ℝ 2 u x ∧ hyperbolicLaplacian u =ᶠ[𝓝 x] 0) := rfl

@[simp, grind =]
theorem isHyperbolicHarmonicAt_iff {u : E → F} {x : E} :
    IsHyperbolicHarmonicAt u x ↔ ContDiffAt ℝ 2 u x ∧ hyperbolicLaplacian u =ᶠ[𝓝 x] 0 := Iff.rfl

/-- A map $u : E \to F$ is hyperbolic harmonic on $U \subseteq E$ if $u$ is $C^2$ on $U$ and
$\Delta_h u(x) = 0$ for every $x \in U$. -/
def IsHyperbolicHarmonicOn (u : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, hyperbolicLaplacian u x = 0

/-- Explicit defining formula for `InnerProductSpace.IsHyperbolicHarmonicOn`. -/
theorem isHyperbolicHarmonicOn_def (u : E → F) (U : Set E) :
    IsHyperbolicHarmonicOn u U = (ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, hyperbolicLaplacian u x = 0) := rfl

@[simp, grind =]
theorem isHyperbolicHarmonicOn_iff {u : E → F} {U : Set E} :
    IsHyperbolicHarmonicOn u U ↔ ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, hyperbolicLaplacian u x = 0 :=
  Iff.rfl

/-- A map $u : E \to F$ is hyperbolic harmonic (or $\mathcal{H}$-harmonic) if it is hyperbolic
harmonic on the open unit ball `Metric.ball (0 : E) 1`. -/
def IsHyperbolicHarmonic (u : E → F) : Prop := IsHyperbolicHarmonicOn u (ball (0 : E) 1)

/-- Explicit defining formula for `InnerProductSpace.IsHyperbolicHarmonic`. -/
theorem isHyperbolicHarmonic_def (u : E → F) :
    IsHyperbolicHarmonic u = IsHyperbolicHarmonicOn u (ball (0 : E) 1) := rfl

@[simp, grind =]
theorem isHyperbolicHarmonic_iff {u : E → F} :
    IsHyperbolicHarmonic u ↔
      ContDiffOn ℝ 2 u (ball (0 : E) 1) ∧ ∀ x ∈ ball (0 : E) 1, hyperbolicLaplacian u x = 0 :=
  Iff.rfl

/-- Germ congruence for `InnerProductSpace.IsHyperbolicHarmonicAt`. -/
theorem isHyperbolicHarmonicAt_congr_nhds {u₁ u₂ : E → F} {x : E} (h : u₁ =ᶠ[𝓝 x] u₂) :
    IsHyperbolicHarmonicAt u₁ x ↔ IsHyperbolicHarmonicAt u₂ x :=
  ⟨fun hu ↦ ⟨hu.1.congr_of_eventuallyEq h.symm,
      (hyperbolicLaplacian_eventuallyEq_of_eventuallyEq h.symm).trans hu.2⟩,
    fun hu ↦ ⟨hu.1.congr_of_eventuallyEq h,
      (hyperbolicLaplacian_eventuallyEq_of_eventuallyEq h).trans hu.2⟩⟩

/-- `IsHyperbolicHarmonicAt u x` propagates to a neighborhood of `x`. -/
theorem IsHyperbolicHarmonicAt.eventually {u : E → F} {x : E} (hu : IsHyperbolicHarmonicAt u x) :
    ∀ᶠ y in 𝓝 x, IsHyperbolicHarmonicAt u y := by
  filter_upwards [hu.1.eventually (by simp), hu.2.eventually_nhds] with y hy1 hy2
  exact ⟨hy1, hy2⟩

/-- The zero map is hyperbolic harmonic at every point. -/
theorem isHyperbolicHarmonicAt_zero (x : E) : IsHyperbolicHarmonicAt (0 : E → F) x :=
  ⟨contDiffAt_const, Eventually.of_forall hyperbolicLaplacian_zero⟩

/-- Every constant map is hyperbolic harmonic at every point. -/
theorem isHyperbolicHarmonicAt_const (c : F) (x : E) :
    IsHyperbolicHarmonicAt (fun _ : E ↦ c) x :=
  ⟨contDiffAt_const, Eventually.of_forall (hyperbolicLaplacian_const c)⟩

/-- Sums of maps hyperbolic harmonic at `x` are hyperbolic harmonic at `x`. -/
theorem IsHyperbolicHarmonicAt.add {u₁ u₂ : E → F} {x : E}
    (h₁ : IsHyperbolicHarmonicAt u₁ x) (h₂ : IsHyperbolicHarmonicAt u₂ x) :
    IsHyperbolicHarmonicAt (u₁ + u₂) x := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  filter_upwards [h₁.1.eventually (by simp), h₂.1.eventually (by simp), h₁.2, h₂.2] with y hc₁ hc₂
    hz₁ hz₂
  rw [hyperbolicLaplacian_add hc₁ hc₂, hz₁, hz₂, Pi.zero_apply, add_zero]

/-- Negation preserves `InnerProductSpace.IsHyperbolicHarmonicAt`. -/
theorem IsHyperbolicHarmonicAt.neg {u : E → F} {x : E} (hu : IsHyperbolicHarmonicAt u x) :
    IsHyperbolicHarmonicAt (-u) x :=
  ⟨hu.1.neg, hu.2.mono fun y hy ↦ by rw [hyperbolicLaplacian_neg, hy, Pi.zero_apply, neg_zero]⟩

/-- Differences of maps hyperbolic harmonic at `x` are hyperbolic harmonic at `x`. -/
theorem IsHyperbolicHarmonicAt.sub {u₁ u₂ : E → F} {x : E}
    (h₁ : IsHyperbolicHarmonicAt u₁ x) (h₂ : IsHyperbolicHarmonicAt u₂ x) :
    IsHyperbolicHarmonicAt (u₁ - u₂) x := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Real scalar multiples preserve `InnerProductSpace.IsHyperbolicHarmonicAt`. -/
theorem IsHyperbolicHarmonicAt.smul (c : ℝ) {u : E → F} {x : E}
    (hu : IsHyperbolicHarmonicAt u x) : IsHyperbolicHarmonicAt (c • u) x :=
  ⟨hu.1.const_smul c, hu.2.mono fun y hy ↦ by
    rw [hyperbolicLaplacian_smul, hy, Pi.zero_apply, smul_zero]⟩

/-- **Open-set germ equivalence**: on any open set $U \subseteq E$, `IsHyperbolicHarmonicOn u U`
is equivalent to `∀ x ∈ U, IsHyperbolicHarmonicAt u x`. -/
theorem isHyperbolicHarmonicOn_iff_forall_isHyperbolicHarmonicAt {u : E → F} {U : Set E}
    (hU : IsOpen U) : IsHyperbolicHarmonicOn u U ↔ ∀ x ∈ U, IsHyperbolicHarmonicAt u x := by
  refine ⟨?_, fun h ↦ ⟨fun x hx ↦ (h x hx).1.contDiffWithinAt,
    fun x hx ↦ (h x hx).2.eq_of_nhds⟩⟩
  intro hu x hx
  exact ⟨hu.1.contDiffAt (hU.mem_nhds hx),
    eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hu.2 y hy⟩

/-- Equivalence between `IsHyperbolicHarmonic u` and `∀ x ∈ ball (0 : E) 1,
IsHyperbolicHarmonicAt u x`. -/
theorem isHyperbolicHarmonic_iff_forall_isHyperbolicHarmonicAt {u : E → F} :
    IsHyperbolicHarmonic u ↔ ∀ x ∈ ball (0 : E) 1, IsHyperbolicHarmonicAt u x :=
  isHyperbolicHarmonicOn_iff_forall_isHyperbolicHarmonicAt isOpen_ball

theorem IsHyperbolicHarmonicOn.contDiffOn {u : E → F} {U : Set E}
    (hu : IsHyperbolicHarmonicOn u U) : ContDiffOn ℝ 2 u U := hu.1

/-- At any point `x` of an open set `U`, a map hyperbolic harmonic on `U` is `C^2` at `x`. -/
theorem IsHyperbolicHarmonicOn.contDiffAt {u : E → F} {U : Set E} (hU : IsOpen U)
    (hu : IsHyperbolicHarmonicOn u U) {x : E} (hx : x ∈ U) : ContDiffAt ℝ 2 u x :=
  hu.1.contDiffAt (hU.mem_nhds hx)

/-- At any point `x` of an open set `U`, a map hyperbolic harmonic on `U` is differentiable at
`x`. -/
theorem IsHyperbolicHarmonicOn.differentiableAt {u : E → F} {U : Set E} (hU : IsOpen U)
    (hu : IsHyperbolicHarmonicOn u U) {x : E} (hx : x ∈ U) : DifferentiableAt ℝ u x :=
  (hu.contDiffAt hU hx).differentiableAt (by norm_num)

theorem IsHyperbolicHarmonicOn.continuousOn {u : E → F} {U : Set E}
    (hu : IsHyperbolicHarmonicOn u U) : ContinuousOn u U := hu.1.continuousOn

theorem IsHyperbolicHarmonicOn.hyperbolicLaplacian_eq_zero {u : E → F} {U : Set E}
    (hu : IsHyperbolicHarmonicOn u U) {x : E} (hx : x ∈ U) : hyperbolicLaplacian u x = 0 :=
  hu.2 x hx

/-- Monotonicity of `InnerProductSpace.IsHyperbolicHarmonicOn` under set inclusion. -/
theorem IsHyperbolicHarmonicOn.mono {u : E → F} {U V : Set E}
    (hu : IsHyperbolicHarmonicOn u U) (hVU : V ⊆ U) : IsHyperbolicHarmonicOn u V :=
  ⟨hu.1.mono hVU, fun x hx ↦ hu.2 x (hVU hx)⟩

/-- Congruence of `InnerProductSpace.IsHyperbolicHarmonicOn` on an open set $U$. -/
theorem isHyperbolicHarmonicOn_congr {u₁ u₂ : E → F} {U : Set E} (hU : IsOpen U)
    (h : EqOn u₁ u₂ U) : IsHyperbolicHarmonicOn u₁ U ↔ IsHyperbolicHarmonicOn u₂ U := by
  rw [isHyperbolicHarmonicOn_iff_forall_isHyperbolicHarmonicAt hU,
    isHyperbolicHarmonicOn_iff_forall_isHyperbolicHarmonicAt hU]
  exact forall₂_congr fun x hx ↦
    isHyperbolicHarmonicAt_congr_nhds (eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ h hy)

/-- The zero map is hyperbolic harmonic on every set. -/
theorem isHyperbolicHarmonicOn_zero (U : Set E) : IsHyperbolicHarmonicOn (0 : E → F) U :=
  ⟨contDiffOn_const, fun x _ ↦ hyperbolicLaplacian_zero x⟩

/-- Every constant map is hyperbolic harmonic on every set. -/
theorem isHyperbolicHarmonicOn_const (c : F) (U : Set E) :
    IsHyperbolicHarmonicOn (fun _ : E ↦ c) U :=
  ⟨contDiffOn_const, fun x _ ↦ hyperbolicLaplacian_const c x⟩

/-- Sums of hyperbolic harmonic maps on an open set $U$ are hyperbolic harmonic on $U$. -/
theorem IsHyperbolicHarmonicOn.add {u₁ u₂ : E → F} {U : Set E} (hU : IsOpen U)
    (h₁ : IsHyperbolicHarmonicOn u₁ U) (h₂ : IsHyperbolicHarmonicOn u₂ U) :
    IsHyperbolicHarmonicOn (u₁ + u₂) U :=
  ⟨h₁.1.add h₂.1, fun x hx ↦ by
    rw [hyperbolicLaplacian_add (h₁.contDiffAt hU hx) (h₂.contDiffAt hU hx),
      h₁.2 x hx, h₂.2 x hx, add_zero]⟩

/-- Negation preserves `InnerProductSpace.IsHyperbolicHarmonicOn`. -/
theorem IsHyperbolicHarmonicOn.neg {u : E → F} {U : Set E}
    (hu : IsHyperbolicHarmonicOn u U) : IsHyperbolicHarmonicOn (-u) U :=
  ⟨hu.1.neg, fun x hx ↦ by rw [hyperbolicLaplacian_neg, hu.2 x hx, neg_zero]⟩

/-- Differences of hyperbolic harmonic maps on an open set $U$ are hyperbolic harmonic on $U$. -/
theorem IsHyperbolicHarmonicOn.sub {u₁ u₂ : E → F} {U : Set E} (hU : IsOpen U)
    (h₁ : IsHyperbolicHarmonicOn u₁ U) (h₂ : IsHyperbolicHarmonicOn u₂ U) :
    IsHyperbolicHarmonicOn (u₁ - u₂) U := by rw [sub_eq_add_neg]; exact h₁.add hU h₂.neg

/-- Real scalar multiples preserve `InnerProductSpace.IsHyperbolicHarmonicOn`. -/
theorem IsHyperbolicHarmonicOn.smul (c : ℝ) {u : E → F} {U : Set E}
    (hu : IsHyperbolicHarmonicOn u U) : IsHyperbolicHarmonicOn (c • u) U :=
  ⟨contDiffOn_const.smul hu.1, fun x hx ↦ by rw [hyperbolicLaplacian_smul, hu.2 x hx, smul_zero]⟩

theorem IsHyperbolicHarmonic.contDiffOn {u : E → F} (hu : IsHyperbolicHarmonic u) :
    ContDiffOn ℝ 2 u (ball (0 : E) 1) := hu.1

/-- A hyperbolic harmonic map on `ball (0 : E) 1` is $C^2$ at every `x ∈ ball (0 : E) 1`. -/
theorem IsHyperbolicHarmonic.contDiffAt {u : E → F} (hu : IsHyperbolicHarmonic u) {x : E}
    (hx : x ∈ ball (0 : E) 1) : ContDiffAt ℝ 2 u x :=
  IsHyperbolicHarmonicOn.contDiffAt isOpen_ball hu hx

/-- A hyperbolic harmonic map on `ball (0 : E) 1` is differentiable at `x ∈ ball (0 : E) 1`. -/
theorem IsHyperbolicHarmonic.differentiableAt {u : E → F} (hu : IsHyperbolicHarmonic u) {x : E}
    (hx : x ∈ ball (0 : E) 1) : DifferentiableAt ℝ u x :=
  IsHyperbolicHarmonicOn.differentiableAt isOpen_ball hu hx

theorem IsHyperbolicHarmonic.continuousOn {u : E → F} (hu : IsHyperbolicHarmonic u) :
    ContinuousOn u (ball (0 : E) 1) := hu.1.continuousOn

theorem IsHyperbolicHarmonic.hyperbolicLaplacian_eq_zero {u : E → F} (hu : IsHyperbolicHarmonic u)
    {x : E} (hx : x ∈ ball (0 : E) 1) : hyperbolicLaplacian u x = 0 := hu.2 x hx

/-- Congruence of `InnerProductSpace.IsHyperbolicHarmonic` on the open unit ball. -/
theorem isHyperbolicHarmonic_congr {u₁ u₂ : E → F} (h : EqOn u₁ u₂ (ball (0 : E) 1)) :
    IsHyperbolicHarmonic u₁ ↔ IsHyperbolicHarmonic u₂ := isHyperbolicHarmonicOn_congr isOpen_ball h

/-- The zero map is hyperbolic harmonic on the open unit ball. -/
theorem isHyperbolicHarmonic_zero : IsHyperbolicHarmonic (0 : E → F) :=
  isHyperbolicHarmonicOn_zero (ball (0 : E) 1)

/-- Every constant map is hyperbolic harmonic on the open unit ball. -/
theorem isHyperbolicHarmonic_const (c : F) : IsHyperbolicHarmonic (fun _ : E ↦ c) :=
  isHyperbolicHarmonicOn_const c (ball (0 : E) 1)

/-- Sums of hyperbolic harmonic maps on the open unit ball are hyperbolic harmonic. -/
theorem IsHyperbolicHarmonic.add {u₁ u₂ : E → F}
    (h₁ : IsHyperbolicHarmonic u₁) (h₂ : IsHyperbolicHarmonic u₂) :
    IsHyperbolicHarmonic (u₁ + u₂) := IsHyperbolicHarmonicOn.add isOpen_ball h₁ h₂

/-- Negation preserves `InnerProductSpace.IsHyperbolicHarmonic`. -/
theorem IsHyperbolicHarmonic.neg {u : E → F} (hu : IsHyperbolicHarmonic u) :
    IsHyperbolicHarmonic (-u) := IsHyperbolicHarmonicOn.neg hu

/-- Differences of hyperbolic harmonic maps on the open unit ball are hyperbolic harmonic. -/
theorem IsHyperbolicHarmonic.sub {u₁ u₂ : E → F}
    (h₁ : IsHyperbolicHarmonic u₁) (h₂ : IsHyperbolicHarmonic u₂) :
    IsHyperbolicHarmonic (u₁ - u₂) := IsHyperbolicHarmonicOn.sub isOpen_ball h₁ h₂

/-- Real scalar multiples preserve `InnerProductSpace.IsHyperbolicHarmonic`. -/
theorem IsHyperbolicHarmonic.smul (c : ℝ) {u : E → F} (hu : IsHyperbolicHarmonic u) :
    IsHyperbolicHarmonic (c • u) := IsHyperbolicHarmonicOn.smul c hu

/-! ### Dimension `n = 2` Coincidence and Higher-Dimensional Separation Witnesses -/

/-- In real dimension $\dim_{\mathbb{R}} E = 2$, $\Delta_h u(x) = (1 - \|x\|^2)^2 \bullet
\Delta u(x)$. -/
theorem hyperbolicLaplacian_of_finrank_eq_two (hd : Module.finrank ℝ E = 2) (u : E → F) (x : E) :
    hyperbolicLaplacian u x = (1 - ‖x‖ ^ 2) ^ 2 • Δ u x := by
  rw [hyperbolicLaplacian_def, hd]; norm_num

/-- In real dimension $\dim_{\mathbb{R}} E = 2$, at any $x \in \mathrm{ball}(0, 1)$,
`IsHyperbolicHarmonicAt u x` is equivalent to `HarmonicAt u x`. -/
theorem isHyperbolicHarmonicAt_iff_harmonicAt_of_finrank_eq_two (hd : Module.finrank ℝ E = 2)
    {u : E → F} {x : E} (hx : x ∈ ball (0 : E) 1) :
    IsHyperbolicHarmonicAt u x ↔ HarmonicAt u x := by
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hx, h] with y hy hzero
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have hc : (1 - ‖y‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith [norm_nonneg y])
    rw [hyperbolicLaplacian_of_finrank_eq_two hd] at hzero
    exact (smul_eq_zero_iff_right hc).mp hzero
  · filter_upwards [h] with y hy
    rw [hyperbolicLaplacian_of_finrank_eq_two hd, hy, Pi.zero_apply, smul_zero]

/-- **Dimension-$2$ coincidence on open subsets**: when $\dim_{\mathbb{R}} E = 2$, for every open
$U \subseteq \mathrm{ball}(0, 1)$, `IsHyperbolicHarmonicOn u U ↔ HarmonicOnNhd u U`. -/
theorem isHyperbolicHarmonicOn_iff_harmonicOnNhd_of_finrank_eq_two (hd : Module.finrank ℝ E = 2)
    {u : E → F} {U : Set E} (hU_open : IsOpen U) (hU_sub : U ⊆ ball (0 : E) 1) :
    IsHyperbolicHarmonicOn u U ↔ HarmonicOnNhd u U := by
  rw [isHyperbolicHarmonicOn_iff_forall_isHyperbolicHarmonicAt hU_open]
  exact forall₂_congr fun x hx ↦
    isHyperbolicHarmonicAt_iff_harmonicAt_of_finrank_eq_two hd (hU_sub hx)

/-- **Dimension-$2$ coincidence on the unit ball**: when $\dim_{\mathbb{R}} E = 2$,
`IsHyperbolicHarmonic u ↔ HarmonicOnNhd u (ball (0 : E) 1)`. -/
theorem isHyperbolicHarmonic_iff_harmonicOnNhd_of_finrank_eq_two (hd : Module.finrank ℝ E = 2)
    {u : E → F} : IsHyperbolicHarmonic u ↔ HarmonicOnNhd u (ball (0 : E) 1) :=
  isHyperbolicHarmonicOn_iff_harmonicOnNhd_of_finrank_eq_two hd isOpen_ball Subset.rfl

/-- Explicit formula for the hyperbolic Laplacian of $x \mapsto \|x\|^2$:
$\Delta_h(\|\cdot\|^2)(x) = 2(1 - \|x\|^2)(\dim_{\mathbb{R}} E + (\dim_{\mathbb{R}} E - 4)\|x\|^2)$.
-/
@[simp]
theorem hyperbolicLaplacian_norm_sq (x : E) :
    hyperbolicLaplacian (fun y : E ↦ ‖y‖ ^ 2) x =
      2 * (1 - ‖x‖ ^ 2) *
        ((Module.finrank ℝ E : ℝ) + ((Module.finrank ℝ E : ℝ) - 4) * ‖x‖ ^ 2) := by
  have hfd : fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) x = 2 • innerSL ℝ x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv
  rw [hyperbolicLaplacian_def, TauCeti.laplacian_norm_sq, hfd]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Non-vacuity / separation witness: in every positive dimension $\dim_{\mathbb{R}} E \ge 1$ (in
particular $\dim_{\mathbb{R}} E \ge 3$), $x \mapsto \|x\|^2$ is not hyperbolic harmonic. -/
theorem not_isHyperbolicHarmonic_norm_sq (hd : 1 ≤ Module.finrank ℝ E) :
    ¬ IsHyperbolicHarmonic (fun x : E ↦ ‖x‖ ^ 2) := by
  intro h
  have h0 := h.hyperbolicLaplacian_eq_zero (mem_ball_self zero_lt_one)
  rw [hyperbolicLaplacian_norm_sq, norm_zero] at h0
  have hn : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  linarith

/-- Explicit formula for the hyperbolic Laplacian of a continuous linear map:
$\Delta_h L(x) = 2(\dim_{\mathbb{R}} E - 2)(1 - \|x\|^2) \bullet L(x)$. -/
@[simp]
theorem hyperbolicLaplacian_continuousLinearMap (L : E →L[ℝ] F) (x : E) :
    hyperbolicLaplacian L x =
      (2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2)) • L x := by
  have hΔ : Δ (fun y : E ↦ L y) x = 0 := by
    have hfd1 : fderiv ℝ (fun y : E ↦ L y) = fun _ : E ↦ L := funext fun _ ↦ L.fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ (fun y : E ↦ L y)) x = 0 := by
      rw [hfd1]; exact (hasFDerivAt_const L x).fderiv
    rw [TauCeti.laplacian_eq_traceL, hfd2, map_zero]
  rw [hyperbolicLaplacian_def, hΔ, smul_zero, zero_add, L.fderiv]

/-- Positive witness in dimension $2$: when $\dim_{\mathbb{R}} E = 2$, every continuous linear map
$L : E \to F$ is hyperbolic harmonic on the unit ball. -/
theorem isHyperbolicHarmonic_continuousLinearMap_of_finrank_eq_two (hd : Module.finrank ℝ E = 2)
    (L : E →L[ℝ] F) : IsHyperbolicHarmonic L := by
  refine ⟨L.contDiff.contDiffOn, fun x _ ↦ ?_⟩
  rw [hyperbolicLaplacian_continuousLinearMap, hd]; norm_num

/-- Sharpness witness in dimension $\dim_{\mathbb{R}} E \neq 2$ (in particular
$\dim_{\mathbb{R}} E \ge 3$): every nonzero continuous linear map $L : E \to F$ is Euclidean
harmonic ($\Delta L = 0$) yet fails to be hyperbolic harmonic on the unit ball. -/
theorem not_isHyperbolicHarmonic_continuousLinearMap_of_finrank_ne_two
    (hd : Module.finrank ℝ E ≠ 2) {L : E →L[ℝ] F} (hL : L ≠ 0) :
    ¬ IsHyperbolicHarmonic L := by
  intro hh
  obtain ⟨v, hv⟩ : ∃ v : E, L v ≠ 0 := by
    by_contra! hall; exact hL (ContinuousLinearMap.ext hall)
  set x : E := ((2 * (‖v‖ + 1))⁻¹ : ℝ) • v
  have hpos : 0 < 2 * (‖v‖ + 1) := by positivity
  have hx_norm : ‖x‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_lt_iff₀ hpos]
    linarith [norm_nonneg v]
  have hzero := hh.hyperbolicLaplacian_eq_zero (mem_ball_zero_iff.mpr hx_norm)
  rw [hyperbolicLaplacian_continuousLinearMap, map_smul, smul_smul] at hzero
  have h1 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
  have h2 : 1 - ‖x‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x]
  have hcoeff :
      2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2) * (2 * (‖v‖ + 1))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2) (inv_ne_zero hpos.ne')
  exact hv ((smul_eq_zero_iff_right hcoeff).mp hzero)

end DefAndLinearity

/-! ### 2. Origin Reduction, Möbius & Orthogonal Covariance, Linear Commutation & Kernel -/

section InvarianceAndCovariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Origin reduction to the Euclidean Laplacian**: for every $x \in E$ and every map $u : E \to F$
that is $C^2$ at $x$, $\Delta_h u(x) = \Delta(u \circ \varphi_x)(0)$. -/
theorem hyperbolicLaplacian_eq_laplacian_comp_realBallMobius_zero {u : E → F} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    hyperbolicLaplacian u x = Δ (u ∘ realBallMobius x) 0 :=
  (laplacian_comp_realBallMobius_zero hu).symm

/-- **Origin pullback identity for $\Delta_h$**: for every $x \in E$ and every map $u : E \to F$
that is $C^2$ at $x$, $\Delta_h(u \circ \varphi_x)(0) = \Delta_h u(x)$. -/
theorem hyperbolicLaplacian_comp_realBallMobius_zero {u : E → F} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    hyperbolicLaplacian (u ∘ realBallMobius x) 0 = hyperbolicLaplacian u x := by
  rw [hyperbolicLaplacian_zero_pt, hyperbolicLaplacian_eq_laplacian_comp_realBallMobius_zero hu]

/-- **Orthogonal covariance of `hyperbolicLaplacian`**: for every linear isometric equivalence
$V : E \simeq_{\ell i} E'$, map $u : E' \to F$, and $x \in E$,
$\Delta_h(u \circ V)(x) = \Delta_h u(V x)$. -/
@[simp, grind =]
theorem hyperbolicLaplacian_comp_linearIsometryEquiv (V : E ≃ₗᵢ[ℝ] E') (u : E' → F) (x : E) :
    hyperbolicLaplacian (u ∘ V) x = hyperbolicLaplacian u (V x) := by
  have hfd : fderiv ℝ (u ∘ V) x x = fderiv ℝ u (V x) (V x) := by
    by_cases hu : DifferentiableAt ℝ u (V x)
    · have hV : HasFDerivAt (V : E → E') V.toLinearIsometry.toContinuousLinearMap x :=
        V.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
      rw [fderiv_comp x hu hV.differentiableAt, hV.fderiv]; rfl
    · have huv : ¬ DifferentiableAt ℝ (u ∘ V) x := fun h ↦ by
        have h1 : DifferentiableAt ℝ (u ∘ V) (V.symm (V x)) := by rwa [V.symm_apply_apply]
        have hcomp := h1.comp (V x) V.symm.differentiableAt
        have heq : (u ∘ V) ∘ V.symm = u := funext fun y ↦ by simp
        rw [heq] at hcomp; exact hu hcomp
      rw [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt huv]; simp
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, V.norm_map, V.toLinearEquiv.finrank_eq,
    congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right V u) x, Function.comp_apply, hfd]

/-- Germ equivalence of `IsHyperbolicHarmonicAt` under a linear isometric equivalence. -/
theorem isHyperbolicHarmonicAt_comp_linearIsometryEquiv_iff (V : E ≃ₗᵢ[ℝ] E')
    {u : E' → F} {x : E} :
    IsHyperbolicHarmonicAt (u ∘ V) x ↔ IsHyperbolicHarmonicAt u (V x) := by
  have hcd : ContDiffAt ℝ 2 (u ∘ V) x ↔ ContDiffAt ℝ 2 u (V x) := by
    simpa using V.toContinuousLinearEquiv.contDiffAt_comp_iff (f := u) (n := 2) (x := V x)
  have hlap : (hyperbolicLaplacian (u ∘ V) =ᶠ[𝓝 x] 0) ↔
      (hyperbolicLaplacian u =ᶠ[𝓝 (V x)] 0) := by
    rw [funext (hyperbolicLaplacian_comp_linearIsometryEquiv V u)]
    change (hyperbolicLaplacian u ∘ V.toHomeomorph =ᶠ[𝓝 x] (0 : E' → F) ∘ V.toHomeomorph) ↔
      (hyperbolicLaplacian u =ᶠ[𝓝 (V.toHomeomorph x)] (0 : E' → F))
    rw [← V.toHomeomorph.map_nhds_eq x]
    exact (Filter.eventuallyEq_map (f := 𝓝 x) (m := V.toHomeomorph)
      (f₁ := hyperbolicLaplacian u) (f₂ := (0 : E' → F))).symm
  exact and_congr hcd hlap

/-- Setwise equivalence of `IsHyperbolicHarmonicOn` under a linear isometric equivalence. -/
theorem isHyperbolicHarmonicOn_comp_linearIsometryEquiv_iff (V : E ≃ₗᵢ[ℝ] E')
    {u : E' → F} {U : Set E'} :
    IsHyperbolicHarmonicOn (u ∘ V) (V ⁻¹' U) ↔ IsHyperbolicHarmonicOn u U := by
  constructor
  · intro h
    refine ⟨?_, fun y hy ↦ ?_⟩
    · have hc := h.1.comp V.symm.toContinuousLinearEquiv.contDiff.contDiffOn
        (fun y hy ↦ by simpa [mem_preimage] using hy)
      simpa [Function.comp_def] using hc
    · have hz := h.2 (V.symm y) (by simpa [mem_preimage] using hy)
      rwa [hyperbolicLaplacian_comp_linearIsometryEquiv, V.apply_symm_apply] at hz
  · intro h
    refine ⟨h.1.comp V.toContinuousLinearEquiv.contDiff.contDiffOn (mapsTo_preimage V U),
      fun x hx ↦ ?_⟩
    rw [hyperbolicLaplacian_comp_linearIsometryEquiv]; exact h.2 (V x) hx

/-- Precomposition with a linear isometric equivalence preserves `IsHyperbolicHarmonic`. -/
theorem IsHyperbolicHarmonic.comp_linearIsometryEquiv (V : E ≃ₗᵢ[ℝ] E') {u : E' → F}
    (hu : IsHyperbolicHarmonic u) : IsHyperbolicHarmonic (u ∘ V) := by
  have hpre : V ⁻¹' ball (0 : E') 1 = ball (0 : E) 1 := by ext x; simp
  rw [isHyperbolicHarmonic_def, ← hpre]
  exact (isHyperbolicHarmonicOn_comp_linearIsometryEquiv_iff V).mpr hu

/-- `u ∘ V` is hyperbolic harmonic on the unit ball if and only if `u` is. -/
theorem isHyperbolicHarmonic_comp_linearIsometryEquiv_iff (V : E ≃ₗᵢ[ℝ] E') {u : E' → F} :
    IsHyperbolicHarmonic (u ∘ V) ↔ IsHyperbolicHarmonic u :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_linearIsometryEquiv V.symm,
    fun h ↦ h.comp_linearIsometryEquiv V⟩

/-- **Möbius covariance of `hyperbolicLaplacian`**: for all $a, z \in \mathrm{ball}(0, 1)$ and every
map $u : E \to F$ that is $C^2$ at $\varphi_a(z)$,
$\Delta_h(u \circ \varphi_a)(z) = \Delta_h u(\varphi_a(z))$. -/
theorem hyperbolicLaplacian_comp_realBallMobius {a z : E}
    (ha : a ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1) {u : E → F}
    (hu : ContDiffAt ℝ 2 u (realBallMobius a z)) :
    hyperbolicLaplacian (u ∘ realBallMobius a) z = hyperbolicLaplacian u (realBallMobius a z) := by
  set b : E := realBallMobius a z
  have hua : ContDiffAt ℝ 2 (u ∘ realBallMobius a) z :=
    hu.comp z (contDiffAt_realBallMobius ha (ball_subset_closedBall hz))
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_realBallMobius_comp ha hz
  have hev : (u ∘ realBallMobius a) ∘ realBallMobius z =ᶠ[𝓝 (0 : E)]
      (u ∘ realBallMobius b) ∘ U :=
    eventually_of_mem (closedBall_mem_nhds (0 : E) zero_lt_one) fun w hw ↦ by
      simp only [Function.comp_apply, hU w hw, b]
  calc
    hyperbolicLaplacian (u ∘ realBallMobius a) z
      = Δ ((u ∘ realBallMobius a) ∘ realBallMobius z) 0 :=
          hyperbolicLaplacian_eq_laplacian_comp_realBallMobius_zero hua
    _ = Δ ((u ∘ realBallMobius b) ∘ U) 0 := (laplacian_congr_nhds hev).eq_of_nhds
    _ = Δ (u ∘ realBallMobius b) (U 0) :=
          congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right U (u ∘ realBallMobius b)) 0
    _ = Δ (u ∘ realBallMobius b) 0 := by rw [map_zero]
    _ = hyperbolicLaplacian u b :=
          (hyperbolicLaplacian_eq_laplacian_comp_realBallMobius_zero hu).symm

/-- Germ equivalence of `IsHyperbolicHarmonicAt` under `realBallMobius a` for
$a, z \in \mathrm{ball}(0, 1)$. -/
theorem isHyperbolicHarmonicAt_comp_realBallMobius_iff {a z : E}
    (ha : a ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1) {u : E → F} :
    IsHyperbolicHarmonicAt (u ∘ realBallMobius a) z ↔
      IsHyperbolicHarmonicAt u (realBallMobius a z) := by
  have haux : ∀ {p q : E} (hp : p ∈ ball (0 : E) 1) (hq : q ∈ ball (0 : E) 1) {v : E → F},
      IsHyperbolicHarmonicAt v (realBallMobius p q) →
        IsHyperbolicHarmonicAt (v ∘ realBallMobius p) q := by
    intro p q hp hq v hv
    have hφ_cd : ContDiffAt ℝ 2 (realBallMobius p) q :=
      contDiffAt_realBallMobius hp (ball_subset_closedBall hq)
    refine ⟨hv.1.comp q hφ_cd, ?_⟩
    have htend := hφ_cd.continuousAt.tendsto
    filter_upwards [isOpen_ball.mem_nhds hq, htend.eventually (hv.1.eventually (by simp)),
      htend.eventually hv.2] with w hw hvw_cd hvw_zero
    rw [hyperbolicLaplacian_comp_realBallMobius hp hw hvw_cd]; exact hvw_zero
  constructor
  · intro h
    have hb : realBallMobius a z ∈ ball (0 : E) 1 := mapsTo_ball_realBallMobius ha hz
    have hinv : realBallMobius a (realBallMobius a z) = z :=
      realBallMobius_realBallMobius ha (ball_subset_closedBall hz)
    refine (isHyperbolicHarmonicAt_congr_nhds ?_).mp
      (haux ha hb (v := u ∘ realBallMobius a) (by rwa [hinv]))
    filter_upwards [isOpen_ball.mem_nhds hb] with w hw
    simp [Function.comp_apply, realBallMobius_realBallMobius ha (ball_subset_closedBall hw)]
  · exact haux ha hz

/-- **Möbius invariance of hyperbolic harmonicity**: for every $a \in \mathrm{ball}(0, 1)$, if $u$
is hyperbolic harmonic on the unit ball, then so is $u \circ \varphi_a$. -/
theorem IsHyperbolicHarmonic.comp_realBallMobius {a : E} (ha : a ∈ ball (0 : E) 1)
    {u : E → F} (hu : IsHyperbolicHarmonic u) :
    IsHyperbolicHarmonic (u ∘ realBallMobius a) := by
  have hφ : ContDiffOn ℝ 2 (realBallMobius a) (ball (0 : E) 1) :=
    (contDiffOn_realBallMobius_closedBall ha).mono ball_subset_closedBall
  refine ⟨hu.1.comp hφ (mapsTo_ball_realBallMobius ha), fun z hz ↦ ?_⟩
  have hbz : realBallMobius a z ∈ ball (0 : E) 1 := mapsTo_ball_realBallMobius ha hz
  rw [hyperbolicLaplacian_comp_realBallMobius ha hz (hu.contDiffAt hbz),
    hu.hyperbolicLaplacian_eq_zero hbz]

/-- For $a \in \mathrm{ball}(0, 1)$, `u ∘ realBallMobius a` is hyperbolic harmonic on the unit ball
if and only if `u` is. -/
theorem isHyperbolicHarmonic_comp_realBallMobius_iff {a : E} (ha : a ∈ ball (0 : E) 1)
    {u : E → F} : IsHyperbolicHarmonic (u ∘ realBallMobius a) ↔ IsHyperbolicHarmonic u := by
  refine ⟨fun h ↦ (isHyperbolicHarmonic_congr fun z hz ↦ ?_).mp (h.comp_realBallMobius ha),
    fun h ↦ h.comp_realBallMobius ha⟩
  simp [Function.comp_apply, realBallMobius_realBallMobius ha (ball_subset_closedBall hz)]

/-- **Commutation with continuous linear maps**: for every $L : F \to L[\mathbb{R}] G$ and every
map $u : E \to F$ that is $C^2$ at $x$, $\Delta_h(L \circ u)(x) = L(\Delta_h u(x))$. -/
theorem hyperbolicLaplacian_comp_continuousLinearMap (L : F →L[ℝ] G) {u : E → F} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    hyperbolicLaplacian (L ∘ u) x = L (hyperbolicLaplacian u x) := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hu.laplacian_CLM_comp_left,
    Function.comp_apply, fderiv_comp x L.differentiableAt (hu.differentiableAt (by norm_num)),
    L.fderiv, ContinuousLinearMap.comp_apply, map_add, map_smul, map_smul]

/-- Postcomposition with a continuous linear map preserves `IsHyperbolicHarmonicAt`. -/
theorem IsHyperbolicHarmonicAt.comp_continuousLinearMap {u : E → F} {x : E}
    (hu : IsHyperbolicHarmonicAt u x) (L : F →L[ℝ] G) :
    IsHyperbolicHarmonicAt (L ∘ u) x := by
  refine ⟨hu.1.continuousLinearMap_comp L, ?_⟩
  filter_upwards [hu.1.eventually (by simp), hu.2] with y hy_cd hy_zero
  rw [hyperbolicLaplacian_comp_continuousLinearMap L hy_cd, hy_zero, Pi.zero_apply, map_zero]
  rfl

/-- Postcomposition with a continuous linear map preserves `IsHyperbolicHarmonicOn` on open sets. -/
theorem IsHyperbolicHarmonicOn.comp_continuousLinearMap {u : E → F} {U : Set E} (hU : IsOpen U)
    (hu : IsHyperbolicHarmonicOn u U) (L : F →L[ℝ] G) :
    IsHyperbolicHarmonicOn (L ∘ u) U :=
  ⟨L.contDiff.comp_contDiffOn hu.1, fun x hx ↦ by
    rw [hyperbolicLaplacian_comp_continuousLinearMap L (hu.contDiffAt hU hx),
      hu.2 x hx, map_zero]⟩

/-- Postcomposition with a continuous linear map preserves `IsHyperbolicHarmonic`. -/
theorem IsHyperbolicHarmonic.comp_continuousLinearMap {u : E → F}
    (hu : IsHyperbolicHarmonic u) (L : F →L[ℝ] G) : IsHyperbolicHarmonic (L ∘ u) :=
  IsHyperbolicHarmonicOn.comp_continuousLinearMap isOpen_ball hu L

/-- Inner-product projection on the right: if $u : E \to H$ is hyperbolic harmonic into a real inner
product space $H$, then $x \mapsto \langle \theta, u(x)\rangle$ is hyperbolic harmonic. -/
theorem IsHyperbolicHarmonic.inner_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : E → H} (hu : IsHyperbolicHarmonic u) (θ : H) :
    IsHyperbolicHarmonic (fun x : E ↦ ⟪θ, u x⟫) :=
  hu.comp_continuousLinearMap (innerSL ℝ θ)

/-- Inner-product projection on the left: if $u : E \to H$ is hyperbolic harmonic into a real inner
product space $H$, then $x \mapsto \langle u(x), \theta\rangle$ is hyperbolic harmonic. -/
theorem IsHyperbolicHarmonic.inner_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : E → H} (hu : IsHyperbolicHarmonic u) (θ : H) :
    IsHyperbolicHarmonic (fun x : E ↦ ⟪u x, θ⟫) := by
  have heq : (fun x : E ↦ ⟪u x, θ⟫) = fun x : E ↦ ⟪θ, u x⟫ :=
    funext fun x ↦ real_inner_comm θ (u x)
  rw [heq]; exact hu.inner_right θ

end InvarianceAndCovariance

/-! ### Hyperbolic Poisson Kernel Smoothness and Harmonicity -/

section HyperbolicPoissonKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In positive dimension $n = \dim_{\mathbb{R}} E \ge 1$, the hyperbolic Poisson kernel
`genPoissonKernel (n - 1) (n - 1) x y` equals `((1 - ‖x‖ ^ 2) / ‖x - y‖ ^ 2) ^ (n - 1)`. -/
theorem genPoissonKernel_hyperbolic_eq_pow
    (hd : 1 ≤ Module.finrank ℝ E) (x y : E) :
    genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1) x y =
      ((1 - ‖x‖ ^ 2) / ‖x - y‖ ^ 2) ^ (Module.finrank ℝ E - 1) := by
  have hcast : ((Module.finrank ℝ E : ℝ) - 1) = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [genPoissonKernel_def, hcast, Real.rpow_natCast,
    Real.rpow_mul (norm_nonneg (x - y)), Real.rpow_two, Real.rpow_natCast, div_pow]

/-- Smoothness (`ContDiffAt ℝ k`) of `w ↦ genPoissonKernel α β w y` at `x ∈ ball (0 : E) 1` for
`y ∈ sphere (0 : E) 1`. -/
theorem contDiffAt_genPoissonKernel (α β : ℝ) {k : WithTop ℕ∞} {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) :
    ContDiffAt ℝ k (fun w : E ↦ genPoissonKernel α β w y) x := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have h1_ne : 1 - ‖x‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x]
  have h2_pos : 0 < ‖x - y‖ := by
    have hle : 1 - ‖x‖ ≤ ‖x - y‖ := by
      simpa only [hy1, norm_sub_rev] using norm_sub_norm_le y x
    linarith
  have hfun : (fun w : E ↦ genPoissonKernel α β w y) =
      fun w : E ↦ (1 - ‖w‖ ^ 2) ^ α * (‖w - y‖ ^ 2) ^ (-β) := by
    ext w
    rw [genPoissonKernel_def, div_eq_mul_inv, Real.rpow_mul (norm_nonneg (w - y)),
      Real.rpow_two, Real.rpow_neg (sq_nonneg ‖w - y‖)]
  rw [hfun]
  have hc1 : ContDiffAt ℝ k (fun w : E ↦ 1 - ‖w‖ ^ 2) x :=
    contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
  have hc2 : ContDiffAt ℝ k (fun w : E ↦ ‖w - y‖ ^ 2) x :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  exact (hc1.rpow_const_of_ne h1_ne).mul (hc2.rpow_const_of_ne (pow_ne_zero 2 h2_pos.ne'))

/-- Smoothness (`ContDiffOn ℝ k`) of `x ↦ genPoissonKernel α β x y` on `ball (0 : E) 1` for
`y ∈ sphere (0 : E) 1`. -/
theorem contDiffOn_genPoissonKernel (α β : ℝ) {k : WithTop ℕ∞} {y : E}
    (hy : y ∈ sphere (0 : E) 1) :
    ContDiffOn ℝ k (fun x : E ↦ genPoissonKernel α β x y) (ball (0 : E) 1) :=
  fun _ hx ↦ (contDiffAt_genPoissonKernel α β hx hy).contDiffWithinAt

private lemma deriv_pow_one (k : ℕ) : deriv (fun t : ℝ ↦ t ^ k) 1 = (k : ℝ) := by
  rw [(hasDerivAt_pow k (1 : ℝ)).deriv, one_pow, mul_one]

private lemma deriv_deriv_pow_one (k : ℕ) :
    deriv (deriv fun t : ℝ ↦ t ^ k) 1 = (k : ℝ) * ((k : ℝ) - 1) := by
  rcases k with _ | _ | m
  · simp
  · simp
  · have hd1 : deriv (fun t : ℝ ↦ t ^ (m + 2)) =
        fun t : ℝ ↦ ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) :=
      funext fun t ↦ (hasDerivAt_pow (m + 2) t).deriv
    rw [hd1, ((hasDerivAt_pow (m + 1) (1 : ℝ)).const_mul ((m + 2 : ℕ) : ℝ)).deriv, one_pow,
      mul_one]
    push_cast; ring

private lemma laplacian_hyperbolicKernelPow_zero [FiniteDimensional ℝ E]
    (hd : 1 ≤ Module.finrank ℝ E) {η : E} (hη : ‖η‖ = 1) :
    Δ (fun w : E ↦ (((1 - ‖w‖ ^ 2) / ‖w - η‖ ^ 2) ^ (Module.finrank ℝ E - 1) : ℝ)) 0 = 0 := by
  set k : ℕ := Module.finrank ℝ E - 1
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hnk : n = (k : ℝ) + 1 := by
    have hk : (k : ℝ) = n - 1 := by dsimp only [k, n]; rw [Nat.cast_sub hd, Nat.cast_one]
    linarith
  set f : E → ℝ := fun w ↦ 1 - ‖w‖ ^ 2
  set p : E → ℝ := fun w ↦ ‖w - η‖ ^ 2
  set g : E → ℝ := (fun t : ℝ ↦ t⁻¹) ∘ p
  set q : E → ℝ := fun w ↦ f w * g w
  set F : ℝ → ℝ := fun t ↦ t ^ k
  have hFq : (fun w : E ↦ (((1 - ‖w‖ ^ 2) / ‖w - η‖ ^ 2) ^ k : ℝ)) = F ∘ q := by
    ext w; simp [F, q, f, g, p, div_eq_mul_inv]
  have hf2 : ContDiffAt ℝ 2 f 0 := contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
  have hp2 : ContDiffAt ℝ 2 p 0 := (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have hf0 : f 0 = 1 := by simp [f]
  have hp0 : p 0 = 1 := by simp [p, hη]
  have hf_fd : HasFDerivAt f (0 : E →L[ℝ] ℝ) 0 := by
    refine ((hasFDerivAt_const (1 : ℝ) (0 : E)).sub
      (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt).congr_fderiv ?_
    ext v; simp
  have hgrad_f : ∇ f 0 = 0 := by rw [gradient, hf_fd.fderiv, map_zero]
  have hΔf : Δ f 0 = -(2 * n) := by
    have hsub : f = (fun _ : E ↦ (1 : ℝ)) - fun w : E ↦ ‖w‖ ^ 2 := rfl
    have hnsq2 : ContDiffAt ℝ 2 (fun w : E ↦ ‖w‖ ^ 2) 0 := contDiffAt_id.norm_sq ℝ
    rw [hsub, (contDiffAt_const (c := (1 : ℝ))).laplacian_sub hnsq2,
      congrFun laplacian_const 0, Pi.zero_apply, TauCeti.laplacian_norm_sq, zero_sub]
  have hp_fd : HasFDerivAt p (-(2 • innerSL ℝ η)) 0 := by
    refine (((hasFDerivAt_id (0 : E)).sub_const η).norm_sq).congr_fderiv ?_
    ext v; simp
  have hgrad_p : ∇ p 0 = -((2 : ℝ) • η) := by
    apply (toDual ℝ E).injective; ext v; rw [toDual_gradient, hp_fd.fderiv]; simp [two_smul]
  have hnorm_grad_p : ‖∇ p 0‖ ^ 2 = 4 := by
    rw [hgrad_p, norm_neg, norm_smul, Real.norm_eq_abs, hη]; norm_num
  have hΔp : Δ p 0 = 2 * n := by
    have hp_shift : p = fun w : E ↦ (fun y : E ↦ ‖y‖ ^ 2) (w + -η) := by
      ext w; simp [p, sub_eq_add_neg]
    rw [hp_shift, congrFun (TauCeti.laplacian_comp_add_right (fun y : E ↦ ‖y‖ ^ 2) (-η)) 0,
      TauCeti.laplacian_norm_sq]
  have hinv2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t⁻¹) (p 0) :=
    contDiffAt_id.inv (by rw [hp0]; exact one_ne_zero)
  have hg2 : ContDiffAt ℝ 2 g 0 := hinv2.comp 0 hp2
  have hg0 : g 0 = 1 := by simp [g, hp0]
  have hd2_inv : deriv (deriv fun t : ℝ ↦ t⁻¹) 1 = 2 := by
    have hev : deriv (fun t : ℝ ↦ t⁻¹) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ -(t ^ 2)⁻¹ := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
      exact (hasDerivAt_inv ht).deriv
    have hd_inv2 := ((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num)).neg
    have hfun_eq : -(fun t : ℝ ↦ t ^ 2)⁻¹ = fun t : ℝ ↦ -(t ^ 2)⁻¹ := rfl
    rw [hfun_eq] at hd_inv2
    rw [hev.deriv_eq, hd_inv2.deriv]; norm_num
  have hΔg : Δ g 0 = 8 - 2 * n := by
    rw [hinv2.laplacian_comp hp2, hp0, show deriv (fun t : ℝ ↦ t⁻¹) 1 = -1 by simp,
      hd2_inv, hnorm_grad_p, hΔp]
    ring
  have hg_fd : HasFDerivAt g (2 • innerSL ℝ η) 0 := by
    refine ((hasDerivAt_inv (by rw [hp0]; exact one_ne_zero)).comp_hasFDerivAt 0
      hp_fd).congr_fderiv ?_
    ext v; simp [hp0]
  have hq2 : ContDiffAt ℝ 2 q 0 := hf2.mul hg2
  have hq0 : q 0 = 1 := by simp [q, hf0, hg0]
  have hq_fd : HasFDerivAt q (2 • innerSL ℝ η) 0 := by
    refine (hf_fd.mul hg_fd).congr_fderiv ?_; ext v; simp [hf0, hg0]
  have hgrad_q : ∇ q 0 = (2 : ℝ) • η := by
    apply (toDual ℝ E).injective; ext v; rw [toDual_gradient, hq_fd.fderiv]; simp [two_smul]
  have hnorm_grad_q : ‖∇ q 0‖ ^ 2 = 4 := by
    rw [hgrad_q, norm_smul, Real.norm_eq_abs, hη]; norm_num
  have hΔq : Δ q 0 = 8 - 4 * n := by
    rw [hf2.laplacian_fun_mul hg2, hf0, hg0, hgrad_f, inner_zero_left, hΔg, hΔf]; ring
  have hF2 : ContDiffAt ℝ 2 F (q 0) := contDiffAt_id.pow k
  rw [hFq, hF2.laplacian_comp hq2, hq0, deriv_pow_one k, deriv_deriv_pow_one k,
    hnorm_grad_q, hΔq, hnk]
  ring

private lemma genPoissonKernel_comp_realBallMobius_ball
    (hd : 1 ≤ Module.finrank ℝ E) {z y w : E}
    (hz : z ∈ ball (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) (hw : w ∈ ball (0 : E) 1) :
    genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1)
        (realBallMobius z w) y =
      ((‖z - realBallMobius z y‖ ^ 2 / (1 - ‖z‖ ^ 2)) ^ (Module.finrank ℝ E - 1)) *
        ((1 - ‖w‖ ^ 2) / ‖w - realBallMobius z y‖ ^ 2) ^ (Module.finrank ℝ E - 1) := by
  set η : E := realBallMobius z y
  have hη : η ∈ sphere (0 : E) 1 := mapsTo_sphere_realBallMobius hz hy
  have hη_norm : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdw_pos : 0 < realBallMobiusDenom z w :=
    realBallMobiusDenom_pos_of_mem_ball_closedBall hz (ball_subset_closedBall hw)
  have hdη_eq : realBallMobiusDenom z η = ‖z - η‖ ^ 2 := by
    rw [realBallMobiusDenom_eq_add_norm_sub_sq, hη_norm, one_pow, sub_self, mul_zero, zero_add]
  have hdη_pos : 0 < ‖z - η‖ ^ 2 :=
    hdη_eq ▸ realBallMobiusDenom_pos_of_mem_ball_closedBall hz (sphere_subset_closedBall hη)
  have hy_eq : y = realBallMobius z η :=
    (realBallMobius_realBallMobius hz (sphere_subset_closedBall hy)).symm
  rw [genPoissonKernel_hyperbolic_eq_pow hd, ← mul_pow]
  congr 1
  nth_rw 1 [hy_eq]
  rw [one_sub_norm_realBallMobius_sq_of_mem_ball_closedBall hz (ball_subset_closedBall hw),
    norm_realBallMobius_sub_sq hz (ball_subset_closedBall hw) (sphere_subset_closedBall hη),
    hdη_eq]
  have hzw : realBallMobiusDenom z w ≠ 0 := hdw_pos.ne'
  have hzη : ‖z - η‖ ^ 2 ≠ 0 := hdη_pos.ne'
  have hz0 : 1 - ‖z‖ ^ 2 ≠ 0 := hz_pos.ne'
  field_simp [hzw, hzη, hz0]

/-- **Pointwise hyperbolic harmonicity of the hyperbolic Poisson kernel**: in dimension
$n = \dim_{\mathbb{R}} E \ge 1$, for every $y \in \mathrm{sphere}(0, 1)$ and
$z \in \mathrm{ball}(0, 1)$, $\Delta_h(P_{n - 1, n - 1}(\cdot, y))(z) = 0$. -/
theorem hyperbolicLaplacian_genPoissonKernel_hyperbolic [FiniteDimensional ℝ E]
    (hd : 1 ≤ Module.finrank ℝ E) {y z : E}
    (hy : y ∈ sphere (0 : E) 1) (hz : z ∈ ball (0 : E) 1) :
    hyperbolicLaplacian
        (fun x : E ↦ genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1)
          ((Module.finrank ℝ E : ℝ) - 1) x y) z = 0 := by
  set k : ℕ := Module.finrank ℝ E - 1
  set u : E → ℝ := fun x ↦
    genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1) x y
  set η : E := realBallMobius z y
  have hη : η ∈ sphere (0 : E) 1 := mapsTo_sphere_realBallMobius hz hy
  have hη_norm : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  rw [hyperbolicLaplacian_eq_laplacian_comp_realBallMobius_zero
    (contDiffAt_genPoissonKernel _ _ hz hy)]
  set c : ℝ := (‖z - η‖ ^ 2 / (1 - ‖z‖ ^ 2)) ^ k
  set ψ : E → ℝ := fun w ↦ (((1 - ‖w‖ ^ 2) / ‖w - η‖ ^ 2) ^ k : ℝ)
  have hev : u ∘ realBallMobius z =ᶠ[𝓝 (0 : E)] c • ψ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
    exact genPoissonKernel_comp_realBallMobius_ball hd hz hy hw
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 := by
    have hne : ‖(0 : E) - η‖ ^ 2 ≠ 0 := by simp [hη_norm]
    exact ((contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).div
      ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ) hne).pow k
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_smul c hψ_cd,
    laplacian_hyperbolicKernelPow_zero hd hη_norm, smul_zero]

/-- **Hyperbolic harmonicity of the hyperbolic Poisson kernel**: in positive dimension
$\dim_{\mathbb{R}} E \ge 1$, for every $y \in \mathrm{sphere}(0, 1)$,
$x \mapsto P_{n - 1, n - 1}(x, y)$ is hyperbolic harmonic on `ball (0 : E) 1`. -/
theorem isHyperbolicHarmonic_genPoissonKernel [FiniteDimensional ℝ E]
    (hd : 1 ≤ Module.finrank ℝ E) {y : E} (hy : y ∈ sphere (0 : E) 1) :
    IsHyperbolicHarmonic
      (fun x : E ↦ genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1)
        ((Module.finrank ℝ E : ℝ) - 1) x y) :=
  ⟨contDiffOn_genPoissonKernel _ _ hy,
    fun _ hz ↦ hyperbolicLaplacian_genPoissonKernel_hyperbolic hd hy hz⟩

end HyperbolicPoissonKernel

/-! ### 3. Elliptic Drift Weak Maximum Principle and Concentric-Subball Dirichlet Uniqueness -/

section MaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At any local maximum $x \in E$ of a function $u : E \to \mathbb{R}$ of class $C^2$ at $x$, the
hyperbolic Laplacian satisfies $\Delta_h u(x) \le 0$. -/
theorem hyperbolicLaplacian_nonpos_of_isLocalMax {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hmax : IsLocalMax u x) :
    hyperbolicLaplacian u x ≤ 0 := by
  have hlap : Δ u x ≤ 0 := TauCeti.laplacian_nonpos_of_isLocalMax hu hmax
  rw [hyperbolicLaplacian_def, hmax.fderiv_eq_zero, zero_apply, smul_zero, add_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlap

/-- **Elliptic drift weak maximum principle for $\Delta_h$ on concentric subballs**: in dimension
$\dim_{\mathbb{R}} E \ge 1$, for $0 < R < 1$, if $u : E \to \mathbb{R}$ is continuous on
`closedBall (0 : E) R`, $C^2$ on `ball (0 : E) R` with $\Delta_h u \ge 0$ on `ball (0 : E) R`, and
bounded above by $M$ on `sphere (0 : E) R`, then $u \le M$ throughout `closedBall (0 : E) R`. -/
theorem le_of_hyperbolicLaplacian_nonneg_on_closedBall (hd : 1 ≤ Module.finrank ℝ E)
    {R M : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {u : E → ℝ}
    (hcont : ContinuousOn u (closedBall (0 : E) R))
    (hcd : ContDiffOn ℝ 2 u (ball (0 : E) R))
    (hsub : ∀ x ∈ ball (0 : E) R, 0 ≤ hyperbolicLaplacian u x)
    (hbd : ∀ y ∈ sphere (0 : E) R, u y ≤ M) :
    ∀ x ∈ closedBall (0 : E) R, u x ≤ M := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have h1R2 : 0 < 1 - R ^ 2 := by nlinarith
  set c : ℝ := 2 * ((Module.finrank ℝ E : ℝ) - 2)
  set b : E → E := fun x ↦ (c / (1 - ‖x‖ ^ 2)) • x
  set β : ℝ := |c| * R / (1 - R ^ 2)
  have hint : interior (closedBall (0 : E) R) = ball (0 : E) R :=
    interior_closedBall (0 : E) hR0.ne'
  have hfr : frontier (closedBall (0 : E) R) = sphere (0 : E) R :=
    frontier_closedBall (0 : E) hR0.ne'
  refine TauCeti.le_of_laplacian_add_fderiv_nonneg_le_frontier
    (K := closedBall (0 : E) R) (b := b) (β := β) (m := M)
    (isCompact_closedBall (0 : E) R) hcont
    (fun x hx ↦ hcd.contDiffAt (isOpen_ball.mem_nhds (hint ▸ hx)))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ hbd y (hfr ▸ hy))
  · have hx_norm : ‖x‖ < R := mem_ball_zero_iff.mp (hint ▸ hx)
    have h1x2 : 1 - R ^ 2 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have h1x2_pos : 0 < 1 - ‖x‖ ^ 2 := h1R2.trans_le h1x2
    dsimp only [b, β]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h1x2_pos, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hx_norm.le (abs_nonneg c)) h1R2 h1x2
  · have hx_ball : x ∈ ball (0 : E) R := hint ▸ hx
    have hx_norm : ‖x‖ < R := mem_ball_zero_iff.mp hx_ball
    have h1x2_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hident : (1 - ‖x‖ ^ 2) ^ 2 * (Δ u x + fderiv ℝ u x (b x)) = hyperbolicLaplacian u x := by
      dsimp only [b]
      rw [map_smul, smul_eq_mul, hyperbolicLaplacian_def, smul_eq_mul, smul_eq_mul]
      dsimp only [c]; field_simp [h1x2_pos.ne']
    exact nonneg_of_mul_nonneg_right (hident.symm ▸ hsub x hx_ball) (sq_pos_of_pos h1x2_pos)

/-- Boundary attainment form of the weak maximum principle on concentric subballs. -/
theorem exists_mem_sphere_isMaxOn_of_hyperbolicLaplacian_nonneg (hd : 1 ≤ Module.finrank ℝ E)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {u : E → ℝ}
    (hcont : ContinuousOn u (closedBall (0 : E) R))
    (hcd : ContDiffOn ℝ 2 u (ball (0 : E) R))
    (hsub : ∀ x ∈ ball (0 : E) R, 0 ≤ hyperbolicLaplacian u x) :
    ∃ y ∈ sphere (0 : E) R, IsMaxOn u (closedBall (0 : E) R) y := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨y, hy_sph, hy_max_sph⟩ :=
    (isCompact_sphere (0 : E) R).exists_isMaxOn (NormedSpace.sphere_nonempty.mpr hR0.le)
      (hcont.mono sphere_subset_closedBall)
  exact ⟨y, hy_sph, isMaxOn_iff.mpr fun x hx ↦
    le_of_hyperbolicLaplacian_nonneg_on_closedBall hd hR0 hR1 hcont hcd hsub
      (fun z hz ↦ isMaxOn_iff.mp hy_max_sph z hz) x hx⟩

/-- **Weak minimum principle for $\Delta_h$ on concentric subballs**: dual of
`InnerProductSpace.le_of_hyperbolicLaplacian_nonneg_on_closedBall`. -/
theorem ge_of_hyperbolicLaplacian_nonpos_on_closedBall (hd : 1 ≤ Module.finrank ℝ E)
    {R m : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {u : E → ℝ}
    (hcont : ContinuousOn u (closedBall (0 : E) R))
    (hcd : ContDiffOn ℝ 2 u (ball (0 : E) R))
    (hsup : ∀ x ∈ ball (0 : E) R, hyperbolicLaplacian u x ≤ 0)
    (hbd : ∀ y ∈ sphere (0 : E) R, m ≤ u y) :
    ∀ x ∈ closedBall (0 : E) R, m ≤ u x := by
  intro x hx
  have hneg := le_of_hyperbolicLaplacian_nonneg_on_closedBall hd hR0 hR1 (M := -m)
    hcont.neg hcd.neg
    (fun z hz ↦ by rw [hyperbolicLaplacian_neg]; linarith [hsup z hz])
    (fun y hy ↦ neg_le_neg (hbd y hy)) x hx
  simp only [Pi.neg_apply] at hneg; linarith

/-- Boundary attainment form of the weak minimum principle on concentric subballs. -/
theorem exists_mem_sphere_isMinOn_of_hyperbolicLaplacian_nonpos (hd : 1 ≤ Module.finrank ℝ E)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {u : E → ℝ}
    (hcont : ContinuousOn u (closedBall (0 : E) R))
    (hcd : ContDiffOn ℝ 2 u (ball (0 : E) R))
    (hsup : ∀ x ∈ ball (0 : E) R, hyperbolicLaplacian u x ≤ 0) :
    ∃ y ∈ sphere (0 : E) R, IsMinOn u (closedBall (0 : E) R) y := by
  obtain ⟨y, hy_sph, hy_max⟩ :=
    exists_mem_sphere_isMaxOn_of_hyperbolicLaplacian_nonneg hd hR0 hR1 hcont.neg hcd.neg
      (fun z hz ↦ by rw [hyperbolicLaplacian_neg]; linarith [hsup z hz])
  refine ⟨y, hy_sph, isMinOn_iff.mpr fun x hx ↦ ?_⟩
  simpa using neg_le_neg (isMaxOn_iff.mp hy_max x hx)

/-- **Dirichlet uniqueness for $\Delta_h$ on concentric subballs**: in dimension
$\dim_{\mathbb{R}} E \ge 1$, for $0 < R < 1$ and any real normed space $F$, two maps continuous on
`closedBall (0 : E) R`, $C^2$ on `ball (0 : E) R` with equal hyperbolic Laplacians on
`ball (0 : E) R`, and agreeing on `sphere (0 : E) R` agree throughout `closedBall (0 : E) R`. -/
theorem eqOn_closedBall_of_hyperbolicLaplacian_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hd : 1 ≤ Module.finrank ℝ E) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {u₁ u₂ : E → F}
    (hcont₁ : ContinuousOn u₁ (closedBall (0 : E) R))
    (hcont₂ : ContinuousOn u₂ (closedBall (0 : E) R))
    (hcd₁ : ContDiffOn ℝ 2 u₁ (ball (0 : E) R))
    (hcd₂ : ContDiffOn ℝ 2 u₂ (ball (0 : E) R))
    (hlap : ∀ x ∈ ball (0 : E) R, hyperbolicLaplacian u₁ x = hyperbolicLaplacian u₂ x)
    (hbd : EqOn u₁ u₂ (sphere (0 : E) R)) :
    EqOn u₁ u₂ (closedBall (0 : E) R) := by
  intro x hx
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ℓ ↦ ?_
  set w : E → ℝ := ℓ ∘ (u₁ - u₂)
  have hw_cont : ContinuousOn w (closedBall (0 : E) R) :=
    ℓ.continuous.comp_continuousOn (hcont₁.sub hcont₂)
  have hw_cd : ContDiffOn ℝ 2 w (ball (0 : E) R) :=
    ℓ.contDiff.comp_contDiffOn (hcd₁.sub hcd₂)
  have hw_lap : ∀ z ∈ ball (0 : E) R, hyperbolicLaplacian w z = 0 := fun z hz ↦ by
    have hz₁ : ContDiffAt ℝ 2 u₁ z := hcd₁.contDiffAt (isOpen_ball.mem_nhds hz)
    have hz₂ : ContDiffAt ℝ 2 u₂ z := hcd₂.contDiffAt (isOpen_ball.mem_nhds hz)
    have hsub : ContDiffAt ℝ 2 (u₁ - u₂) z := hz₁.sub hz₂
    dsimp only [w]
    rw [hyperbolicLaplacian_comp_continuousLinearMap ℓ hsub,
      hyperbolicLaplacian_sub hz₁ hz₂, hlap z hz, sub_self, map_zero]
  have hw_le : w x ≤ 0 :=
    le_of_hyperbolicLaplacian_nonneg_on_closedBall hd hR0 hR1 hw_cont hw_cd
      (fun z hz ↦ (hw_lap z hz).ge) (fun y hy ↦ by simp [w, hbd hy]) x hx
  have hw_ge : 0 ≤ w x :=
    ge_of_hyperbolicLaplacian_nonpos_on_closedBall hd hR0 hR1 hw_cont hw_cd
      (fun z hz ↦ (hw_lap z hz).le) (fun y hy ↦ by simp [w, hbd hy]) x hx
  simpa [w, sub_eq_zero] using le_antisymm hw_le hw_ge

/-- **Concentric-subball Dirichlet uniqueness for hyperbolic harmonic maps**: in dimension
$\dim_{\mathbb{R}} E \ge 1$, for $0 < R < 1$ and any real normed space $F$, two maps continuous on
`closedBall (0 : E) R`, hyperbolic harmonic on `ball (0 : E) R`, and agreeing on `sphere (0 : E) R`
agree throughout `closedBall (0 : E) R`. -/
theorem eqOn_closedBall_of_isHyperbolicHarmonicOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hd : 1 ≤ Module.finrank ℝ E) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {u₁ u₂ : E → F}
    (hcont₁ : ContinuousOn u₁ (closedBall (0 : E) R))
    (hcont₂ : ContinuousOn u₂ (closedBall (0 : E) R))
    (hu₁ : IsHyperbolicHarmonicOn u₁ (ball (0 : E) R))
    (hu₂ : IsHyperbolicHarmonicOn u₂ (ball (0 : E) R))
    (hbd : EqOn u₁ u₂ (sphere (0 : E) R)) :
    EqOn u₁ u₂ (closedBall (0 : E) R) :=
  eqOn_closedBall_of_hyperbolicLaplacian_eq hd hR0 hR1 hcont₁ hcont₂ hu₁.1 hu₂.1
    (fun x hx ↦ by rw [hu₁.2 x hx, hu₂.2 x hx]) hbd

end MaximumPrinciple

end InnerProductSpace
