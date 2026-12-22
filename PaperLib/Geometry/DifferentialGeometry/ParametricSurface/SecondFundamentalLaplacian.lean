module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Beltrami Differential Parameters and the Second-Form Laplacian of the Gauss Map

This module develops Beltrami's first and second differential parameters $\nabla^a$ and $\Delta^a$
associated with a $2 \times 2$ metric tensor field $a : \mathbb{R}^2 \to M_2(\mathbb{R})$, the
first-fundamental-form gradient $\mathrm{grad}^I$, the Weingarten coordinate derivative and
Mainardi--Codazzi compatibility equations, and the Stamatakis--Al-Zoubi identity
$$\Delta^{II} N(p) = \frac{1}{2K(p)}\,\mathrm{grad}^I(K)(p) + 2H(p)\,N(p)$$
for the unit normal $N$ of a $C^3$ regular parametrized surface $\sigma : \mathbb{R}^2 \to
\mathbb{R}^3$ with nonvanishing Gaussian curvature.

## Main declarations

- `ParametricSurface.beltramiFirstParam`, `ParametricSurface.metricChristoffelSecond`,
  `ParametricSurface.beltramiSecondParam`, `ParametricSurface.beltramiSecondParamVec`,
  `ParametricSurface.firstFundGrad`: Beltrami's first and second differential parameters, metric
  Christoffel symbols of the second kind, and first-fundamental-form gradient.
- `ParametricSurface.HasCoordFiniteLaplacian`,
  `ParametricSurface.HasCoordFiniteSecondFundGaussMap`: coordinate finite $a$-type maps and
  surfaces of coordinate finite $II$-type Gauss map.
- `ParametricSurface.metricChristoffelSecond_firstFundForm_eq`,
  `ParametricSurface.partialDeriv_unitNormal_eq`, `ParametricSurface.mainardi_codazzi`:
  compatibility of metric Christoffel symbols with `christoffelSecond`, Weingarten partial
  derivative formula, and Mainardi--Codazzi equations.
- `ParametricSurface.beltramiSecondParamVec_unitNormal_eq`: Stamatakis--Al-Zoubi decomposition
  $\Delta^{II} N(p) = (2K(p))^{-1}\,\mathrm{grad}^I(K)(p) + 2H(p)\,N(p)$.

## References

* Hassan Al-Zoubi, *Tubular Surfaces Whose Gauss Map N Satisfies $\Delta^{II}N = \Lambda N$*,
  arXiv:2201.12396 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Matrix PaperLib Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Beltrami differential parameters and first-fundamental-form gradient -/

section BeltramiDefinitions

/-- **Beltrami's first differential parameter**
$\nabla^a(f, g)(p) = \sum_{s, t} a^{st}(p)\,\partial_s f(p)\,\partial_t g(p)$
with respect to a $2 \times 2$ matrix field $a : \mathbb{R}^2 \to M_2(\mathbb{R})$. -/
def beltramiFirstParam (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (f g : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  ∑ s : Fin 2, ∑ t : Fin 2,
    (a p)⁻¹ s t * Curvilinear.partialDeriv s f p * Curvilinear.partialDeriv t g p

/-- Defining formula for `ParametricSurface.beltramiFirstParam`. -/
theorem beltramiFirstParam_def (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (f g : ℝ² → ℝ) (p : ℝ²) :
    beltramiFirstParam a f g p =
      ∑ s : Fin 2, ∑ t : Fin 2,
        (a p)⁻¹ s t * Curvilinear.partialDeriv s f p * Curvilinear.partialDeriv t g p := rfl

/-- Christoffel symbols of the second kind
$\Gamma^k_{st}(a)(p) = \frac{1}{2}\sum_r a^{kr}(p)(\partial_s a_{tr}(p) + \partial_t a_{sr}(p) -
\partial_r a_{st}(p))$ associated with a matrix field $a : \mathbb{R}^2 \to M_2(\mathbb{R})$. -/
def metricChristoffelSecond (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (p : ℝ²) (k s t : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin 2, (a p)⁻¹ k r *
    (Curvilinear.partialDeriv s (fun q ↦ a q t r) p +
      Curvilinear.partialDeriv t (fun q ↦ a q s r) p -
      Curvilinear.partialDeriv r (fun q ↦ a q s t) p)

/-- Defining formula for `ParametricSurface.metricChristoffelSecond`. -/
theorem metricChristoffelSecond_def (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (p : ℝ²) (k s t : Fin 2) :
    metricChristoffelSecond a p k s t =
      (1 / 2 : ℝ) * ∑ r : Fin 2, (a p)⁻¹ k r *
        (Curvilinear.partialDeriv s (fun q ↦ a q t r) p +
          Curvilinear.partialDeriv t (fun q ↦ a q s r) p -
          Curvilinear.partialDeriv r (fun q ↦ a q s t) p) := rfl

/-- **Beltrami's second differential parameter** (the Laplace--Beltrami operator of $a$)
$\Delta^a f(p) = -\sum_{s, t} a^{st}(p)\bigl(\partial_s\partial_t f(p) -
\sum_k \Gamma^k_{st}(a)(p)\,\partial_k f(p)\bigr)$ acting on a scalar function
$f : \mathbb{R}^2 \to \mathbb{R}$. -/
def beltramiSecondParam (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (f : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  -∑ s : Fin 2, ∑ t : Fin 2, (a p)⁻¹ s t *
    (Curvilinear.partialDeriv s (Curvilinear.partialDeriv t f) p -
      ∑ k : Fin 2, metricChristoffelSecond a p k s t * Curvilinear.partialDeriv k f p)

/-- Defining formula for `ParametricSurface.beltramiSecondParam`. -/
theorem beltramiSecondParam_def (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (f : ℝ² → ℝ) (p : ℝ²) :
    beltramiSecondParam a f p =
      -∑ s : Fin 2, ∑ t : Fin 2, (a p)⁻¹ s t *
        (Curvilinear.partialDeriv s (Curvilinear.partialDeriv t f) p -
          ∑ k : Fin 2, metricChristoffelSecond a p k s t * Curvilinear.partialDeriv k f p) := rfl

/-- Componentwise Beltrami second differential parameter $\Delta^a F(p) \in \mathbb{R}^3$
acting on a vector field $F : \mathbb{R}^2 \to \mathbb{R}^3$. -/
def beltramiSecondParamVec (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (F : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  toLp 2 fun i : Fin 3 ↦ beltramiSecondParam a (fun q ↦ ofLp (F q) i) p

/-- Defining formula for `ParametricSurface.beltramiSecondParamVec`. -/
theorem beltramiSecondParamVec_def (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (F : ℝ² → ℝ³) (p : ℝ²) :
    beltramiSecondParamVec a F p =
      toLp 2 fun i : Fin 3 ↦ beltramiSecondParam a (fun q ↦ ofLp (F q) i) p := rfl

/-- Coordinate evaluation of `ParametricSurface.beltramiSecondParamVec`. -/
@[simp]
theorem beltramiSecondParamVec_apply (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (F : ℝ² → ℝ³) (p : ℝ²) (i : Fin 3) :
    beltramiSecondParamVec a F p i = beltramiSecondParam a (fun q ↦ ofLp (F q) i) p := rfl

/-- The **gradient with respect to the first fundamental form**
$\mathrm{grad}^I(f)(p) = \sum_{s, t} I^{st}(p)\,\partial_s f(p)\,\partial_t\sigma(p)$ of a scalar
function $f : \mathbb{R}^2 \to \mathbb{R}$ on a parametrized surface $\sigma$. -/
def firstFundGrad (σ : ℝ² → ℝ³) (f : ℝ² → ℝ) (p : ℝ²) : ℝ³ :=
  ∑ s : Fin 2, ∑ t : Fin 2,
    (invFirstFundForm σ p s t * Curvilinear.partialDeriv s f p) • paramTangent σ p t

/-- Defining formula for `ParametricSurface.firstFundGrad`. -/
theorem firstFundGrad_def (σ : ℝ² → ℝ³) (f : ℝ² → ℝ) (p : ℝ²) :
    firstFundGrad σ f p =
      ∑ s : Fin 2, ∑ t : Fin 2,
        (invFirstFundForm σ p s t * Curvilinear.partialDeriv s f p) • paramTangent σ p t := rfl

/-- A vector field $F : \mathbb{R}^2 \to \mathbb{R}^3$ is of **coordinate finite $a$-type** on
$U \subseteq \mathbb{R}^2$ if there exists $A \in M_3(\mathbb{R})$ such that
$\Delta^a F(p) = A\,F(p)$ for all $p \in U$. -/
def HasCoordFiniteLaplacian (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (F : ℝ² → ℝ³) (U : Set ℝ²) : Prop :=
  ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ p ∈ U,
    beltramiSecondParamVec a F p = toLp 2 (A *ᵥ ofLp (F p))

/-- Definitional unfolding of `ParametricSurface.HasCoordFiniteLaplacian`. -/
theorem hasCoordFiniteLaplacian_def (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (F : ℝ² → ℝ³) (U : Set ℝ²) :
    HasCoordFiniteLaplacian a F U =
      (∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ p ∈ U,
        beltramiSecondParamVec a F p = toLp 2 (A *ᵥ ofLp (F p))) := rfl

/-- Logical characterization of `ParametricSurface.HasCoordFiniteLaplacian`. -/
@[simp, grind =]
theorem hasCoordFiniteLaplacian_iff (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (F : ℝ² → ℝ³) (U : Set ℝ²) :
    HasCoordFiniteLaplacian a F U ↔
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ p ∈ U,
        beltramiSecondParamVec a F p = toLp 2 (A *ᵥ ofLp (F p)) := Iff.rfl

/-- A parametrized surface $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$ has **coordinate finite
$II$-type Gauss map** on $U \subseteq \mathbb{R}^2$ if its unit normal $N$ satisfies
$\Delta^{II} N(p) = A\,N(p)$ on $U$ for some $3 \times 3$ real matrix $A$. -/
def HasCoordFiniteSecondFundGaussMap (σ : ℝ² → ℝ³) (U : Set ℝ²) : Prop :=
  HasCoordFiniteLaplacian (secondFundFormMat σ) (unitNormal σ) U

/-- Definitional unfolding of `ParametricSurface.HasCoordFiniteSecondFundGaussMap`. -/
theorem hasCoordFiniteSecondFundGaussMap_def (σ : ℝ² → ℝ³) (U : Set ℝ²) :
    HasCoordFiniteSecondFundGaussMap σ U =
      HasCoordFiniteLaplacian (secondFundFormMat σ) (unitNormal σ) U := rfl

/-- Logical characterization of `ParametricSurface.HasCoordFiniteSecondFundGaussMap`. -/
@[simp, grind =]
theorem hasCoordFiniteSecondFundGaussMap_iff (σ : ℝ² → ℝ³) (U : Set ℝ²) :
    HasCoordFiniteSecondFundGaussMap σ U ↔
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ p ∈ U,
        beltramiSecondParamVec (secondFundFormMat σ) (unitNormal σ) p =
          toLp 2 (A *ᵥ ofLp (unitNormal σ p)) := Iff.rfl

end BeltramiDefinitions

/-! ### Linearity and congruence lemmas for Beltrami operators -/

section BeltramiLinearity

/-- `beltramiSecondParam` annihilates constant functions. -/
@[simp]
theorem beltramiSecondParam_const (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ) (p : ℝ²) :
    beltramiSecondParam a (fun _ ↦ c) p = 0 := by
  have h0 : ∀ t : Fin 2, Curvilinear.partialDeriv t (fun _ : ℝ² ↦ c) = fun _ ↦ 0 := fun t ↦ by
    funext q; exact Curvilinear.partialDeriv_const t c q
  simp [beltramiSecondParam_def, h0]

/-- `beltramiSecondParamVec` annihilates constant vector fields. -/
@[simp]
theorem beltramiSecondParamVec_const (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ³) (p : ℝ²) :
    beltramiSecondParamVec a (fun _ ↦ c) p = 0 := by
  ext i; simp

/-- `beltramiSecondParam` is linear under scalar multiplication. -/
theorem beltramiSecondParam_smul (a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ) (f : ℝ² → ℝ) (p : ℝ²) :
    beltramiSecondParam a (fun q ↦ c * f q) p = c * beltramiSecondParam a f p := by
  have hd : ∀ t : Fin 2,
      Curvilinear.partialDeriv t (fun q ↦ c * f q) =
        fun q ↦ c * Curvilinear.partialDeriv t f q := fun t ↦ by
    funext q; exact Curvilinear.partialDeriv_const_mul t c f q
  simp only [beltramiSecondParam_def, hd, Curvilinear.partialDeriv_const_mul, Fin.sum_univ_two]
  ring

/-- `beltramiSecondParam` is additive for `C²` functions. -/
theorem beltramiSecondParam_add {a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ}
    {f g : ℝ² → ℝ} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    beltramiSecondParam a (fun q ↦ f q + g q) p =
      beltramiSecondParam a f p + beltramiSecondParam a g p := by
  have hd_ev : ∀ t : Fin 2,
      Curvilinear.partialDeriv t (fun q ↦ f q + g q) =ᶠ[nhds p]
        fun q ↦ Curvilinear.partialDeriv t f q + Curvilinear.partialDeriv t g q := by
    intro t
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with q hfq hgq
    exact Curvilinear.partialDeriv_add (hfq.differentiableAt (by norm_num))
      (hgq.differentiableAt (by norm_num)) t
  simp only [beltramiSecondParam_def]
  rw [← neg_add, ← Finset.sum_add_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h2 : Curvilinear.partialDeriv s (Curvilinear.partialDeriv t (fun q ↦ f q + g q)) p =
      Curvilinear.partialDeriv s (Curvilinear.partialDeriv t f) p +
        Curvilinear.partialDeriv s (Curvilinear.partialDeriv t g) p := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq (hd_ev t) s]
    exact Curvilinear.partialDeriv_add (Curvilinear.differentiableAt_partialDeriv hf t)
      (Curvilinear.differentiableAt_partialDeriv hg t) s
  have h1 : ∀ k : Fin 2, Curvilinear.partialDeriv k (fun q ↦ f q + g q) p =
      Curvilinear.partialDeriv k f p + Curvilinear.partialDeriv k g p := fun k ↦
    Curvilinear.partialDeriv_add (hf.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num)) k
  simp only [h2, h1, Finset.sum_add_distrib, mul_add]
  ring

end BeltramiLinearity

/-! ### Weingarten partial derivatives and Mainardi--Codazzi equations -/

section WeingartenAndCodazzi

private def partialDerivVec (i : Fin 2) (F : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  fderiv ℝ F p (EuclideanSpace.single i 1)

private lemma partialDeriv_proj_eq {F : ℝ² → ℝ³} {p : ℝ²}
    (hF : DifferentiableAt ℝ F p) (i : Fin 2) (j : Fin 3) :
    Curvilinear.partialDeriv i (fun q ↦ ofLp (F q) j) p = ofLp (partialDerivVec i F p) j := by
  let π : ℝ³ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j
  have hd : HasFDerivAt (fun q ↦ π (F q)) (π.comp (fderiv ℝ F p)) p :=
    π.hasFDerivAt.comp p hF.hasFDerivAt
  rw [Curvilinear.partialDeriv_eq_fderiv]
  change (fderiv ℝ (fun q ↦ π (F q)) p) (EuclideanSpace.single i 1) = (partialDerivVec i F p).ofLp j
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma differentiableAt_paramTangent_local {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ paramTangent σ q j) p := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ σ) p :=
    (hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact h1.clm_apply (differentiableAt_const _)

private lemma differentiableAt_normalCross_local {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    DifferentiableAt ℝ (normalCross σ) p := by
  let crossCLM : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ toLp 2 (ofLp u ⨯₃ ofLp v)
            map_add' := fun v w ↦ by ext k; fin_cases k <;> simp [cross_apply] <;> ring
            map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp [cross_apply] }
        map_add' := fun u₁ u₂ ↦ by ext v k; fin_cases k <;> simp [cross_apply]
        map_smul' := fun c u ↦ by ext v k; fin_cases k <;> simp [cross_apply] }
      1
      fun u v ↦ by
        have hsq : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            cross_dot_cross]
          have hu : ofLp u ⬝ᵥ ofLp u = ‖u‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          have hv : ofLp v ⬝ᵥ ofLp v = ‖v‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          rw [hu, hv, dotProduct_comm (ofLp v) (ofLp u)]
          nlinarith [sq_nonneg (ofLp u ⬝ᵥ ofLp v)]
        have hle : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
          nlinarith [norm_nonneg (toLp 2 (ofLp u ⨯₃ ofLp v)),
            mul_nonneg (norm_nonneg u) (norm_nonneg v)]
        simpa [one_mul] using hle
  exact (crossCLM.differentiableAt.comp p (differentiableAt_paramTangent_local hσ 0)).clm_apply
    (differentiableAt_paramTangent_local hσ 1)

private lemma differentiableAt_unitNormal_local {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    DifferentiableAt ℝ (unitNormal σ) p := by
  have hnc_diff := differentiableAt_normalCross_local hσ
  have hnorm_diff : DifferentiableAt ℝ (fun q ↦ ‖normalCross σ q‖) p :=
    hnc_diff.norm ℝ hnc
  exact (hnorm_diff.inv (norm_ne_zero_iff.mpr hnc)).smul hnc_diff

private lemma inner_partialDerivVec_unitNormal_self {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (t : Fin 2) :
    inner ℝ (partialDerivVec t (unitNormal σ) p) (unitNormal σ p) = 0 := by
  have hN_diff := differentiableAt_unitNormal_local hσ hnc
  have hnc_diff := differentiableAt_normalCross_local hσ
  have hev : (fun q ↦ inner ℝ (unitNormal σ q) (unitNormal σ q)) =ᶠ[nhds p] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hnc_diff.continuousAt.eventually_ne hnc] with q hq
    exact inner_self_unitNormal_of_ne_zero hq
  have hd := (hN_diff.hasFDerivAt.inner ℝ hN_diff.hasFDerivAt).congr_of_eventuallyEq hev.symm
  have h0 := hd.unique (hasFDerivAt_const (1 : ℝ) p)
  have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single t 1)) h0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply] at hval
  have hcomm := real_inner_comm (partialDerivVec t (unitNormal σ) p) (unitNormal σ p)
  change inner ℝ (unitNormal σ p) (partialDerivVec t (unitNormal σ) p) +
    inner ℝ (partialDerivVec t (unitNormal σ) p) (unitNormal σ p) = 0 at hval
  linarith

private lemma inner_paramTangent_partialDerivVec_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (t l : Fin 2) :
    inner ℝ (paramTangent σ p l) (partialDerivVec t (unitNormal σ) p) =
      -secondFundFormMat σ p t l := by
  have hN_diff := differentiableAt_unitNormal_local hσ hnc
  have hT_diff := differentiableAt_paramTangent_local hσ l
  have hzero : (fun q ↦ inner ℝ (unitNormal σ q) (paramTangent σ q l)) = fun _ ↦ (0 : ℝ) := by
    funext q; exact inner_unitNormal_paramTangent σ q l
  have hd := (hN_diff.hasFDerivAt.inner ℝ hT_diff.hasFDerivAt)
  rw [hzero] at hd
  have h0 := hd.unique (hasFDerivAt_const (0 : ℝ) p)
  have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single t 1)) h0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply] at hval
  change inner ℝ (unitNormal σ p) (paramSecondDeriv σ p t l) +
    inner ℝ (partialDerivVec t (unitNormal σ) p) (paramTangent σ p l) = 0 at hval
  have h1 : inner ℝ (unitNormal σ p) (paramSecondDeriv σ p t l) = secondFundFormMat σ p t l := by
    rw [real_inner_comm]; rfl
  have h2 : inner ℝ (partialDerivVec t (unitNormal σ) p) (paramTangent σ p l) =
      inner ℝ (paramTangent σ p l) (partialDerivVec t (unitNormal σ) p) :=
    real_inner_comm _ _
  linarith

/-- Compatibility of `metricChristoffelSecond (firstFundForm σ)` with `christoffelSecond σ` at
any `C²` point. -/
theorem metricChristoffelSecond_firstFundForm_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (k s t : Fin 2) :
    metricChristoffelSecond (firstFundForm σ) p k s t = christoffelSecond σ p k s t :=
  (christoffelSecond_eq_koszul hσ k s t).symm

/-- **Weingarten partial derivative formula.** At a `C²` regular point (`normalCross σ p ≠ 0`),
$\partial_t N(p) = -\sum_{l, k} I\!I_{tl}(p)\,I^{lk}(p)\,\partial_k\sigma(p)$. -/
theorem partialDeriv_unitNormal_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (t : Fin 2) :
    fderiv ℝ (unitNormal σ) p (EuclideanSpace.single t 1) =
      -∑ l : Fin 2, ∑ k : Fin 2,
        (secondFundFormMat σ p t l * invFirstFundForm σ p l k) • paramTangent σ p k := by
  let v : ℝ³ := partialDerivVec t (unitNormal σ) p
  let w : ℝ³ := -∑ l : Fin 2, ∑ k : Fin 2,
    (secondFundFormMat σ p t l * invFirstFundForm σ p l k) • paramTangent σ p k
  let d : ℝ³ := v - w
  have hd_N : inner ℝ (unitNormal σ p) d = 0 := by
    have hvN : inner ℝ (unitNormal σ p) v = 0 := by
      rw [real_inner_comm]; exact inner_partialDerivVec_unitNormal_self hσ hnc t
    rw [inner_sub_right, hvN]
    simp only [w, inner_neg_right, inner_sum, real_inner_smul_right, inner_unitNormal_paramTangent,
      mul_zero, Finset.sum_const_zero, neg_zero, sub_self]
  have hd_T : ∀ m : Fin 2, inner ℝ (paramTangent σ p m) d = 0 := by
    intro m
    rw [inner_sub_right, inner_paramTangent_partialDerivVec_unitNormal hσ hnc t m]
    have hw_m : inner ℝ (paramTangent σ p m) w = -secondFundFormMat σ p t m := by
      have hmul : ∀ l : Fin 2, ∑ k : Fin 2,
          secondFundFormMat σ p t l * invFirstFundForm σ p l k *
            inner ℝ (paramTangent σ p m) (paramTangent σ p k) =
          secondFundFormMat σ p t l * (invFirstFundForm σ p * firstFundForm σ p) l m := by
        intro l
        simp only [Matrix.mul_apply, firstFundForm_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hs : inner ℝ (paramTangent σ p m) (paramTangent σ p k) =
            inner ℝ (paramTangent σ p k) (paramTangent σ p m) := real_inner_comm _ _
        rw [hs]; ring
      have hmul' : ∀ l : Fin 2, ∑ k : Fin 2,
          secondFundFormMat σ p t l * invFirstFundForm σ p l k *
            inner ℝ (paramTangent σ p m) (paramTangent σ p k) =
          if l = m then secondFundFormMat σ p t l else 0 := by
        intro l
        rw [hmul l, invFirstFundForm_mul_firstFundForm hnc, Matrix.one_apply]
        split_ifs <;> ring
      calc
        inner ℝ (paramTangent σ p m) w =
            -(∑ l : Fin 2, ∑ k : Fin 2,
              secondFundFormMat σ p t l * invFirstFundForm σ p l k *
                inner ℝ (paramTangent σ p m) (paramTangent σ p k)) := by
          simp only [w, inner_neg_right, inner_sum, real_inner_smul_right]
        _ = -(∑ l : Fin 2, if l = m then secondFundFormMat σ p t l else 0) := by
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ hmul' l
        _ = -secondFundFormMat σ p t m := by simp
    rw [hw_m, sub_self]
  have hli : LinearIndependent ℝ ![paramTangent σ p 0, paramTangent σ p 1, unitNormal σ p] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_eq :
        c 0 • paramTangent σ p 0 + c 1 • paramTangent σ p 1 + c 2 • unitNormal σ p = 0 := by
      simpa [Fin.sum_univ_three] using hc
    have hNN : inner ℝ (unitNormal σ p) (unitNormal σ p) = 1 :=
      inner_self_unitNormal_of_ne_zero hnc
    have hc2 : c 2 = 0 := by
      have hcn := congrArg (inner ℝ (unitNormal σ p)) hc_eq
      simp only [inner_zero_right, inner_add_right, real_inner_smul_right,
        inner_unitNormal_paramTangent, hNN, mul_zero, mul_one, zero_add] at hcn
      exact hcn
    have hc_tang : c 0 • paramTangent σ p 0 + c 1 • paramTangent σ p 1 = 0 := by
      simpa [hc2] using hc_eq
    have hc01 := Fintype.linearIndependent_iff.mp
      ((normalCross_ne_zero_iff_linearIndependent σ p).mp hnc) ![c 0, c 1] (by
        simpa [Fin.sum_univ_two] using hc_tang)
    intro i; fin_cases i <;> [exact hc01 0; exact hc01 1; exact hc2]
  have hspan :
      Submodule.span ℝ (Set.range ![paramTangent σ p 0, paramTangent σ p 1, unitNormal σ p]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hd_all : ∀ z : ℝ³, inner ℝ z d = 0 := by
    intro z
    have hz : z ∈ Submodule.span ℝ
        (Set.range ![paramTangent σ p 0, paramTangent σ p 1, unitNormal σ p]) := by
      rw [hspan]; trivial
    induction hz using Submodule.span_induction with
    | mem _ hmem =>
        rcases hmem with ⟨i, rfl⟩
        fin_cases i <;> [exact hd_T 0; exact hd_T 1; exact hd_N]
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul _ _ _ hx => simp [real_inner_smul_left, hx]
  exact sub_eq_zero.mp (ext_inner_left ℝ fun z ↦ (hd_all z).trans (inner_zero_right z).symm)

private lemma differentiableAt_paramSecondDeriv_local {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (t l : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ paramSecondDeriv σ q t l) p := by
  have hT : ContDiffAt ℝ 2 (fun q ↦ paramTangent σ q l) p :=
    (hσ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  exact (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.clm_apply
    (differentiableAt_const _)

private lemma partialDerivVec_paramSecondDeriv_comm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (s t l : Fin 2) :
    partialDerivVec s (fun q ↦ paramSecondDeriv σ q t l) p =
      partialDerivVec t (fun q ↦ paramSecondDeriv σ q s l) p := by
  have hT : ContDiffAt ℝ 2 (fun q ↦ paramTangent σ q l) p :=
    (hσ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hsymm := hT.isSymmSndFDerivAt (by norm_num)
  have heq_fderiv : ∀ a b : Fin 2,
      partialDerivVec a (fun q ↦ paramSecondDeriv σ q b l) p =
        fderiv ℝ (fderiv ℝ (fun q ↦ paramTangent σ q l)) p
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (fun q ↦ paramTangent σ q l)) p :=
      (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd2 := hd1.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single b 1) p)
    simp only [partialDerivVec, paramSecondDeriv_def]
    rw [hd2.fderiv]
    simp
  rw [heq_fderiv s t, heq_fderiv t s]
  exact hsymm (EuclideanSpace.single s 1) (EuclideanSpace.single t 1)

/-- **Mainardi--Codazzi compatibility equations.** At a `C³` regular point
(`normalCross σ p ≠ 0`), for all $s, t, l \in \{0, 1\}$,
$\partial_s I\!I_{tl}(p) - \sum_m \Gamma^m_{sl}(p)\,I\!I_{tm}(p) =
\partial_t I\!I_{sl}(p) - \sum_m \Gamma^m_{tl}(p)\,I\!I_{sm}(p)$. -/
theorem mainardi_codazzi {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) (s t l : Fin 2) :
    Curvilinear.partialDeriv s (fun q ↦ secondFundFormMat σ q t l) p -
        ∑ m : Fin 2, christoffelSecond σ p m s l * secondFundFormMat σ p t m =
      Curvilinear.partialDeriv t (fun q ↦ secondFundFormMat σ q s l) p -
        ∑ m : Fin 2, christoffelSecond σ p m t l * secondFundFormMat σ p s m := by
  have hσ2 : ContDiffAt ℝ 2 σ p := hσ.of_le (by norm_num)
  have hstep : ∀ a b : Fin 2,
      Curvilinear.partialDeriv a (fun q ↦ secondFundFormMat σ q b l) p =
        inner ℝ (partialDerivVec a (fun q ↦ paramSecondDeriv σ q b l) p) (unitNormal σ p) -
          ∑ m : Fin 2, christoffelSecond σ p m b l * secondFundFormMat σ p a m := by
    intro a b
    rw [Curvilinear.partialDeriv_eq_fderiv]
    have hd := ((differentiableAt_paramSecondDeriv_local hσ b l).hasFDerivAt.inner ℝ
      (differentiableAt_unitNormal_local hσ2 hnc).hasFDerivAt).fderiv
    have hfun : (fun q ↦ secondFundFormMat σ q b l) =
        fun q ↦ inner ℝ (paramSecondDeriv σ q b l) (unitNormal σ q) := rfl
    rw [hfun, hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply]
    dsimp only [Prod.fst, Prod.snd]
    have hcomm1 : inner ℝ (paramSecondDeriv σ p b l) (partialDerivVec a (unitNormal σ) p) +
        inner ℝ (partialDerivVec a (fun q ↦ paramSecondDeriv σ q b l) p) (unitNormal σ p) =
      inner ℝ (partialDerivVec a (fun q ↦ paramSecondDeriv σ q b l) p) (unitNormal σ p) +
        inner ℝ (paramSecondDeriv σ p b l) (partialDerivVec a (unitNormal σ) p) := add_comm _ _
    change inner ℝ (paramSecondDeriv σ p b l) (partialDerivVec a (unitNormal σ) p) +
      inner ℝ (partialDerivVec a (fun q ↦ paramSecondDeriv σ q b l) p) (unitNormal σ p) = _
    rw [hcomm1, paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc b l,
      inner_add_left, sum_inner, real_inner_smul_left,
      real_inner_comm (partialDerivVec a (unitNormal σ) p) (unitNormal σ p),
      inner_partialDerivVec_unitNormal_self hσ2 hnc a, mul_zero, add_zero]
    simp only [real_inner_smul_left, inner_paramTangent_partialDerivVec_unitNormal hσ2 hnc a,
      mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hstep s t, hstep t s, partialDerivVec_paramSecondDeriv_comm hσ s t l]
  have hΓ2 : ∀ m : Fin 2, christoffelSecond σ p m t l = christoffelSecond σ p m l t := fun m ↦
    christoffelSecond_comm hσ2 m t l
  have hΓ3 : ∀ m : Fin 2, christoffelSecond σ p m s l = christoffelSecond σ p m l s := fun m ↦
    christoffelSecond_comm hσ2 m s l
  have hII_m1 : ∀ m : Fin 2, secondFundFormMat σ p s m = secondFundFormMat σ p m s := fun m ↦
    (secondFundFormMat_isSymm hσ2).apply m s
  have hII_m2 : ∀ m : Fin 2, secondFundFormMat σ p t m = secondFundFormMat σ p m t := fun m ↦
    (secondFundFormMat_isSymm hσ2).apply m t
  simp only [hΓ2, hΓ3, hII_m1, hII_m2]
  ring

end WeingartenAndCodazzi

/-! ### Stamatakis--Al-Zoubi decomposition of $\Delta^{II} N$ -/

section SecondFormLaplacianUnitNormal

private lemma differentiableAt_secondFundFormMat_entry {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) (t l : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ secondFundFormMat σ q t l) p :=
  (differentiableAt_paramSecondDeriv_local hσ t l).inner ℝ
    (differentiableAt_unitNormal_local (hσ.of_le (by norm_num)) hnc)

private lemma differentiableAt_firstFundForm_entry_local {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ firstFundForm σ q i j) p :=
  (differentiableAt_paramTangent_local hσ i).inner ℝ (differentiableAt_paramTangent_local hσ j)

private lemma differentiableAt_invFirstFundForm_entry {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (l k : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ invFirstFundForm σ q l k) p := by
  have hdet_ne : (firstFundForm σ p).det ≠ 0 := ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  have hd_entry : ∀ i j : Fin 2, DifferentiableAt ℝ (fun q ↦ firstFundForm σ q i j) p :=
    fun i j ↦ differentiableAt_firstFundForm_entry_local hσ i j
  have hdet_eq : (fun q ↦ (firstFundForm σ q).det) =
      fun q ↦ firstFundForm σ q 0 0 * firstFundForm σ q 1 1 -
        firstFundForm σ q 0 1 * firstFundForm σ q 1 0 := by
    funext q; exact Matrix.det_fin_two (firstFundForm σ q)
  have hdet_diff : DifferentiableAt ℝ (fun q ↦ (firstFundForm σ q).det) p := by
    rw [hdet_eq]
    exact ((hd_entry 0 0).mul (hd_entry 1 1)).sub ((hd_entry 0 1).mul (hd_entry 1 0))
  have hadj_diff : DifferentiableAt ℝ (fun q ↦ (firstFundForm σ q).adjugate l k) p :=
    Matrix.differentiableAt_adjugate_apply (firstFundForm σ) p hd_entry l k
  have hfun : (fun q ↦ invFirstFundForm σ q l k) =
      fun q ↦ ((firstFundForm σ q).det)⁻¹ * (firstFundForm σ q).adjugate l k := by
    funext q
    change ((firstFundForm σ q)⁻¹) l k = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rfl
  rw [hfun]
  exact (hdet_diff.inv hdet_ne).mul hadj_diff

private lemma partialDerivVec_second_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) (s t : Fin 2) :
    partialDerivVec s (partialDerivVec t (unitNormal σ)) p =
      -∑ l : Fin 2, ∑ k : Fin 2,
        ((Curvilinear.partialDeriv s (fun q ↦ secondFundFormMat σ q t l) p *
            invFirstFundForm σ p l k +
          secondFundFormMat σ p t l *
            Curvilinear.partialDeriv s (fun q ↦ invFirstFundForm σ q l k) p) •
              paramTangent σ p k +
          (secondFundFormMat σ p t l * invFirstFundForm σ p l k) •
            paramSecondDeriv σ p s k) := by
  have hσ2 : ContDiffAt ℝ 2 σ p := hσ.of_le (by norm_num)
  have hnc_diff := differentiableAt_normalCross_local hσ2
  have hev : partialDerivVec t (unitNormal σ) =ᶠ[nhds p]
      fun q ↦ -∑ l : Fin 2, ∑ k : Fin 2,
        (secondFundFormMat σ q t l * invFirstFundForm σ q l k) • paramTangent σ q k := by
    filter_upwards [hσ.eventually (by simp), hnc_diff.continuousAt.eventually_ne hnc] with q hq hncq
    exact partialDeriv_unitNormal_eq (hq.of_le (by norm_num)) hncq t
  have hterm : ∀ l k : Fin 2,
      HasFDerivAt (fun q ↦ (secondFundFormMat σ q t l * invFirstFundForm σ q l k) •
        paramTangent σ q k)
        ((fderiv ℝ (fun q ↦ secondFundFormMat σ q t l * invFirstFundForm σ q l k) p).smulRight
            (paramTangent σ p k) +
          (secondFundFormMat σ p t l * invFirstFundForm σ p l k) •
            fderiv ℝ (fun q ↦ paramTangent σ q k) p) p := by
    intro l k
    have h1 : DifferentiableAt ℝ (fun q ↦ secondFundFormMat σ q t l * invFirstFundForm σ q l k) p :=
      (differentiableAt_secondFundFormMat_entry hσ hnc t l).mul
        (differentiableAt_invFirstFundForm_entry hσ2 hnc l k)
    have h2 := (differentiableAt_paramTangent_local hσ2 k).hasFDerivAt
    have hsm := h1.hasFDerivAt.smul h2
    rw [add_comm] at hsm
    exact hsm
  have hsum : HasFDerivAt
      (fun q ↦ -∑ l : Fin 2, ∑ k : Fin 2,
        (secondFundFormMat σ q t l * invFirstFundForm σ q l k) • paramTangent σ q k)
      (-∑ l : Fin 2, ∑ k : Fin 2,
        ((fderiv ℝ (fun q ↦ secondFundFormMat σ q t l * invFirstFundForm σ q l k) p).smulRight
            (paramTangent σ p k) +
          (secondFundFormMat σ p t l * invFirstFundForm σ p l k) •
            fderiv ℝ (fun q ↦ paramTangent σ q k) p)) p := by
    have h1 := HasFDerivAt.sum fun l (_ : l ∈ (Finset.univ : Finset (Fin 2))) ↦
      HasFDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 2))) ↦ hterm l k
    exact h1.neg
  have hd := hsum.congr_of_eventuallyEq hev
  have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ³ ↦ L (EuclideanSpace.single s 1)) hd.fderiv
  simp only [neg_apply, sum_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply] at hval
  change (fderiv ℝ (partialDerivVec t (unitNormal σ)) p) (EuclideanSpace.single s 1) = _
  rw [hval]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  have hmul_deriv : fderiv ℝ (fun q ↦ secondFundFormMat σ q t l * invFirstFundForm σ q l k) p
      (EuclideanSpace.single s 1) =
      Curvilinear.partialDeriv s (fun q ↦ secondFundFormMat σ q t l) p *
        invFirstFundForm σ p l k +
      secondFundFormMat σ p t l *
        Curvilinear.partialDeriv s (fun q ↦ invFirstFundForm σ q l k) p := by
    rw [← Curvilinear.partialDeriv_eq_fderiv]
    exact Curvilinear.partialDeriv_mul (differentiableAt_secondFundFormMat_entry hσ hnc t l)
      (differentiableAt_invFirstFundForm_entry hσ2 hnc l k) s
  rw [hmul_deriv]
  rfl

private lemma partialDeriv_gaussCurvature_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) (s : Fin 2) :
    Curvilinear.partialDeriv s (gaussCurvature σ) p =
      (Curvilinear.partialDeriv s (fun q ↦ (secondFundFormMat σ q).det) p *
          (firstFundForm σ p).det -
        (secondFundFormMat σ p).det *
          Curvilinear.partialDeriv s (fun q ↦ (firstFundForm σ q).det) p) /
        ((firstFundForm σ p).det) ^ 2 := by
  have hσ2 : ContDiffAt ℝ 2 σ p := hσ.of_le (by norm_num)
  have hnc_diff := differentiableAt_normalCross_local hσ2
  have hev : gaussCurvature σ =ᶠ[nhds p]
      fun q ↦ (secondFundFormMat σ q).det / (firstFundForm σ q).det := by
    filter_upwards [hnc_diff.continuousAt.eventually_ne hnc] with q hncq
    exact gaussCurvature_eq_det_div hncq
  rw [Curvilinear.partialDeriv_congr_eventuallyEq hev s]
  have hdII : ∀ i j : Fin 2, DifferentiableAt ℝ (fun q ↦ secondFundFormMat σ q i j) p :=
    fun i j ↦ differentiableAt_secondFundFormMat_entry hσ hnc i j
  have hdetII_eq : (fun q ↦ (secondFundFormMat σ q).det) =
      fun q ↦ secondFundFormMat σ q 0 0 * secondFundFormMat σ q 1 1 -
        secondFundFormMat σ q 0 1 * secondFundFormMat σ q 1 0 := by
    funext q; exact Matrix.det_fin_two (secondFundFormMat σ q)
  have hdetII_diff : DifferentiableAt ℝ (fun q ↦ (secondFundFormMat σ q).det) p := by
    rw [hdetII_eq]
    exact ((hdII 0 0).mul (hdII 1 1)).sub ((hdII 0 1).mul (hdII 1 0))
  have hdI : ∀ i j : Fin 2, DifferentiableAt ℝ (fun q ↦ firstFundForm σ q i j) p :=
    fun i j ↦ differentiableAt_firstFundForm_entry_local hσ2 i j
  have hdetI_eq : (fun q ↦ (firstFundForm σ q).det) =
      fun q ↦ firstFundForm σ q 0 0 * firstFundForm σ q 1 1 -
        firstFundForm σ q 0 1 * firstFundForm σ q 1 0 := by
    funext q; exact Matrix.det_fin_two (firstFundForm σ q)
  have hdetI_diff : DifferentiableAt ℝ (fun q ↦ (firstFundForm σ q).det) p := by
    rw [hdetI_eq]
    exact ((hdI 0 0).mul (hdI 1 1)).sub ((hdI 0 1).mul (hdI 1 0))
  have hdetI_ne : (firstFundForm σ p).det ≠ 0 :=
    ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  exact Curvilinear.partialDeriv_div hdetII_diff hdetI_diff hdetI_ne s

private lemma partialDeriv_det_secondFundFormMat {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) (s : Fin 2) :
    Curvilinear.partialDeriv s (fun q ↦ (secondFundFormMat σ q).det) p =
      Curvilinear.partialDeriv s (fun q ↦ secondFundFormMat σ q 0 0) p *
          secondFundFormMat σ p 1 1 +
        secondFundFormMat σ p 0 0 *
          Curvilinear.partialDeriv s (fun q ↦ secondFundFormMat σ q 1 1) p -
        2 * secondFundFormMat σ p 0 1 *
          Curvilinear.partialDeriv s (fun q ↦ secondFundFormMat σ q 0 1) p := by
  have hev : (fun q ↦ (secondFundFormMat σ q).det) =ᶠ[nhds p]
      fun q ↦ secondFundFormMat σ q 0 0 * secondFundFormMat σ q 1 1 -
        secondFundFormMat σ q 0 1 * secondFundFormMat σ q 0 1 := by
    filter_upwards [hσ.eventually (by simp)] with q hq
    rw [Matrix.det_fin_two, (secondFundFormMat_isSymm (hq.of_le (by norm_num))).apply 0 1]
  rw [Curvilinear.partialDeriv_congr_eventuallyEq hev s, Curvilinear.partialDeriv_eq_fderiv]
  have hd00 := (differentiableAt_secondFundFormMat_entry hσ hnc 0 0).hasFDerivAt
  have hd11 := (differentiableAt_secondFundFormMat_entry hσ hnc 1 1).hasFDerivAt
  have hd01 := (differentiableAt_secondFundFormMat_entry hσ hnc 0 1).hasFDerivAt
  have hderiv := ((hd00.mul hd11).sub (hd01.mul hd01)).fderiv
  erw [hderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, ← Curvilinear.partialDeriv_eq_fderiv]
  ring

private lemma partialDeriv_det_firstFundForm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (s : Fin 2) :
    Curvilinear.partialDeriv s (fun q ↦ (firstFundForm σ q).det) p =
      Curvilinear.partialDeriv s (fun q ↦ firstFundForm σ q 0 0) p *
          firstFundForm σ p 1 1 +
        firstFundForm σ p 0 0 *
          Curvilinear.partialDeriv s (fun q ↦ firstFundForm σ q 1 1) p -
        2 * firstFundForm σ p 0 1 *
          Curvilinear.partialDeriv s (fun q ↦ firstFundForm σ q 0 1) p := by
  have hfun : (fun q ↦ (firstFundForm σ q).det) =
      fun q ↦ firstFundForm σ q 0 0 * firstFundForm σ q 1 1 -
        firstFundForm σ q 0 1 * firstFundForm σ q 0 1 := by
    funext q
    rw [Matrix.det_fin_two, (firstFundForm_isSymm σ q).apply 0 1]
  rw [hfun, Curvilinear.partialDeriv_eq_fderiv]
  have hd00 := (differentiableAt_firstFundForm_entry_local hσ 0 0).hasFDerivAt
  have hd11 := (differentiableAt_firstFundForm_entry_local hσ 1 1).hasFDerivAt
  have hd01 := (differentiableAt_firstFundForm_entry_local hσ 0 1).hasFDerivAt
  have hderiv := ((hd00.mul hd11).sub (hd01.mul hd01)).fderiv
  erw [hderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, ← Curvilinear.partialDeriv_eq_fderiv]
  ring

private lemma inv_matrix_fin2_entry (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    M⁻¹ i j = M.det⁻¹ * M.adjugate i j := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

/-- **Stamatakis--Al-Zoubi decomposition of $\Delta^{II} N$.** At any `C³` regular point
(`normalCross σ p ≠ 0`) with nonvanishing Gaussian curvature (`gaussCurvature σ p ≠ 0`),
$$\Delta^{II} N(p) = \frac{1}{2K(p)}\,\mathrm{grad}^I(K)(p) + 2H(p)\,N(p).$$ -/
theorem beltramiSecondParamVec_unitNormal_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 3 σ p) (hnc : normalCross σ p ≠ 0) (hK : gaussCurvature σ p ≠ 0) :
    beltramiSecondParamVec (secondFundFormMat σ) (unitNormal σ) p =
      ((2 * gaussCurvature σ p)⁻¹) • firstFundGrad σ (gaussCurvature σ) p +
        (2 * meanCurvature σ p) • unitNormal σ p := by
  have hσ2 : ContDiffAt ℝ 2 σ p := hσ.of_le (by norm_num)
  have hnc_diff := differentiableAt_normalCross_local hσ2
  have hdetI_ne : (firstFundForm σ p).det ≠ 0 :=
    ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  have hK_eq : gaussCurvature σ p = (secondFundFormMat σ p).det / (firstFundForm σ p).det :=
    gaussCurvature_eq_det_div hnc
  have hdetII_ne : (secondFundFormMat σ p).det ≠ 0 := by
    intro h0
    rw [hK_eq, h0, zero_div] at hK
    exact hK rfl
  have hN_ev_diff : ∀ᶠ q in nhds p, DifferentiableAt ℝ (unitNormal σ) q := by
    filter_upwards [hσ.eventually (by simp), hnc_diff.continuousAt.eventually_ne hnc] with q hq hncq
    exact differentiableAt_unitNormal_local (hq.of_le (by norm_num)) hncq
  have hdN_diff : ∀ t : Fin 2, DifferentiableAt ℝ (partialDerivVec t (unitNormal σ)) p := by
    intro t
    have hev : partialDerivVec t (unitNormal σ) =ᶠ[nhds p]
        fun q ↦ -∑ l : Fin 2, ∑ k : Fin 2,
          (secondFundFormMat σ q t l * invFirstFundForm σ q l k) • paramTangent σ q k := by
      filter_upwards [hσ.eventually (by simp), hnc_diff.continuousAt.eventually_ne hnc] with
        q hq hncq
      exact partialDeriv_unitNormal_eq (hq.of_le (by norm_num)) hncq t
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine (DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_sum fun k _ ↦ ?_).neg
    exact ((differentiableAt_secondFundFormMat_entry hσ hnc t l).mul
      (differentiableAt_invFirstFundForm_entry hσ2 hnc l k)).smul
      (differentiableAt_paramTangent_local hσ2 k)
  have hLHS_vec : beltramiSecondParamVec (secondFundFormMat σ) (unitNormal σ) p =
      -∑ s : Fin 2, ∑ t : Fin 2, (secondFundFormMat σ p)⁻¹ s t •
        (partialDerivVec s (partialDerivVec t (unitNormal σ)) p -
          ∑ r : Fin 2, metricChristoffelSecond (secondFundFormMat σ) p r s t •
            partialDerivVec r (unitNormal σ) p) := by
    ext i
    simp only [beltramiSecondParamVec_apply, beltramiSecondParam_def]
    have h1 : ∀ k : Fin 2,
        Curvilinear.partialDeriv k (fun q ↦ ofLp (unitNormal σ q) i) p =
          ofLp (partialDerivVec k (unitNormal σ) p) i := fun k ↦
      partialDeriv_proj_eq (differentiableAt_unitNormal_local hσ2 hnc) k i
    have h2 : ∀ s t : Fin 2,
        Curvilinear.partialDeriv s
            (Curvilinear.partialDeriv t (fun q ↦ ofLp (unitNormal σ q) i)) p =
          ofLp (partialDerivVec s (partialDerivVec t (unitNormal σ)) p) i := by
      intro s t
      have hev_t : Curvilinear.partialDeriv t (fun q ↦ ofLp (unitNormal σ q) i) =ᶠ[nhds p]
          fun q ↦ ofLp (partialDerivVec t (unitNormal σ) q) i := by
        filter_upwards [hN_ev_diff] with q hNq
        exact partialDeriv_proj_eq hNq t i
      rw [Curvilinear.partialDeriv_congr_eventuallyEq hev_t s]
      exact partialDeriv_proj_eq (hdN_diff t) s i
    simp only [h1, h2, ofLp_neg, ofLp_sum, ofLp_smul, ofLp_sub, Pi.neg_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hLHS_vec, firstFundGrad_def]
  simp only [Fin.sum_univ_two]
  rw [partialDerivVec_second_unitNormal hσ hnc 0 0, partialDerivVec_second_unitNormal hσ hnc 0 1,
    partialDerivVec_second_unitNormal hσ hnc 1 0, partialDerivVec_second_unitNormal hσ hnc 1 1,
    partialDeriv_gaussCurvature_eq hσ hnc 0, partialDeriv_gaussCurvature_eq hσ hnc 1]
  simp only [Fin.sum_univ_two, partialDerivVec, partialDeriv_unitNormal_eq hσ2 hnc,
    partialDeriv_invFirstFundForm_entry hσ2 hnc, partialDeriv_firstFundForm_eq hσ2,
    paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc,
    meanCurvature_eq_div_symm hσ2 hnc, gaussCurvature_eq_det_div hnc,
    partialDeriv_det_secondFundFormMat hσ hnc, partialDeriv_det_firstFundForm hσ2]
  have hdb10 : ∀ s : Fin 2,
      Curvilinear.partialDeriv s (fun q ↦ secondFundFormMat σ q 1 0) p =
        Curvilinear.partialDeriv s (fun q ↦ secondFundFormMat σ q 0 1) p := by
    intro s
    have hsym : (fun q ↦ secondFundFormMat σ q 1 0) =ᶠ[nhds p]
        fun q ↦ secondFundFormMat σ q 0 1 := by
      filter_upwards [hσ.eventually (by simp)] with q hq
      exact (secondFundFormMat_isSymm (hq.of_le (by norm_num))).apply 0 1
    exact Curvilinear.partialDeriv_congr_eventuallyEq hsym s
  simp only [hdb10, metricChristoffelSecond_def, christoffelSecond_def,
    invFirstFundForm_def, inv_matrix_fin2_entry (secondFundFormMat σ p),
    inv_matrix_fin2_entry (firstFundForm σ p)]
  have hI_symm : firstFundForm σ p 1 0 = firstFundForm σ p 0 1 :=
    (firstFundForm_isSymm σ p).apply 0 1
  have hII_symm : secondFundFormMat σ p 1 0 = secondFundFormMat σ p 0 1 :=
    (secondFundFormMat_isSymm hσ2).apply 0 1
  have hdetI_val : (firstFundForm σ p).det =
      firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hI_symm]; ring
  have hdetII_val : (secondFundFormMat σ p).det =
      secondFundFormMat σ p 0 0 * secondFundFormMat σ p 1 1 - secondFundFormMat σ p 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hII_symm]; ring
  have hdetI_val' : firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 ≠ 0 :=
    hdetI_val ▸ hdetI_ne
  have hdetII_val' : secondFundFormMat σ p 0 0 * secondFundFormMat σ p 1 1 -
      secondFundFormMat σ p 0 1 ^ 2 ≠ 0 := hdetII_val ▸ hdetII_ne
  have hΓ_symm : ∀ a b c : Fin 2, christoffelFirst σ p a b c = christoffelFirst σ p b a c :=
    fun a b c ↦ christoffelFirst_comm hσ2 a b c
  have hmc_00_1_raw :
      Curvilinear.partialDeriv 1 (fun q ↦ secondFundFormMat σ q 0 0) p =
        Curvilinear.partialDeriv 0 (fun q ↦ secondFundFormMat σ q 0 1) p +
          ∑ m : Fin 2, christoffelSecond σ p m 1 0 * secondFundFormMat σ p 0 m -
          ∑ m : Fin 2, christoffelSecond σ p m 0 0 * secondFundFormMat σ p 1 m := by
    have hmc := mainardi_codazzi hσ hnc 1 0 0
    rw [hdb10 0] at hmc
    linarith
  have hmc_11_0_raw :
      Curvilinear.partialDeriv 0 (fun q ↦ secondFundFormMat σ q 1 1) p =
        Curvilinear.partialDeriv 1 (fun q ↦ secondFundFormMat σ q 0 1) p +
          ∑ m : Fin 2, christoffelSecond σ p m 0 1 * secondFundFormMat σ p 1 m -
          ∑ m : Fin 2, christoffelSecond σ p m 1 1 * secondFundFormMat σ p 0 m := by
    have hmc := mainardi_codazzi hσ hnc 0 1 1
    linarith
  simp only [christoffelSecond_def, invFirstFundForm_def,
    inv_matrix_fin2_entry (firstFundForm σ p)] at hmc_00_1_raw hmc_11_0_raw
  simp only [Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hI_symm, hII_symm, hdetI_val, hdetII_val,
    hΓ_symm 1 0 0, hΓ_symm 1 0 1] at *
  generalize hg00 : firstFundForm σ p 0 0 = g00 at *
  generalize hg01 : firstFundForm σ p 0 1 = g01 at *
  generalize hg11 : firstFundForm σ p 1 1 = g11 at *
  generalize hb00 : secondFundFormMat σ p 0 0 = b00 at *
  generalize hb01 : secondFundFormMat σ p 0 1 = b01 at *
  generalize hb11 : secondFundFormMat σ p 1 1 = b11 at *
  generalize hΓ000 : christoffelFirst σ p 0 0 0 = Γ000 at *
  generalize hΓ001 : christoffelFirst σ p 0 0 1 = Γ001 at *
  generalize hΓ010 : christoffelFirst σ p 0 1 0 = Γ010 at *
  generalize hΓ011 : christoffelFirst σ p 0 1 1 = Γ011 at *
  generalize hΓ110 : christoffelFirst σ p 1 1 0 = Γ110 at *
  generalize hΓ111 : christoffelFirst σ p 1 1 1 = Γ111 at *
  have h10_0 : Curvilinear.partialDeriv 0 (fun q ↦ secondFundFormMat σ q 1 0) p =
      Curvilinear.partialDeriv 0 (fun q ↦ secondFundFormMat σ q 0 1) p := hdb10 0
  have h10_1 : Curvilinear.partialDeriv 1 (fun q ↦ secondFundFormMat σ q 1 0) p =
      Curvilinear.partialDeriv 1 (fun q ↦ secondFundFormMat σ q 0 1) p := hdb10 1
  generalize hdb00_0 :
      Curvilinear.partialDeriv 0 (fun q ↦ secondFundFormMat σ q 0 0) p = db00_0 at *
  generalize hdb01_0 :
      Curvilinear.partialDeriv 0 (fun q ↦ secondFundFormMat σ q 0 1) p = db01_0 at *
  generalize hdb10_0 :
      Curvilinear.partialDeriv 0 (fun q ↦ secondFundFormMat σ q 1 0) p = db10_0 at *
  generalize hdb11_0 :
      Curvilinear.partialDeriv 0 (fun q ↦ secondFundFormMat σ q 1 1) p = db11_0 at *
  generalize hdb00_1 :
      Curvilinear.partialDeriv 1 (fun q ↦ secondFundFormMat σ q 0 0) p = db00_1 at *
  generalize hdb01_1 :
      Curvilinear.partialDeriv 1 (fun q ↦ secondFundFormMat σ q 0 1) p = db01_1 at *
  generalize hdb10_1 :
      Curvilinear.partialDeriv 1 (fun q ↦ secondFundFormMat σ q 1 0) p = db10_1 at *
  generalize hdb11_1 :
      Curvilinear.partialDeriv 1 (fun q ↦ secondFundFormMat σ q 1 1) p = db11_1 at *
  rw [h10_0, h10_1, hmc_00_1_raw, hmc_11_0_raw]
  generalize hT0 : paramTangent σ p 0 = T0
  generalize hT1 : paramTangent σ p 1 = T1
  generalize hN : unitNormal σ p = N
  generalize hD1 : g00 * g11 - g01 ^ 2 = D1 at *
  generalize hD2 : b00 * b11 - b01 ^ 2 = D2 at *
  clear hLHS_vec hmc_00_1_raw hmc_11_0_raw
  let F (a0 a1 an : ℝ) : ℝ³ := a0 • T0 + a1 • T1 + an • N
  have hT0_F : T0 = F 1 0 0 := by simp [F]
  have hT1_F : T1 = F 0 1 0 := by simp [F]
  have hN_F : N = F 0 0 1 := by simp [F]
  have hF_add : ∀ a0 a1 an b0 b1 bn : ℝ,
      F a0 a1 an + F b0 b1 bn = F (a0 + b0) (a1 + b1) (an + bn) := fun _ _ _ _ _ _ ↦ by
    simp only [F, add_smul]; abel
  have hF_sub : ∀ a0 a1 an b0 b1 bn : ℝ,
      F a0 a1 an - F b0 b1 bn = F (a0 - b0) (a1 - b1) (an - bn) := fun _ _ _ _ _ _ ↦ by
    simp only [F, sub_eq_add_neg, neg_add, neg_smul, add_smul]; abel
  have hF_neg : ∀ a0 a1 an : ℝ, -(F a0 a1 an) = F (-a0) (-a1) (-an) := fun _ _ _ ↦ by
    simp only [F, neg_smul, neg_add]
  have hF_smul : ∀ (c a0 a1 an : ℝ), c • F a0 a1 an = F (c * a0) (c * a1) (c * an) :=
    fun _ _ _ _ ↦ by simp only [F, smul_add, smul_smul]
  have hF_eq : ∀ a0 a1 an b0 b1 bn : ℝ,
      a0 = b0 → a1 = b1 → an = bn → F a0 a1 an = F b0 b1 bn := fun _ _ _ _ _ _ h1 h2 h3 ↦ by
    rw [h1, h2, h3]
  rw [hT0_F, hT1_F, hN_F]
  simp only [hF_smul, hF_add, hF_sub, hF_neg]
  refine hF_eq _ _ _ _ _ _ ?_ ?_ ?_
  all_goals
    field_simp [hdetI_val', hdetII_val']
    subst hD1 hD2
    ring

end SecondFormLaplacianUnitNormal

end ParametricSurface
