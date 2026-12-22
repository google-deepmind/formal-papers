module

public import PaperLib.Geometry.Riemannian.ImmersionGaussEquation
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import PaperLib.Probability.Diffusion.RiemannianBrownian
public import PaperLib.Probability.StochasticCalculus.MultidimIto
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitzSDE
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence

import PaperLib.Geometry.Riemannian.NashSmoothProof
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

/-!
# Extrinsic Hsu–Itô SDE Construction on Embedded Riemannian Submanifolds

This module develops the extrinsic Hsu–Stroock–Varadhan Euclidean Itô stochastic differential
equation for Riemannian Brownian motion via Nash's smooth isometric embedding and tubular
neighborhood retractions:

1. **Extrinsic tangent projection matrix and mean curvature regularity**:
   `PaperLib.ProbabilityTheory.immersionProjMatrix` defines the ambient orthogonal projection matrix
   onto $df_x(T_x M) \subseteq \mathbb{R}^N$, proves orthonormal-basis independence, symmetry,
   idempotence, and $C^\infty$ regularity alongside `RiemannianGeometry.immersionMeanCurvature`,
   and establishes the extrinsic Laplace–Beltrami generator identity
   `PaperLib.ProbabilityTheory.halfLaplaceBeltrami_comp_isometricImmersion`.
2. **Compactly truncated Lipschitz Hsu SDE and normal-distance Grönwall invariance**:
   `PaperLib.ProbabilityTheory.exists_truncatedExtrinsicBrownianSDE_family` embeds any proper smooth
   boundaryless Riemannian manifold $(M, g)$ isometrically into $\mathbb{R}^N$ via Nash's theorem,
   chooses a global smooth tubular retraction $(W, r)$, and constructs a consistent sequence of
   globally Lipschitz truncated Itô SDE solutions $(Z_k)_{k \in \mathbb{N}}$ on canonical Wiener
   space whose sample paths remain almost surely on $f(M)$ inside $f(B(y, k + 3))$.

## Main declarations

* `PaperLib.ProbabilityTheory.immersionProjMatrix`: ambient tangent projection matrix of a smooth
  map $f : M \to \mathbb{R}^N$.
* `PaperLib.ProbabilityTheory.contMDiff_immersionProjMatrix`,
  `PaperLib.ProbabilityTheory.contMDiff_immersionMeanCurvature`: $C^\infty$ smoothness of the
  extrinsic dispersion and mean-curvature drift fields.
* `PaperLib.ProbabilityTheory.halfLaplaceBeltrami_comp_isometricImmersion`: extrinsic Hsu generator
  identity for $\frac{1}{2}\Delta_M(\Phi \circ f)$ on $C^2$ ambient observables.
* `PaperLib.ProbabilityTheory.exists_truncatedExtrinsicBrownianSDE_family`: sequence of globally
  Lipschitz Euclidean SDE solutions remaining almost surely on the embedded manifold.

## References

* E. P. Hsu, *Stochastic Analysis on Manifolds*, Graduate Studies in Mathematics 38, American
  Mathematical Society, 2002, Chapter 3.
* D. W. Stroock, *An Introduction to Markov Processes*, Springer, 2005.
* Karen Habermann, Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*,
  arXiv:2510.24593 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory ProbabilityTheory Riemannian.Tensor Set TauCeti
  TauCeti.Probability
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

local notation "Euc(" n ")" => EuclideanSpace ℝ (Fin n)

section ExtrinsicGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Ambient `N × N` matrix of the orthogonal projection onto `df_x(T_x M)` in `ℝ^N` for a map
`f : M → EuclideanSpace ℝ (Fin N)`, defined as the trace in `stdOrthonormalBasis` of
`(u, v) ↦ (df_x u)_i (df_x v)_j`. -/
def immersionProjMatrix (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} (f : M → Euc(N)) (x : M) : Matrix (Fin N) (Fin N) ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  Matrix.of fun i j ↦ ∑ α, (mvfderiv I f x (b α)).ofLp i * (mvfderiv I f x (b α)).ofLp j

theorem immersionProjMatrix_apply (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} (f : M → Euc(N)) (x : M) (i j : Fin N) :
    immersionProjMatrix I f x i j =
      ∑ α, (mvfderiv I f x (stdOrthonormalBasis ℝ (TangentSpace I x) α)).ofLp i *
        (mvfderiv I f x (stdOrthonormalBasis ℝ (TangentSpace I x) α)).ofLp j := by
  unfold immersionProjMatrix
  rfl

/-- Orthonormal-basis independence of `immersionProjMatrix`. -/
theorem immersionProjMatrix_apply_eq_sum {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} (f : M → Euc(N)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (i j : Fin N) :
    immersionProjMatrix I f x i j =
      ∑ α : ι, (mvfderiv I f x (b α)).ofLp i * (mvfderiv I f x (b α)).ofLp j := by
  let li : TangentSpace I x →ₗ[ℝ] ℝ :=
    ((EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).comp (mvfderiv I f x)).toLinearMap
  let lj : TangentSpace I x →ₗ[ℝ] ℝ :=
    ((EuclideanSpace.proj j : Euc(N) →L[ℝ] ℝ).comp (mvfderiv I f x)).toLinearMap
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) := (LinearMap.mul ℝ ℝ).compl₁₂ li lj
  have h1 : (∑ α, (mvfderiv I f x (stdOrthonormalBasis ℝ (TangentSpace I x) α)).ofLp i *
      (mvfderiv I f x (stdOrthonormalBasis ℝ (TangentSpace I x) α)).ofLp j) =
      LinearMap.BilinMap.metricTrace B :=
    (LinearMap.BilinMap.metricTrace_eq_sum B (stdOrthonormalBasis ℝ (TangentSpace I x))).symm
  have h2 : (∑ α : ι, (mvfderiv I f x (b α)).ofLp i * (mvfderiv I f x (b α)).ofLp j) =
      LinearMap.BilinMap.metricTrace B :=
    (LinearMap.BilinMap.metricTrace_eq_sum B b).symm
  exact h1.trans h2.symm

theorem immersionProjMatrix_symm {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} (f : M → Euc(N)) (x : M) (i j : Fin N) :
    immersionProjMatrix I f x i j = immersionProjMatrix I f x j i := by
  simp only [immersionProjMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

omit [FiniteDimensional ℝ E] in
private lemma contMDiffOn_sum_finset {ι : Type*} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {g : ι → M → F} {U : Set M}
    (hg : ∀ i ∈ s, ContMDiffOn I 𝓘(ℝ, F) ∞ (g i) U) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ (fun y ↦ ∑ i ∈ s, g i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffOn_const
  | @insert i s hi ih =>
    have hstep := (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    exact hstep.congr fun y _ ↦ by simp [Finset.sum_insert hi]

/-- Each entry of `immersionProjMatrix I f` is smooth (`C^∞`) when `f` is `C^∞`. -/
theorem contMDiff_immersionProjMatrix {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} {f : M → Euc(N)} (hf : ContMDiff I 𝓘(ℝ, Euc(N)) ∞ f) (i j : Fin N) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ immersionProjMatrix I f x i j) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    have h : (∞ : ℕ∞ω) + 1 = ∞ := by simp
    simpa only [h] using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  intro x₀
  let tr := trivializationAt E (TangentSpace I) x₀
  have hX (α : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I I.tangent ∞
        (fun y ↦ TotalSpace.mk' E y (chartLocalFrame (I := I) x₀ α y)) tr.baseSet :=
    contMDiffOn_chartLocalFrame (I := I) (n := ∞) x₀ α
  have hV (α : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I 𝓘(ℝ, Euc(N)) ∞
        (fun y ↦ mvfderiv I f y (chartLocalFrame (I := I) x₀ α y)) tr.baseSet :=
    hf.contMDiffOn.contMDiffOn_mvfderiv_apply tr.open_baseSet (hX α) (by simp)
  have hterm (α β : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ chartInvGramMatrix (I := I) x₀ y α β *
          ((mvfderiv I f y (chartLocalFrame (I := I) x₀ α y)).ofLp i *
            (mvfderiv I f y (chartLocalFrame (I := I) x₀ β y)).ofLp j))
        tr.baseSet := by
    have hg : ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ chartInvGramMatrix (I := I) x₀ y α β) tr.baseSet :=
      contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) x₀ α β
    have hi : ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ (mvfderiv I f y (chartLocalFrame (I := I) x₀ α y)).ofLp i) tr.baseSet :=
      ((EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).contDiff.contMDiff).comp_contMDiffOn (hV α)
    have hj : ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ (mvfderiv I f y (chartLocalFrame (I := I) x₀ β y)).ofLp j) tr.baseSet :=
      ((EuclideanSpace.proj j : Euc(N) →L[ℝ] ℝ).contDiff.contMDiff).comp_contMDiffOn (hV β)
    exact hg.mul (hi.mul hj)
  have hsum : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ ∑ α, ∑ β, chartInvGramMatrix (I := I) x₀ y α β *
        ((mvfderiv I f y (chartLocalFrame (I := I) x₀ α y)).ofLp i *
          (mvfderiv I f y (chartLocalFrame (I := I) x₀ β y)).ofLp j))
      tr.baseSet :=
    contMDiffOn_sum_finset Finset.univ fun α _ ↦
      contMDiffOn_sum_finset Finset.univ fun β _ ↦ hterm α β
  have heq : EqOn (fun y ↦ immersionProjMatrix I f y i j)
      (fun y ↦ ∑ α, ∑ β, chartInvGramMatrix (I := I) x₀ y α β *
        ((mvfderiv I f y (chartLocalFrame (I := I) x₀ α y)).ofLp i *
          (mvfderiv I f y (chartLocalFrame (I := I) x₀ β y)).ofLp j))
      tr.baseSet := fun y hy ↦ by
    have hy_ch : y ∈ (chartAt H x₀).source := by
      change y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet at hy
      rwa [TangentBundle.trivializationAt_baseSet] at hy
    let li : TangentSpace I y →ₗ[ℝ] ℝ :=
      ((EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).comp (mvfderiv I f y)).toLinearMap
    let lj : TangentSpace I y →ₗ[ℝ] ℝ :=
      ((EuclideanSpace.proj j : Euc(N) →L[ℝ] ℝ).comp (mvfderiv I f y)).toLinearMap
    let B : LinearMap.BilinForm ℝ (TangentSpace I y) := (LinearMap.mul ℝ ℝ).compl₁₂ li lj
    dsimp only
    rw [immersionProjMatrix_apply]
    exact (LinearMap.BilinMap.metricTrace_eq_sum B
        (stdOrthonormalBasis ℝ (TangentSpace I y))).symm.trans
      (metricTrace_eq_sum_chartInvGramMatrix x₀ hy_ch B)
  exact (hsum.congr heq).contMDiffAt
    (tr.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀))

private lemma contMDiffOn_secondFundamentalForm_eval {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {X Y : Π y : M, TangentSpace I y} {U : Set M} (hU : IsOpen U)
    (hX : ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (X y)) U)
    (hY : ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (Y y)) U) :
    ContMDiffOn I 𝓘(ℝ, F) ∞
      (fun y ↦ RiemannianGeometry.immersionSecondFundamentalForm I f y (X y) (Y y)) U := by
  have hYd : ∀ y ∈ U, MDiffAt (T% Y) y := fun y hy ↦
    ((hY.mdifferentiableOn (by simp)) y hy).mdifferentiableAt (hU.mem_nhds hy)
  have hsplit : EqOn
      (fun y ↦ RiemannianGeometry.immersionSecondFundamentalForm I f y (X y) (Y y))
      (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I f z (Y z)) y (X y) -
        mvfderiv I f y (CovariantDerivative.leviCivitaConnection I M Y y (X y))) U :=
    fun y hy ↦ RiemannianGeometry.immersionSecondFundamentalForm_apply_of_mdifferentiableAt
      ((hf y).of_le (by simp)) (X y) (hYd y hy)
  have hf_mv : ContMDiff I.tangent 𝓘(ℝ, F) ∞
      (fun p : TangentBundle I M ↦ mvfderiv I f p.proj p.snd) :=
    hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)
  have hDY : ContMDiffOn I 𝓘(ℝ, F) ∞ (fun y ↦ mvfderiv I f y (Y y)) U :=
    hf.contMDiffOn.contMDiffOn_mvfderiv_apply hU hY (by simp)
  have hterm1 : ContMDiffOn I 𝓘(ℝ, F) ∞
      (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I f z (Y z)) y (X y)) U :=
    hDY.contMDiffOn_mvfderiv_apply hU hX (by simp)
  have hconn : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (CovariantDerivative.leviCivitaConnection I M Y y))
      U :=
    CovariantDerivative.contMDiffOn_leviCivitaConnection (n := ∞) (m := ∞) (k := ∞)
      hU (by simp) (by simp) hY
  have hconn_sec : ContMDiffOn I I.tangent ∞
      (fun y ↦ TotalSpace.mk' E y (CovariantDerivative.leviCivitaConnection I M Y y (X y))) U :=
    hconn.clm_bundle_apply hX
  have hterm2 : ContMDiffOn I 𝓘(ℝ, F) ∞
      (fun y ↦ mvfderiv I f y (CovariantDerivative.leviCivitaConnection I M Y y (X y))) U :=
    hf_mv.comp_contMDiffOn hconn_sec
  exact (hterm1.sub hterm2).congr hsplit

/-- The extrinsic mean curvature vector field `immersionMeanCurvature I f` of a smooth map
`f : M → F` is `C^∞`. -/
theorem contMDiff_immersionMeanCurvature {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    ContMDiff I 𝓘(ℝ, F) ∞ (RiemannianGeometry.immersionMeanCurvature I f) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    have h : (∞ : ℕ∞ω) + 1 = ∞ := by simp
    simpa only [h] using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  intro x₀
  let tr := trivializationAt E (TangentSpace I) x₀
  have hX (α : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I I.tangent ∞
        (fun y ↦ TotalSpace.mk' E y (chartLocalFrame (I := I) x₀ α y)) tr.baseSet :=
    contMDiffOn_chartLocalFrame (I := I) (n := ∞) x₀ α
  have hsum : ContMDiffOn I 𝓘(ℝ, F) ∞
      (fun y ↦ ∑ α, ∑ β, chartInvGramMatrix (I := I) x₀ y α β •
        RiemannianGeometry.immersionSecondFundamentalForm I f y
          (chartLocalFrame (I := I) x₀ α y) (chartLocalFrame (I := I) x₀ β y))
      tr.baseSet :=
    contMDiffOn_sum_finset Finset.univ fun α _ ↦
      contMDiffOn_sum_finset Finset.univ fun β _ ↦
        (contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) x₀ α β).smul
          (contMDiffOn_secondFundamentalForm_eval hf tr.open_baseSet (hX α) (hX β))
  have heq : EqOn (RiemannianGeometry.immersionMeanCurvature I f)
      (fun y ↦ ∑ α, ∑ β, chartInvGramMatrix (I := I) x₀ y α β •
        RiemannianGeometry.immersionSecondFundamentalForm I f y
          (chartLocalFrame (I := I) x₀ α y) (chartLocalFrame (I := I) x₀ β y))
      tr.baseSet := fun y hy ↦ by
    have hy_ch : y ∈ (chartAt H x₀).source := by
      change y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet at hy
      rwa [TangentBundle.trivializationAt_baseSet] at hy
    dsimp only
    refine ext_inner_left ℝ fun ν ↦ ?_
    let B : LinearMap.BilinForm ℝ (TangentSpace I y) :=
      (RiemannianGeometry.immersionSecondFundamentalForm I f y).compr₂ (innerₗ F ν)
    rw [RiemannianGeometry.immersionMeanCurvature_def, inner_sum]
    have htr1 : (∑ k, ⟪ν, RiemannianGeometry.immersionSecondFundamentalForm I f y
        (stdOrthonormalBasis ℝ (TangentSpace I y) k)
        (stdOrthonormalBasis ℝ (TangentSpace I y) k)⟫_ℝ) = LinearMap.BilinMap.metricTrace B :=
      (LinearMap.BilinMap.metricTrace_eq_sum B (stdOrthonormalBasis ℝ (TangentSpace I y))).symm
    rw [htr1, metricTrace_eq_sum_chartInvGramMatrix x₀ hy_ch B, inner_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [real_inner_smul_right]; rfl
  exact (hsum.congr heq).contMDiffAt
    (tr.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀))

/-- For an isometric immersion `f : M → ℝ^N`, `immersionProjMatrix I f x` is idempotent:
`∑ k, P_{ik} P_{jk} = P_{ij}`. -/
theorem sum_mul_immersionProjMatrix_eq {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} {f : M → Euc(N)}
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    (x : M) (i j : Fin N) :
    ∑ k : Fin N, immersionProjMatrix I f x i k * immersionProjMatrix I f x j k =
      immersionProjMatrix I f x i j := by
  classical
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have horth (α β : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ∑ k : Fin N, (mvfderiv I f x (b α)).ofLp k * (mvfderiv I f x (b β)).ofLp k =
        if α = β then 1 else 0 := by
    have h1 : ∑ k : Fin N, (mvfderiv I f x (b α)).ofLp k * (mvfderiv I f x (b β)).ofLp k =
        ⟪mvfderiv I f x (b α), mvfderiv I f x (b β)⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [h1, ← hg x (b α) (b β), b.inner_eq_ite]
  simp only [immersionProjMatrix_apply]
  change ∑ k : Fin N,
      (∑ α, (mvfderiv I f x (b α)).ofLp i * (mvfderiv I f x (b α)).ofLp k) *
      (∑ β, (mvfderiv I f x (b β)).ofLp j * (mvfderiv I f x (b β)).ofLp k) =
    ∑ α, (mvfderiv I f x (b α)).ofLp i * (mvfderiv I f x (b α)).ofLp j
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ β, (∑ k : Fin N,
      ((mvfderiv I f x (b α)).ofLp i * (mvfderiv I f x (b α)).ofLp k) *
        ((mvfderiv I f x (b β)).ofLp j * (mvfderiv I f x (b β)).ofLp k)) =
      (mvfderiv I f x (b α)).ofLp i * (mvfderiv I f x (b β)).ofLp j *
        (if α = β then 1 else 0) := fun β ↦ by
    rw [← horth α β, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hinner]
  simp

/-- Each column `k` of `immersionProjMatrix I f x` belongs to `range (mvfderiv I f x)`. -/
theorem exists_mvfderiv_eq_immersionProjMatrix_col {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} (f : M → Euc(N)) (x : M) (k : Fin N) :
    ∃ v : TangentSpace I x,
      ∀ i : Fin N, (mvfderiv I f x v).ofLp i = immersionProjMatrix I f x i k := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  refine ⟨∑ α, (mvfderiv I f x (b α)).ofLp k • b α, fun i ↦ ?_⟩
  rw [map_sum]
  simp_rw [map_smul]
  change (∑ α, (mvfderiv I f x (b α)).ofLp k • mvfderiv I f x (b α)).ofLp i = _
  simp only [immersionProjMatrix_apply]
  have hcoord : (∑ α, (mvfderiv I f x (b α)).ofLp k • mvfderiv I f x (b α)).ofLp i =
      ∑ α, (mvfderiv I f x (b α)).ofLp k * (mvfderiv I f x (b α)).ofLp i := by
    change (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ)
      (∑ α, (mvfderiv I f x (b α)).ofLp k • mvfderiv I f x (b α)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul]; rfl
  rw [hcoord]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

private lemma euc_eq_sum_single {N : ℕ} (u : Euc(N)) :
    u = ∑ i : Fin N, u.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [EuclideanSpace.single, Pi.single_apply]

private lemma clm_apply_eq_sum_single {N : ℕ} (L : Euc(N) →L[ℝ] ℝ) (u : Euc(N)) :
    L u = ∑ i : Fin N, u.ofLp i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [euc_eq_sum_single u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

private lemma clm2_apply_eq_sum_single {N : ℕ} (B : Euc(N) →L[ℝ] Euc(N) →L[ℝ] ℝ) (u v : Euc(N)) :
    B u v = ∑ i : Fin N, ∑ j : Fin N,
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * (u.ofLp i * v.ofLp j) := by
  rw [clm_apply_eq_sum_single (B u) v]
  conv_lhs =>
    arg 2; ext j
    rw [show B u (EuclideanSpace.single j 1) =
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp B) u from rfl,
      clm_apply_eq_sum_single _ u, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    ring

omit [FiniteDimensional ℝ E] in
private lemma mvfderiv_sum_finset {ι : Type*} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    (s : Finset ι) {g : ι → M → ℝ} {x : M}
    (hg : ∀ i ∈ s, MDiffAt (g i) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ∑ i ∈ s, g i y) x v = ∑ i ∈ s, mvfderiv I (g i) x v := by
  classical
  suffices MDiffAt (fun y ↦ ∑ i ∈ s, g i y) x ∧
      mvfderiv I (fun y ↦ ∑ i ∈ s, g i y) x v = ∑ i ∈ s, mvfderiv I (g i) x v from this.2
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨mdifferentiableAt_const, by simp [mvfderiv_const]⟩
  | @insert i s hi ih =>
    obtain ⟨hmd_s, hmv_s⟩ := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hgi : MDiffAt (g i) x := hg i (Finset.mem_insert_self i s)
    have hfun : (fun y ↦ ∑ j ∈ insert i s, g j y) = g i + fun y ↦ ∑ j ∈ s, g j y :=
      funext fun y ↦ Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi]
    refine ⟨hgi.add hmd_s, ?_⟩
    have hadd := congrArg (fun L ↦ L v) (mvfderiv_add hgi hmd_s)
    simp only [add_apply] at hadd
    rw [hadd, hmv_s]

/-- **Extrinsic Hsu–Laplace–Beltrami generator identity**: for a smooth isometric immersion
`f : M → ℝ^N` and any `Φ ∈ C²(ℝ^N)`, `(1/2) Δ_M (Φ ∘ f)(x)` equals the Euclidean Itô generator
at `f x` with drift `(1/2) H_M(x)` and dispersion `immersionProjMatrix I f x`. -/
theorem halfLaplaceBeltrami_comp_isometricImmersion {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} {f : M → Euc(N)} (hf : ContMDiff I 𝓘(ℝ, Euc(N)) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    {Φ : Euc(N) → ℝ} (hΦ : ContDiff ℝ 2 Φ) (x : M) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ProbabilityTheory.halfLaplaceBeltrami I (Φ ∘ f) x =
      (∑ i : Fin N, fderiv ℝ Φ (f x) (EuclideanSpace.single i 1) *
        ((1 / 2 : ℝ) * (RiemannianGeometry.immersionMeanCurvature I f x).ofLp i)) +
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ (fderiv ℝ Φ) (f x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          ∑ k : Fin N, immersionProjMatrix I f x i k * immersionProjMatrix I f x j k := by
  intro _ _
  have hf2 : ContMDiff I 𝓘(ℝ, Euc(N)) 2 f := hf.of_le (by simp)
  have hΦf2 : ContMDiff I 𝓘(ℝ) 2 (Φ ∘ f) := hΦ.contMDiff.comp hf2
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ Φ) :=
    (hΦ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hhess_vec (v : TangentSpace I x) :
      TauCeti.Manifold.hessian I (Φ ∘ f) x v v =
        fderiv ℝ Φ (f x) (RiemannianGeometry.immersionSecondFundamentalForm I f x v v) +
          fderiv ℝ (fderiv ℝ Φ) (f x) (mvfderiv I f x v) (mvfderiv I f x v) := by
    let Y : Π y : M, TangentSpace I y := FiberBundle.extend E v
    have hY : MDiffAt (T% Y) x := FiberBundle.mdifferentiableAt_extend I E v
    have hvY : Y x = v := FiberBundle.extend_apply_self E v
    have hchain : ∀ (y : M) (w : TangentSpace I y),
        mvfderiv I (Φ ∘ f) y w = fderiv ℝ Φ (f y) (mvfderiv I f y w) := fun y w ↦
      PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt (hΦ_diff (f y)).hasFDerivAt
        (hf.mdifferentiable (by simp) y) w
    let g₂ : M → Euc(N) := fun y ↦ mvfderiv I f y (Y y)
    have hg₂_md : MDiffAt g₂ x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hf2 x) le_rfl hY
    let h_coord (i : Fin N) (y : M) : ℝ := (g₂ y).ofLp i
    let k_coord (i : Fin N) (y : M) : ℝ := fderiv ℝ Φ (f y) (EuclideanSpace.single i 1)
    have hh_md (i : Fin N) : MDiffAt (h_coord i) x := by
      have heq : h_coord i = (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ) ∘ g₂ := rfl
      rw [heq]
      exact ((EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).differentiable _).mdifferentiableAt.comp x
        hg₂_md
    have hh_mv (i : Fin N) :
        mvfderiv I (h_coord i) x v = (mvfderiv I g₂ x v).ofLp i := by
      have hcomp := PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt
        (EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).hasFDerivAt hg₂_md v
      exact hcomp
    have hk_md (i : Fin N) : MDiffAt (k_coord i) x := by
      let Li : (Euc(N) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
      have hdiff_i : Differentiable ℝ (fun z : Euc(N) ↦ Li (fderiv ℝ Φ z)) :=
        Li.differentiable.comp hfderiv_diff
      exact (hdiff_i (f x)).mdifferentiableAt.comp x (hf.mdifferentiable (by simp) x)
    have hk_mv (i : Fin N) :
        mvfderiv I (k_coord i) x v =
          fderiv ℝ (fderiv ℝ Φ) (f x) (mvfderiv I f x v) (EuclideanSpace.single i 1) := by
      let Li : (Euc(N) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
      have hhas : HasFDerivAt (fun z : Euc(N) ↦ Li (fderiv ℝ Φ z))
          (Li.comp (fderiv ℝ (fderiv ℝ Φ) (f x))) (f x) :=
        Li.hasFDerivAt.comp (f x) (hfderiv_diff (f x)).hasFDerivAt
      exact mvfderiv_comp_hasFDerivAt hhas (hf.mdifferentiable (by simp) x) v
    have hfun_eq : (fun y : M ↦ mvfderiv I (Φ ∘ f) y (Y y)) =
        fun y : M ↦ ∑ i : Fin N, h_coord i y * k_coord i y := by
      ext y
      rw [hchain y (Y y)]
      exact clm_apply_eq_sum_single (fderiv ℝ Φ (f y)) (g₂ y)
    have hprod_md (i : Fin N) : MDiffAt (fun y ↦ h_coord i y * k_coord i y) x :=
      (hh_md i).mul (hk_md i)
    have hmv_sum : mvfderiv I (fun y ↦ mvfderiv I (Φ ∘ f) y (Y y)) x v =
        fderiv ℝ Φ (f x) (mvfderiv I g₂ x v) +
          fderiv ℝ (fderiv ℝ Φ) (f x) (mvfderiv I f x v) (g₂ x) := by
      rw [hfun_eq, mvfderiv_sum_finset Finset.univ (fun i _ ↦ hprod_md i) v]
      have hterm (i : Fin N) : mvfderiv I (fun y ↦ h_coord i y * k_coord i y) x v =
          (mvfderiv I g₂ x v).ofLp i * k_coord i x +
            (g₂ x).ofLp i *
              fderiv ℝ (fderiv ℝ Φ) (f x) (mvfderiv I f x v) (EuclideanSpace.single i 1) := by
        have hm := mvfderiv_fun_mul (hh_md i) (hk_md i)
        have hmv := congrArg (fun L ↦ L v) hm
        simp only [add_apply, smul_apply, smul_eq_mul, hh_mv i, hk_mv i] at hmv
        dsimp only [h_coord, k_coord] at hmv ⊢
        linarith
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [← clm_apply_eq_sum_single (fderiv ℝ Φ (f x)) (mvfderiv I g₂ x v),
        ← clm_apply_eq_sum_single (fderiv ℝ (fderiv ℝ Φ) (f x) (mvfderiv I f x v)) (g₂ x)]
    have hhess0 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x (hΦf2 x) Y Y hY
    rw [hvY] at hhess0
    have hII := RiemannianGeometry.immersionSecondFundamentalForm_apply_of_mdifferentiableAt
      (hf2 x) v hY
    rw [hvY] at hII
    rw [hhess0, hmv_sum, hchain x (CovariantDerivative.leviCivitaConnection I M Y x v)]
    have hsub : fderiv ℝ Φ (f x) (mvfderiv I g₂ x v) -
        fderiv ℝ Φ (f x) (mvfderiv I f x (CovariantDerivative.leviCivitaConnection I M Y x v)) =
        fderiv ℝ Φ (f x) (RiemannianGeometry.immersionSecondFundamentalForm I f x v v) := by
      rw [← map_sub, ← hII]
    dsimp only [g₂]
    rw [hvY]
    linarith
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [ProbabilityTheory.halfLaplaceBeltrami_apply,
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I (Φ ∘ f) x b]
  simp_rw [hhess_vec, Finset.sum_add_distrib, mul_add]
  congr 1
  · rw [← map_sum, ← RiemannianGeometry.immersionMeanCurvature_def,
      clm_apply_eq_sum_single (fderiv ℝ Φ (f x))]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1
    simp_rw [sum_mul_immersionProjMatrix_eq hg x]
    have hquad (α : Fin (Module.finrank ℝ (TangentSpace I x))) :
        fderiv ℝ (fderiv ℝ Φ) (f x) (mvfderiv I f x (b α)) (mvfderiv I f x (b α)) =
          ∑ i : Fin N, ∑ j : Fin N,
            fderiv ℝ (fderiv ℝ Φ) (f x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
              ((mvfderiv I f x (b α)).ofLp i * (mvfderiv I f x (b α)).ofLp j) :=
      clm2_apply_eq_sum_single (fderiv ℝ (fderiv ℝ Φ) (f x)) _ _
    simp_rw [hquad, immersionProjMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]

end ExtrinsicGeometry

section TruncatedExtrinsicSDE

private lemma hasCompactSupport_of_eq_zero {X α β : Type*} [TopologicalSpace X]
    [Zero α] [Zero β] {f : X → α} {g : X → β} (hf : HasCompactSupport f)
    (h0 : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g :=
  hf.of_isClosed_subset (isClosed_tsupport g) <|
    closure_mono fun x hx hf0 ↦ hx (h0 x hf0)

/-- Smooth precompact Urysohn cutoff in `ℝ^N`: for any compact `K` inside an open `U`, there exist
an open neighborhood `V` of `K` and `θ ∈ C^∞_c(ℝ^N)` with `0 ≤ θ ≤ 1`, `θ = 1` on `V`, and
`tsupport θ ⊆ U`. -/
private lemma exists_smooth_compact_cutoff_nhds {N : ℕ} {K U : Set (Euc(N))}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (V : Set (Euc(N))) (θ : Euc(N) → ℝ),
      IsOpen V ∧ K ⊆ V ∧ ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      (∀ z, 0 ≤ θ z ∧ θ z ≤ 1) ∧ (∀ z ∈ V, θ z = 1) ∧ tsupport θ ⊆ U := by
  classical
  have hex_sep : ∀ {C : Set (Euc(N))}, IsCompact C → C ⊆ U →
      ∃ W₀ : Set (Euc(N)), IsOpen W₀ ∧ C ⊆ W₀ ∧ IsCompact (closure W₀) ∧ closure W₀ ⊆ U := by
    intro C hC hCU
    have hball : ∀ z : Euc(N), ∃ r > (0 : ℝ), z ∈ C → Metric.closedBall z r ⊆ U := fun z ↦ by
      by_cases hz : z ∈ C
      · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU z (hCU hz)
        exact ⟨r / 2, half_pos hr, fun _ ↦
          (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hz⟩
    choose r hr_pos hr_sub using hball
    obtain ⟨F, hFC, hcover⟩ := hC.elim_nhds_subcover (fun z ↦ Metric.ball z (r z))
      fun z _ ↦ Metric.ball_mem_nhds z (hr_pos z)
    let W₀ : Set (Euc(N)) := ⋃ z ∈ F, Metric.ball z (r z)
    have hW₀_open : IsOpen W₀ := isOpen_biUnion fun z _ ↦ Metric.isOpen_ball
    have hcl_sub : closure W₀ ⊆ ⋃ z ∈ F, Metric.closedBall z (r z) := by
      have hclosed : IsClosed (⋃ z ∈ F, Metric.closedBall z (r z)) :=
        F.finite_toSet.isClosed_biUnion fun z _ ↦ Metric.isClosed_closedBall
      exact hclosed.closure_subset_iff.mpr
        (iUnion₂_mono fun z _ ↦ Metric.ball_subset_closedBall)
    have hcomp_union : IsCompact (⋃ z ∈ F, Metric.closedBall z (r z)) :=
      F.isCompact_biUnion fun z _ ↦ isCompact_closedBall z (r z)
    exact ⟨W₀, hW₀_open, hcover, hcomp_union.of_isClosed_subset isClosed_closure hcl_sub,
      hcl_sub.trans (iUnion₂_subset fun z hz ↦ hr_sub z (hFC z hz))⟩
  obtain ⟨V, hV_open, hKV, hclV_comp, hclV_U⟩ := hex_sep hK hKU
  obtain ⟨W₂, hW₂_open, hclV_W₂, hclW₂_comp, hclW₂_U⟩ := hex_sep hclV_comp hclV_U
  obtain ⟨θ, hθ_cd, hθ_rng, hθ_supp, hθ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW₂_open isClosed_closure hclV_W₂
  have htsupp : tsupport θ = closure W₂ := by rw [tsupport, hθ_supp]
  refine ⟨V, θ, hV_open, hKV, hθ_cd, ?_, fun z ↦ hθ_rng (mem_range_self z),
    fun z hz ↦ (hθ_one z).mp (subset_closure hz), htsupp.trans_subset hclW₂_U⟩
  rw [HasCompactSupport, htsupp]
  exact hclW₂_comp

/-- Every `C¹` compactly supported vector-valued function on `ℝ^N` is globally Lipschitz. -/
private lemma exists_lipschitz_of_contDiff_hasCompactSupport {N : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Euc(N) → F} (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Euc(N), ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  have hdf_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hdf_supp : HasCompactSupport (fderiv ℝ g) := hsupp.fderiv ℝ
  obtain ⟨C, hC⟩ := hdf_supp.exists_bound_of_continuous hdf_cont
  refine ⟨max C 0, le_max_right C 0, fun x y ↦ ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hg.differentiable one_ne_zero z)
    (fun z _ ↦ (hC z).trans (le_max_left C 0)) convex_univ (mem_univ y) (mem_univ x)

/-- Bridge from `IsMultiItoProcess` on `MultiWienerSpace (Fin N)` to `IsMultiLocalItoProcess`. -/
theorem isMultiLocalItoProcess_of_isMultiItoProcess {N : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin N) → ℝ} {X₀ : MultiWienerSpace (Fin N) → ℝ}
    {a : ℝ≥0 → MultiWienerSpace (Fin N) → ℝ}
    {b : Fin N → ℝ≥0 → MultiWienerSpace (Fin N) → ℝ}
    (hX : IsMultiItoProcess (multiWienerFiltration (Fin N)) (multiWienerCoord (κ := Fin N))
      (multiWienerMeasure (Fin N)) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      X X₀ a b) :
    IsMultiLocalItoProcess X X₀ a b := by
  let P := multiWienerMeasure (Fin N)
  let ℱ := multiWienerFiltration (Fin N)
  have ha_int : ∀ᵐ ω₀ ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a s ω₀) (Ioc 0 T) nnvolume :=
    hX.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn
  have hb_loc (k : Fin N) : LocallyBrownianIntegrable ℱ P (b k) :=
    (hX.brownianIntegrable_diff k).locallyBrownianIntegrable
  refine ⟨hX.isStronglyPredictable_X, hX.ae_continuous_X,
    hX.brownianIntegrable_drift.isStronglyPredictable, ha_int, hb_loc, ?_⟩
  rw [indist_iff_forall_ae_eq hX.ae_continuous_X (by
    filter_upwards [ha_int, ae_continuous_multiWienerLocalItoIntegral hb_loc] with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI)]
  intro t
  filter_upwards [hX.ae_eq t,
    (multiWienerLocalItoIntegral_eq_multiItoIntegral hX.brownianIntegrable_diff).ae_eq_eval t]
    with ω₀ h1 h2
  rw [h1, h2]
  rfl

private lemma isOpen_inter_preimage_retraction {N : ℕ} {M : Type*} [TopologicalSpace M]
    {W : Set (Euc(N))} (hW : IsOpen W) {r : Euc(N) → M} (hr : ContinuousOn r W)
    {B : Set M} (hB : IsOpen B) :
    IsOpen {z : Euc(N) | z ∈ W ∧ r z ∈ B} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hzW, hrz⟩
  exact Filter.inter_mem (hW.mem_nhds hzW)
    ((hr.continuousAt (hW.mem_nhds hzW)).preimage_mem_nhds (hB.mem_nhds hrz))

private lemma contDiff_and_compactSupport_indicator_smul {N : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set (Euc(N))} (hW : IsOpen W) {θ : Euc(N) → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ_supp : HasCompactSupport θ) (hθ_sub : tsupport θ ⊆ W)
    {g : Euc(N) → F} (hg : ContDiffOn ℝ ∞ g W) :
    ContDiff ℝ ∞ (W.indicator fun z ↦ θ z • g z) ∧
      HasCompactSupport (W.indicator fun z ↦ θ z • g z) := by
  let h : Euc(N) → F := W.indicator fun z ↦ θ z • g z
  have hh_supp : HasCompactSupport h :=
    hasCompactSupport_of_eq_zero hθ_supp fun z hz ↦ by
      by_cases hzW : z ∈ W <;> simp [h, hzW, hz]
  refine ⟨contDiff_iff_contDiffAt.mpr fun z ↦ ?_, hh_supp⟩
  by_cases hzW : z ∈ W
  · refine (hθ.contDiffAt.smul (hg.contDiffAt (hW.mem_nhds hzW))).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hzW] with w hw
    exact Set.indicator_of_mem hw _
  · have hz_not : z ∉ tsupport θ := fun ht ↦ hzW (hθ_sub ht)
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hz_not] with w hw
    have hw0 : θ w = 0 := image_eq_zero_of_notMem_tsupport hw
    change W.indicator (fun z ↦ θ z • g z) w = 0
    by_cases hwW : w ∈ W <;> simp [hwW, hw0]

private def eucGen {N : ℕ} (bk : Euc(N) → Euc(N))
    (σk : Euc(N) → Matrix (Fin N) (Fin N) ℝ) (Φ : Euc(N) → ℝ) (z : Euc(N)) : ℝ :=
  (∑ i : Fin N, fderiv ℝ Φ z (EuclideanSpace.single i (1 : ℝ)) * (bk z).ofLp i) +
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
    fderiv ℝ (fderiv ℝ Φ) z (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) * ∑ l : Fin N, σk z i l * σk z j l

private lemma fderiv_finset_sum_univ {N : ℕ} {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ι → Euc(N) → F} {z : Euc(N)} (hg : ∀ m : ι, DifferentiableAt ℝ (g m) z) :
    fderiv ℝ (fun u ↦ ∑ m : ι, g m u) z = ∑ m : ι, fderiv ℝ (g m) z := by
  rw [show (fun u ↦ ∑ m : ι, g m u) = ∑ m : ι, g m by ext u; simp]
  exact (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦ (hg m).hasFDerivAt).fderiv

private lemma eucGen_sum_sq_eq {N : ℕ} (bk : Euc(N) → Euc(N))
    (σk : Euc(N) → Matrix (Fin N) (Fin N) ℝ) {gm : Fin N → Euc(N) → ℝ}
    (hgm_cd : ∀ m : Fin N, ContDiff ℝ ∞ (gm m)) (z : Euc(N)) :
    eucGen bk σk (fun u ↦ ∑ m : Fin N, (gm m u) ^ 2) z =
      ∑ m : Fin N,
        (2 * gm m z * eucGen bk σk (gm m) z +
          ∑ l : Fin N,
            (∑ i : Fin N,
              fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) * σk z i l) ^ 2) := by
  let Fk : Euc(N) → ℝ := fun u ↦ ∑ m : Fin N, (gm m u) ^ 2
  have hdf_sq (m : Fin N) (w : Euc(N)) :
      fderiv ℝ (fun u ↦ (gm m u) ^ 2) w = (2 * gm m w) • fderiv ℝ (gm m) w := by
    have hd := ((hgm_cd m).differentiable (by simp) w).hasFDerivAt.pow 2
    simpa [pow_one, smul_smul, mul_comm] using hd.fderiv
  have hdf1_Fk (i : Fin N) : fderiv ℝ Fk z (EuclideanSpace.single i (1 : ℝ)) =
      ∑ m : Fin N, 2 * gm m z * fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) := by
    rw [fderiv_finset_sum_univ fun m ↦ ((hgm_cd m).pow 2).differentiable (by simp) z, sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hdf_sq m z, smul_apply, smul_eq_mul]
  have hdf2_sq (m i j : Fin N) :
      fderiv ℝ (fderiv ℝ (fun u ↦ (gm m u) ^ 2)) z
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      2 * fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) *
        fderiv ℝ (gm m) z (EuclideanSpace.single j (1 : ℝ)) +
      2 * gm m z * fderiv ℝ (fderiv ℝ (gm m)) z
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
    let ej : Euc(N) := EuclideanSpace.single j (1 : ℝ)
    let ei : Euc(N) := EuclideanSpace.single i (1 : ℝ)
    let Lj : (Euc(N) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ej
    let h_eval : Euc(N) → ℝ := fun w ↦ fderiv ℝ (fun u ↦ (gm m u) ^ 2) w ej
    have hh_eq : h_eval = fun w ↦ (2 * gm m w) * (fderiv ℝ (gm m) w ej) := by
      ext w; dsimp [h_eval]; rw [hdf_sq m w, smul_apply, smul_eq_mul]
    have hf_eval : fderiv ℝ h_eval z ei =
        fderiv ℝ (fderiv ℝ (fun u ↦ (gm m u) ^ 2)) z ei ej := by
      have hd := Lj.hasFDerivAt.comp z
        ((((hgm_cd m).pow 2).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
          z).hasFDerivAt
      exact congrArg (fun L ↦ L ei) hd.fderiv
    rw [← hf_eval, hh_eq]
    have hd_left : HasFDerivAt (fun w ↦ (2 : ℝ) * gm m w) ((2 : ℝ) • fderiv ℝ (gm m) z) z :=
      ((hgm_cd m).differentiable (by simp) z).hasFDerivAt.const_mul (2 : ℝ)
    have hd_right : HasFDerivAt (fun w ↦ fderiv ℝ (gm m) w ej)
        (Lj.comp (fderiv ℝ (fderiv ℝ (gm m)) z)) z :=
      Lj.hasFDerivAt.comp z
        (((hgm_cd m).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z).hasFDerivAt
    have hmul_app := congrArg (fun L ↦ L ei) (hd_left.mul hd_right).fderiv
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Lj,
      ContinuousLinearMap.apply_apply, smul_eq_mul] at hmul_app
    change fderiv ℝ ((fun w ↦ (2 : ℝ) * gm m w) * fun w ↦ fderiv ℝ (gm m) w ej) z ei = _
      at hmul_app
    exact hmul_app.trans (by ring)
  have hdf2_Fk (i j : Fin N) :
      fderiv ℝ (fderiv ℝ Fk) z
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      ∑ m : Fin N, fderiv ℝ (fderiv ℝ (fun u ↦ (gm m u) ^ 2)) z
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
    have hfun : fderiv ℝ Fk = fun w ↦ ∑ m : Fin N, fderiv ℝ (fun u ↦ (gm m u) ^ 2) w := by
      ext w v
      rw [fderiv_finset_sum_univ fun m ↦ ((hgm_cd m).pow 2).differentiable (by simp) w,
        sum_apply]
    rw [hfun, fderiv_finset_sum_univ fun m ↦
      (((hgm_cd m).pow 2).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z,
      sum_apply, sum_apply]
  have hdrift : (∑ i : Fin N, fderiv ℝ Fk z (EuclideanSpace.single i (1 : ℝ)) * (bk z).ofLp i) =
      ∑ m : Fin N, 2 * gm m z *
        ∑ i : Fin N, fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) * (bk z).ofLp i := by
    simp_rw [hdf1_Fk, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hhess_swap : (∑ i : Fin N, ∑ j : Fin N,
      fderiv ℝ (fderiv ℝ Fk) z (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) * ∑ l : Fin N, σk z i l * σk z j l) =
      ∑ m : Fin N, ∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ (fderiv ℝ (fun u ↦ (gm m u) ^ 2)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
          ∑ l : Fin N, σk z i l * σk z j l := by
    simp_rw [hdf2_Fk, Finset.sum_mul]
    trans ∑ i : Fin N, ∑ m : Fin N, ∑ j : Fin N,
      fderiv ℝ (fderiv ℝ (fun u ↦ (gm m u) ^ 2)) z
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
        ∑ l : Fin N, σk z i l * σk z j l
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  have hquad_m (m : Fin N) :
      (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ (fderiv ℝ (fun u ↦ (gm m u) ^ 2)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
          ∑ l : Fin N, σk z i l * σk z j l) =
      2 * gm m z * ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        fderiv ℝ (fderiv ℝ (gm m)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
          ∑ l : Fin N, σk z i l * σk z j l) +
      ∑ l : Fin N,
        (∑ i : Fin N, fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) * σk z i l) ^ 2 := by
    let di (i : Fin N) : ℝ := fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ))
    let hij (i j : Fin N) : ℝ :=
      fderiv ℝ (fderiv ℝ (gm m)) z
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    have hsplit (i j : Fin N) :
        fderiv ℝ (fderiv ℝ (fun u ↦ (gm m u) ^ 2)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
          (∑ l : Fin N, σk z i l * σk z j l) =
        (2 * gm m z * (hij i j * ∑ l : Fin N, σk z i l * σk z j l)) +
          2 * (∑ l : Fin N, (di i * di j) * (σk z i l * σk z j l)) := by
      rw [hdf2_sq m i j]
      dsimp only [di, hij]
      rw [add_mul, ← Finset.mul_sum]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mul_add]
    congr 1
    · ring
    · have hsq_swap : (∑ i : Fin N, ∑ j : Fin N, di i * di j * ∑ l : Fin N, σk z i l * σk z j l) =
          ∑ l : Fin N, (∑ i : Fin N, di i * σk z i l) ^ 2 := by
        simp_rw [Finset.mul_sum]
        trans ∑ i : Fin N, ∑ l : Fin N, ∑ j : Fin N, (di i * di j) * (σk z i l * σk z j l)
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsq_swap]
      dsimp only [di]
      ring
  change eucGen bk σk Fk z = _
  dsimp only [eucGen]
  rw [hdrift, hhess_swap, Finset.mul_sum]
  simp_rw [hquad_m]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_add, add_assoc]

private lemma ae_zero_of_eucGen_le_mul {N : ℕ}
    {bk : Euc(N) → Euc(N)} {σk : Euc(N) → Matrix (Fin N) (Fin N) ℝ}
    (hbk_cont : Continuous bk) (hσk_cont : ∀ i j, Continuous (fun z ↦ σk z i j))
    {z₀ : Euc(N)} {Zk : ℝ≥0 → MultiWienerSpace (Fin N) → Euc(N)}
    (hZk_pred : IsStronglyPredictable (multiWienerFiltration (Fin N)) Zk)
    (hZk_cont : ∀ᵐ ω₀ ∂(multiWienerMeasure (Fin N)), Continuous (fun t ↦ Zk t ω₀))
    (hZk_loc : ∀ i : Fin N, IsMultiLocalItoProcess (fun t ω₀ ↦ (Zk t ω₀).ofLp i)
      (fun _ ↦ z₀.ofLp i) (fun t ω₀ ↦ (bk (Zk t ω₀)).ofLp i)
      (fun j t ω₀ ↦ σk (Zk t ω₀) i j))
    {Fk : Euc(N) → ℝ} (hFk_cd : ContDiff ℝ ∞ Fk) (hFk_supp : HasCompactSupport Fk)
    (hFk_nn : ∀ z, 0 ≤ Fk z) (hFk_z₀ : Fk z₀ = 0)
    {C_F : ℝ} (hCF0 : 0 ≤ C_F) (hLFk_le : ∀ z, eucGen bk σk Fk z ≤ C_F * Fk z) :
    ∀ᵐ ω₀ ∂(multiWienerMeasure (Fin N)), ∀ t : ℝ≥0, Fk (Zk t ω₀) = 0 := by
  let P₀ := multiWienerMeasure (Fin N)
  let ℱ₀ := multiWienerFiltration (Fin N)
  let LFk := eucGen bk σk Fk
  have hFk_ito := IsMultiLocalItoProcess.comp_contDiff_euclidean hZk_loc (hFk_cd.of_le (by simp))
  obtain ⟨MF_raw, hMF_raw⟩ := hFk_supp.exists_bound_of_continuous hFk_cd.continuous
  let MF : ℝ := max MF_raw 0
  have hMF (z : Euc(N)) : |Fk z| ≤ MF := by
    have hz : |Fk z| ≤ MF_raw := by simpa [Real.norm_eq_abs] using hMF_raw z
    exact hz.trans (le_max_left _ 0)
  have hLFk_cont : Continuous LFk := by
    dsimp only [LFk, eucGen]
    refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ ?_))
    · exact (((hFk_cd.fderiv_right (m := 1) (by simp)).continuous.clm_apply
        continuous_const)).mul (((EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).continuous).comp
          hbk_cont)
    · exact ((((hFk_cd.fderiv_right (m := 1) (by simp)).fderiv_right (m := 0)
        (by simp)).continuous.clm_apply continuous_const).clm_apply continuous_const).mul
        (continuous_finsetSum Finset.univ fun l _ ↦ (hσk_cont i l).mul (hσk_cont j l))
  have hLFk_supp : HasCompactSupport LFk :=
    (hFk_supp : IsCompact (tsupport Fk)).of_isClosed_subset (isClosed_tsupport LFk) <|
      (isClosed_tsupport Fk).closure_subset_iff.mpr fun z (hz : LFk z ≠ 0) ↦ by
        by_contra hz_not
        have hev0 : Fk =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hz_not
        have hf1 : fderiv ℝ Fk z = 0 := hev0.fderiv_eq.trans (by simp)
        have hf2 : fderiv ℝ (fderiv ℝ Fk) z = 0 := by
          have hev1 : fderiv ℝ Fk =ᶠ[𝓝 z] fun _ ↦ (0 : Euc(N) →L[ℝ] ℝ) := by
            filter_upwards [(isClosed_tsupport Fk).isOpen_compl.mem_nhds hz_not] with w hw
            exact (notMem_tsupport_iff_eventuallyEq.mp hw).fderiv_eq.trans (by simp)
          exact hev1.fderiv_eq.trans (by simp)
        exact hz (by dsimp [LFk, eucGen]; simp [hf1, hf2])
  obtain ⟨ML_raw, hML_raw⟩ := hLFk_supp.exists_bound_of_continuous hLFk_cont
  let ML : ℝ := max ML_raw 0
  have hML (z : Euc(N)) : |LFk z| ≤ ML := by
    have hz : |LFk z| ≤ ML_raw := by simpa [Real.norm_eq_abs] using hML_raw z
    exact hz.trans (le_max_left _ 0)
  have hFk_int (t : ℝ≥0) : Integrable (fun ω₀ ↦ Fk (Zk t ω₀)) P₀ :=
    (integrable_const MF).mono'
      (((hFk_ito.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ₀.le t)).aestronglyMeasurable)
      (.of_forall fun ω₀ ↦ by rw [Real.norm_eq_abs]; exact hMF (Zk t ω₀))
  have hLFk_prod_int (t : ℝ≥0) :
      Integrable (fun p : ℝ≥0 × MultiWienerSpace (Fin N) ↦ LFk (Zk p.1 p.2))
        ((timeMeasure t).prod P₀) := by
    have _ : IsFiniteMeasure (timeMeasure t) :=
      ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
    exact (integrable_const ML).mono'
      ((hLFk_cont.comp_stronglyMeasurable hZk_pred).mono
        ℱ₀.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hML (Zk p.1 p.2))
  have hFk_prod_int (t : ℝ≥0) :
      Integrable (fun p : ℝ≥0 × MultiWienerSpace (Fin N) ↦ Fk (Zk p.1 p.2))
        ((timeMeasure t).prod P₀) := by
    have _ : IsFiniteMeasure (timeMeasure t) :=
      ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
    exact (integrable_const MF).mono'
      ((hFk_cd.continuous.comp_stronglyMeasurable hZk_pred).mono
        ℱ₀.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hMF (Zk p.1 p.2))
  have hφ_le (t : ℝ≥0) :
      ∫ ω₀, Fk (Zk t ω₀) ∂P₀ ≤
        C_F * ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω₀, Fk (Zk s.toNNReal ω₀) ∂P₀ := by
    have habs_int : Integrable (fun ω₀ ↦ ∫ s in Ioc 0 t, |LFk (Zk s ω₀)| ∂nnvolume) P₀ := by
      simpa only [timeMeasure_eq_nnvolume_restrict] using
        (hLFk_prod_int t).abs.integral_prod_right
    have hexp := hFk_ito.expectation_eq_of_bdd t (M := MF)
      (.of_forall fun ω₀ s _ ↦ hMF (Zk s ω₀)) habs_int
    simp only [hFk_z₀, integral_zero, zero_add] at hexp
    have hrew : (∫ ω₀, (∫ s in Ioc 0 t, LFk (Zk s ω₀) ∂nnvolume) ∂P₀) =
        ∫ p, LFk (Zk p.1 p.2) ∂((timeMeasure t).prod P₀) := by
      simpa only [timeMeasure_eq_nnvolume_restrict] using
        (integral_prod_symm _ (hLFk_prod_int t)).symm
    have hmono_p : ∫ p, LFk (Zk p.1 p.2) ∂((timeMeasure t).prod P₀) ≤
        C_F * ∫ p, Fk (Zk p.1 p.2) ∂((timeMeasure t).prod P₀) := by
      rw [← integral_const_mul]
      exact integral_mono_ae (hLFk_prod_int t) ((hFk_prod_int t).const_mul C_F)
        (.of_forall fun p ↦ hLFk_le (Zk p.1 p.2))
    have hfub : ∫ p, Fk (Zk p.1 p.2) ∂((timeMeasure t).prod P₀) =
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω₀, Fk (Zk s.toNNReal ω₀) ∂P₀ := by
      rw [integral_prod _ (hFk_prod_int t), timeMeasure_eq_nnvolume_restrict,
        intervalIntegral.integral_of_le t.coe_nonneg]
      have hmap : ∫ r in Ioc (0 : ℝ) (t : ℝ), (∫ ω₀, Fk (Zk r.toNNReal ω₀) ∂P₀)
          ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) =
          ∫ s in ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ),
            (∫ ω₀, Fk (Zk s ω₀) ∂P₀) ∂nnvolume := by
        simpa only [Real.toNNReal_coe] using
          NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
            (fun r : ℝ ↦ ∫ ω₀, Fk (Zk r.toNNReal ω₀) ∂P₀) (Ioc (0 : ℝ) (t : ℝ))
      rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr fun r (hr : r ∈ Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le] at hmap
      rw [hmap, show ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t by ext; simp]
    exact (hexp.trans hrew).trans_le (hmono_p.trans_eq (congrArg (C_F * ·) hfub))
  have hFk_ae_zero (T : ℝ≥0) : ∀ᵐ ω₀ ∂P₀, Fk (Zk T ω₀) = 0 := by
    let φ (s : ℝ) : ℝ := ∫ ω₀, Fk (Zk s.toNNReal ω₀) ∂P₀
    have hφ_cont : Continuous φ :=
      continuous_of_dominated (bound := fun _ ↦ MF)
        (fun s ↦ (hFk_int s.toNNReal).aestronglyMeasurable)
        (fun s ↦ .of_forall fun ω₀ ↦ by rw [Real.norm_eq_abs]; exact hMF _)
        (integrable_const MF)
        (hZk_cont.mono fun _ hc ↦ hFk_cd.continuous.comp (hc.comp continuous_real_toNNReal))
    have hgr_ineq : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), φ s ≤ 0 + C_F * ∫ r in (0 : ℝ)..s, φ r :=
      fun s hs ↦ by
        rw [zero_add]
        simpa only [φ, Real.coe_toNNReal s hs.1] using hφ_le s.toNNReal
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral
      hφ_cont.continuousOn.integrableOn_Icc hCF0
      ((ae_restrict_mem measurableSet_Icc).mono hgr_ineq)
      ⟨T.coe_nonneg, le_rfl⟩ (hgr_ineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩)
    simp only [φ, Real.toNNReal_coe, zero_mul] at hgr
    have h0 : ∫ ω₀, Fk (Zk T ω₀) ∂P₀ = 0 :=
      le_antisymm hgr (integral_nonneg fun ω₀ ↦ hFk_nn (Zk T ω₀))
    exact (integral_eq_zero_iff_of_nonneg (fun ω₀ ↦ hFk_nn (Zk T ω₀)) (hFk_int T)).mp h0
  exact (indist_iff_forall_ae_eq (hZk_cont.mono fun _ hc ↦ hFk_cd.continuous.comp hc)
    (.of_forall fun _ ↦ continuous_const)).mpr hFk_ae_zero

private lemma exists_truncatedExtrinsicBrownianSDE_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} {f : M → Euc(N)} (hf_cmd : ContMDiff I 𝓘(ℝ, Euc(N)) ∞ f)
    (hf_inner : ∀ p (v w : TangentSpace I p),
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f p v, mvfderiv I f p w⟫_ℝ)
    {W : Set (Euc(N))} (hW_open : IsOpen W) (hfW : range f ⊆ W)
    {r : Euc(N) → M} (hr_cmd : ContMDiffOn 𝓘(ℝ, Euc(N)) I ∞ r W) (hrf : ∀ p : M, r (f p) = p)
    (y : M) (k : ℕ) :
    ∃ (bk : Euc(N) → Euc(N)) (σk : Euc(N) → Matrix (Fin N) (Fin N) ℝ)
      (Zk : ℝ≥0 → MultiWienerSpace (Fin N) → Euc(N)),
      (∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : Euc(N),
        ‖bk z₁ - bk z₂‖ ≤ L * ‖z₁ - z₂‖ ∧
          ∀ i j : Fin N, |σk z₁ i j - σk z₂ i j| ≤ L * ‖z₁ - z₂‖) ∧
      (∀ p ∈ Metric.closedBall y (k + 1 : ℝ),
        bk (f p) = (1 / 2 : ℝ) • RiemannianGeometry.immersionMeanCurvature I f p ∧
          σk (f p) = immersionProjMatrix I f p) ∧
      IsMultiItoSDESolution (multiWienerFiltration (Fin N))
        (multiWienerCoord (κ := Fin N)) (multiWienerMeasure (Fin N))
        (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j) bk σk (fun _ ↦ f y) Zk ∧
      (∀ᵐ ω₀ ∂(multiWienerMeasure (Fin N)), ∀ t : ℝ≥0,
        Zk t ω₀ ∈ W ∧ Zk t ω₀ = f (r (Zk t ω₀)) ∧ r (Zk t ω₀) ∈ Metric.ball y (k + 3 : ℝ)) := by
  classical
  have hH_cmd : ContMDiff I 𝓘(ℝ, Euc(N)) ∞ (RiemannianGeometry.immersionMeanCurvature I f) :=
    contMDiff_immersionMeanCurvature hf_cmd
  have hP_cmd (i j : Fin N) : ContMDiff I 𝓘(ℝ) ∞ (fun p ↦ immersionProjMatrix I f p i j) :=
    contMDiff_immersionProjMatrix hf_cmd i j
  have hHr_on : ContDiffOn ℝ ∞
      (fun z : Euc(N) ↦ (1 / 2 : ℝ) • RiemannianGeometry.immersionMeanCurvature I f (r z)) W := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_const (I := 𝓘(ℝ, Euc(N))) (I' := 𝓘(ℝ)) (c := (1 / 2 : ℝ))).smul
      (hH_cmd.comp_contMDiffOn hr_cmd)
  have hPr_on (i j : Fin N) : ContDiffOn ℝ ∞
      (fun z : Euc(N) ↦ immersionProjMatrix I f (r z) i j) W := by
    rw [← contMDiffOn_iff_contDiffOn]; exact (hP_cmd i j).comp_contMDiffOn hr_cmd
  have hfr_on : ContDiffOn ℝ ∞ (fun z : Euc(N) ↦ z - f (r z)) W := by
    rw [← contMDiffOn_iff_contDiffOn]; exact contMDiffOn_id.sub (hf_cmd.comp_contMDiffOn hr_cmd)
  let K₁ : Set (Euc(N)) := f '' Metric.closedBall y (k + 1 : ℝ)
  have hK₁_comp : IsCompact K₁ := (isCompact_closedBall y (k + 1 : ℝ)).image hf_cmd.continuous
  let U₂ : Set (Euc(N)) := {z : Euc(N) | z ∈ W ∧ r z ∈ Metric.ball y (k + 2 : ℝ)}
  have hU₂_open : IsOpen U₂ :=
    isOpen_inter_preimage_retraction hW_open hr_cmd.continuousOn Metric.isOpen_ball
  have hK₁_U₂ : K₁ ⊆ U₂ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hfW ⟨p, rfl⟩, by rw [hrf p, Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hp]⟩
  obtain ⟨V₁, θ, -, hK₁_V₁, hθ_cd, hθ_supp, -, hθ_one, hθ_U₂⟩ :=
    exists_smooth_compact_cutoff_nhds hK₁_comp hU₂_open hK₁_U₂
  have hθ_W : tsupport θ ⊆ W := fun z hz ↦ (hθ_U₂ hz).1
  have hθ2_cd : ContDiff ℝ ∞ (fun z ↦ (θ z) ^ 2) := hθ_cd.pow 2
  have hθ2_supp : HasCompactSupport (fun z ↦ (θ z) ^ 2) :=
    hasCompactSupport_of_eq_zero hθ_supp fun z hz ↦ by simp [hz]
  have hθ2_sub : tsupport (fun z ↦ (θ z) ^ 2) ⊆ W :=
    (closure_mono (s := support fun z ↦ (θ z) ^ 2) (t := support θ)
      fun z hz ↦ mem_support.mpr fun h0 ↦ hz (by simp [h0])).trans hθ_W
  let bk : Euc(N) → Euc(N) := W.indicator fun z ↦
    (θ z) ^ 2 • ((1 / 2 : ℝ) • RiemannianGeometry.immersionMeanCurvature I f (r z))
  let σk : Euc(N) → Matrix (Fin N) (Fin N) ℝ := fun z ↦
    Matrix.of fun i j ↦ W.indicator (fun w ↦ θ w • immersionProjMatrix I f (r w) i j) z
  obtain ⟨hbk_cd, hbk_supp⟩ :=
    contDiff_and_compactSupport_indicator_smul hW_open hθ2_cd hθ2_supp hθ2_sub hHr_on
  have hσk_cd_supp (i j : Fin N) :
      ContDiff ℝ ∞ (fun z ↦ σk z i j) ∧ HasCompactSupport (fun z ↦ σk z i j) := by
    simpa only [σk, Matrix.of_apply] using
      contDiff_and_compactSupport_indicator_smul hW_open hθ_cd hθ_supp hθ_W (hPr_on i j)
  obtain ⟨Lb, hLb0, hLb⟩ :=
    exists_lipschitz_of_contDiff_hasCompactSupport (hbk_cd.of_le (by norm_num)) hbk_supp
  have hσ_lip_ij : ∀ p : Fin N × Fin N, ∃ L : ℝ, 0 ≤ L ∧
      ∀ z₁ z₂ : Euc(N), |σk z₁ p.1 p.2 - σk z₂ p.1 p.2| ≤ L * ‖z₁ - z₂‖ := fun p ↦ by
    obtain ⟨L, hL0, hL⟩ := exists_lipschitz_of_contDiff_hasCompactSupport
      ((hσk_cd_supp p.1 p.2).1.of_le (by norm_num)) (hσk_cd_supp p.1 p.2).2
    exact ⟨L, hL0, fun z₁ z₂ ↦ by simpa [Real.norm_eq_abs] using hL z₁ z₂⟩
  choose Lσ hLσ0 hLσ using hσ_lip_ij
  let Ltot : ℝ := Lb + ∑ p : Fin N × Fin N, Lσ p
  have hLtot0 : 0 ≤ Ltot := add_nonneg hLb0 (Finset.sum_nonneg fun p _ ↦ hLσ0 p)
  have hlip_tot : ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : Euc(N),
      ‖bk z₁ - bk z₂‖ ≤ L * ‖z₁ - z₂‖ ∧
        ∀ i j : Fin N, |σk z₁ i j - σk z₂ i j| ≤ L * ‖z₁ - z₂‖ := by
    refine ⟨Ltot, hLtot0, fun z₁ z₂ ↦ ⟨?_, fun i j ↦ ?_⟩⟩
    · exact (hLb z₁ z₂).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ ↦ hLσ0 p)) (norm_nonneg _))
    · have hij_le : Lσ (i, j) ≤ Ltot :=
        (Finset.single_le_sum (fun p _ ↦ hLσ0 p) (Finset.mem_univ (i, j))).trans
          (le_add_of_nonneg_left hLb0)
      exact (hLσ (i, j) z₁ z₂).trans (mul_le_mul_of_nonneg_right hij_le (norm_nonneg _))
  have hbk_on_ball : ∀ p ∈ Metric.closedBall y (k + 1 : ℝ),
      bk (f p) = (1 / 2 : ℝ) • RiemannianGeometry.immersionMeanCurvature I f p ∧
        σk (f p) = immersionProjMatrix I f p := fun p hp ↦ by
    have hfpW : f p ∈ W := hfW ⟨p, rfl⟩
    have hθ1 : θ (f p) = 1 := hθ_one (f p) (hK₁_V₁ ⟨p, hp, rfl⟩)
    refine ⟨by simp only [bk, Set.indicator_of_mem hfpW, hθ1, one_pow, one_smul, hrf p], ?_⟩
    ext i j
    simp only [σk, Matrix.of_apply, Set.indicator_of_mem hfpW, hθ1, one_smul, hrf p]
  let P₀ := multiWienerMeasure (Fin N)
  let ℱ₀ := multiWienerFiltration (Fin N)
  obtain ⟨Zk, hZk⟩ := exists_isMultiItoSDESolution_const_of_lipschitz ℱ₀
    (multiWienerCoord (κ := Fin N)) P₀ (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j)
    (fun j ↦ .of_forall (continuous_multiWienerCoord j)) bk σk hlip_tot (f y)
  have hZk_loc (i : Fin N) : IsMultiLocalItoProcess (fun t ω₀ ↦ (Zk t ω₀).ofLp i)
      (fun _ ↦ (f y).ofLp i) (fun t ω₀ ↦ (bk (Zk t ω₀)).ofLp i)
      (fun j t ω₀ ↦ σk (Zk t ω₀) i j) :=
    isMultiLocalItoProcess_of_isMultiItoProcess (hZk.coord i)
  -- Step A: Confine `Zk` inside a precompact open `O_k ⊆ U₃` where `ψ = 1`.
  let U₃ : Set (Euc(N)) := {z : Euc(N) | z ∈ W ∧ r z ∈ Metric.ball y (k + 3 : ℝ)}
  have hU₃_open : IsOpen U₃ :=
    isOpen_inter_preimage_retraction hW_open hr_cmd.continuousOn Metric.isOpen_ball
  let K₂ : Set (Euc(N)) := tsupport θ ∪ f '' Metric.closedBall y (k + 2 : ℝ)
  have hK₂_comp : IsCompact K₂ :=
    hθ_supp.union ((isCompact_closedBall y (k + 2 : ℝ)).image hf_cmd.continuous)
  have hK₂_U₃ : K₂ ⊆ U₃ := by
    rintro z (hz | ⟨p, hp, rfl⟩)
    · obtain ⟨hzW, hrz⟩ := hθ_U₂ hz
      exact ⟨hzW, Metric.ball_subset_ball (by linarith) hrz⟩
    · refine ⟨hfW ⟨p, rfl⟩, ?_⟩
      rw [hrf p, Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hp).trans_lt (by linarith)
  obtain ⟨V_mid, ξ, hV_mid_open, hK₂_Vmid, hξ_cd, hξ_supp, hξ_01, hξ_one, hξ_U₃⟩ :=
    exists_smooth_compact_cutoff_nhds hK₂_comp hU₃_open hK₂_U₃
  let O_k : Set (Euc(N)) := support ξ
  have hOk_comp : IsCompact (closure O_k) := hξ_supp
  have hOk_U₃ : closure O_k ⊆ U₃ := hξ_U₃
  let G_out : Euc(N) → ℝ := fun z ↦ 1 - ξ z
  have hG_cd : ContDiff ℝ 2 G_out := (contDiff_const.sub hξ_cd).of_le (by simp)
  have hG_ito := IsMultiLocalItoProcess.comp_contDiff_euclidean hZk_loc hG_cd
  have hLG_zero : ∀ z : Euc(N), eucGen bk σk G_out z = 0 := fun z ↦ by
    by_cases hzV : z ∈ V_mid
    · have hev0 : G_out =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hV_mid_open.mem_nhds hzV] with w hw
        simp [G_out, hξ_one w hw]
      have hf1 : fderiv ℝ G_out z = 0 := hev0.fderiv_eq.trans (by simp)
      have hf2 : fderiv ℝ (fderiv ℝ G_out) z = 0 := by
        have hev1 : fderiv ℝ G_out =ᶠ[𝓝 z] fun _ ↦ (0 : Euc(N) →L[ℝ] ℝ) := by
          filter_upwards [hV_mid_open.mem_nhds hzV] with w hw
          have hw0 : G_out =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
            filter_upwards [hV_mid_open.mem_nhds hw] with u hu
            simp [G_out, hξ_one u hu]
          exact hw0.fderiv_eq.trans (by simp)
        exact hev1.fderiv_eq.trans (by simp)
      simp [eucGen, hf1, hf2]
    · have hz_not : z ∉ tsupport θ := fun ht ↦ hzV (hK₂_Vmid (Or.inl ht))
      have hθ0 : θ z = 0 := image_eq_zero_of_notMem_tsupport hz_not
      have hbk0 : bk z = 0 := by
        by_cases hzW : z ∈ W <;> simp only [bk, hzW, Set.indicator_of_mem, Set.indicator_of_notMem,
          not_false_eq_true, hθ0, zero_pow two_ne_zero, zero_smul]
      have hσk0 : ∀ i l, σk z i l = 0 := fun i l ↦ by
        by_cases hzW : z ∈ W <;> simp only [σk, Matrix.of_apply, hzW, Set.indicator_of_mem,
          Set.indicator_of_notMem, not_false_eq_true, hθ0, zero_smul]
      simp [eucGen, hbk0, hσk0]
  have hfy_K₂ : f y ∈ K₂ := Or.inr ⟨y, Metric.mem_closedBall_self (by positivity), rfl⟩
  have hG_fy : G_out (f y) = 0 := by simp [G_out, hξ_one (f y) (hK₂_Vmid hfy_K₂)]
  have hG_ae_zero : ∀ t : ℝ≥0, ∀ᵐ ω₀ ∂P₀, G_out (Zk t ω₀) = 0 := fun t ↦ by
    have hexp := hG_ito.expectation_eq_of_bdd t (M := 1)
      (.of_forall fun ω₀ s _ ↦ by
        have h01 := hξ_01 (Zk s ω₀)
        rw [abs_of_nonneg (by dsimp [G_out]; linarith [h01.2])]
        dsimp [G_out]; linarith [h01.1])
      (by
        change Integrable (fun ω₀ ↦ ∫ s in Ioc 0 t, |eucGen bk σk G_out (Zk s ω₀)| ∂nnvolume) P₀
        simp_rw [hLG_zero, abs_zero, integral_zero]
        exact integrable_zero _ _ _)
    change ∫ ω₀, G_out (Zk t ω₀) ∂P₀ =
      (∫ _, G_out (f y) ∂P₀) + ∫ ω₀, (∫ s in Ioc 0 t, eucGen bk σk G_out (Zk s ω₀) ∂nnvolume) ∂P₀
      at hexp
    simp_rw [hG_fy, hLG_zero, integral_zero, zero_add] at hexp
    have hG_int : Integrable (fun ω₀ ↦ G_out (Zk t ω₀)) P₀ :=
      (integrable_const (1 : ℝ)).mono'
        (((hG_ito.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ₀.le t)).aestronglyMeasurable)
        (.of_forall fun ω₀ ↦ by
          have h01 := hξ_01 (Zk t ω₀)
          rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [G_out]; linarith [h01.2])]
          dsimp [G_out]; linarith [h01.1])
    exact (integral_eq_zero_iff_of_nonneg
      (fun ω₀ ↦ by dsimp [G_out]; linarith [(hξ_01 (Zk t ω₀)).2]) hG_int).mp hexp
  -- Step B: Normal-distance Lyapunov function `F_k(z) = ‖ψ(z) • (z - f(r z))‖^2`.
  obtain ⟨V_ψ, ψ, -, hclOk_Vψ, hψ_cd, hψ_supp, -, hψ_one, hψ_U₃⟩ :=
    exists_smooth_compact_cutoff_nhds hOk_comp hU₃_open hOk_U₃
  have hψ_W : tsupport ψ ⊆ W := fun z hz ↦ (hψ_U₃ hz).1
  let vk : Euc(N) → Euc(N) := W.indicator fun z ↦ ψ z • (z - f (r z))
  obtain ⟨hvk_cd, hvk_supp⟩ :=
    contDiff_and_compactSupport_indicator_smul hW_open hψ_cd hψ_supp hψ_W hfr_on
  let gm (m : Fin N) (z : Euc(N)) : ℝ := (vk z).ofLp m
  have hgm_cd (m : Fin N) : ContDiff ℝ ∞ (gm m) :=
    (EuclideanSpace.proj m : Euc(N) →L[ℝ] ℝ).contDiff.comp hvk_cd
  have hgm_supp (m : Fin N) : HasCompactSupport (gm m) :=
    hasCompactSupport_of_eq_zero hvk_supp fun z hz ↦ by dsimp only [gm, vk]; rw [hz]; simp
  have hgm_comp_f (m : Fin N) : gm m ∘ f = 0 := by
    ext p
    have hfpW : f p ∈ W := hfW ⟨p, rfl⟩
    simp only [Function.comp_apply, Pi.zero_apply, gm, vk, Set.indicator_of_mem hfpW,
      hrf p, sub_self, smul_zero, PiLp.zero_apply]
  let Fk : Euc(N) → ℝ := fun z ↦ ∑ m : Fin N, (gm m z) ^ 2
  have hFk_cd : ContDiff ℝ ∞ Fk := ContDiff.sum fun m _ ↦ (hgm_cd m).pow 2
  have hFk_supp : HasCompactSupport Fk :=
    hasCompactSupport_of_eq_zero hvk_supp fun z hz ↦ by dsimp only [Fk, gm, vk]; rw [hz]; simp
  have hgm_d1_lip (m i : Fin N) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : Euc(N),
        |fderiv ℝ (gm m) z₁ (EuclideanSpace.single i (1 : ℝ)) -
          fderiv ℝ (gm m) z₂ (EuclideanSpace.single i (1 : ℝ))| ≤ L * ‖z₁ - z₂‖ := by
    let d1 : Euc(N) → ℝ := fun z ↦ fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ))
    have hd1_cd : ContDiff ℝ ∞ d1 :=
      ((hgm_cd m).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hd1_supp : HasCompactSupport d1 :=
      hasCompactSupport_of_eq_zero ((hgm_supp m).fderiv ℝ) fun z hz ↦ by
        dsimp only [d1]; rw [hz]; simp
    obtain ⟨L, hL0, hL⟩ :=
      exists_lipschitz_of_contDiff_hasCompactSupport (hd1_cd.of_le (by norm_num)) hd1_supp
    exact ⟨L, hL0, fun z₁ z₂ ↦ by simpa [Real.norm_eq_abs, d1] using hL z₁ z₂⟩
  have hgm_d2_lip (m i j : Fin N) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : Euc(N),
        |fderiv ℝ (fderiv ℝ (gm m)) z₁
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) -
          fderiv ℝ (fderiv ℝ (gm m)) z₂
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
          L * ‖z₁ - z₂‖ := by
    let d2 : Euc(N) → ℝ := fun z ↦
      fderiv ℝ (fderiv ℝ (gm m)) z
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    have hd2_cd : ContDiff ℝ ∞ d2 :=
      ((((hgm_cd m).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
        (by simp)).clm_apply contDiff_const).clm_apply contDiff_const
    have hd2_supp : HasCompactSupport d2 :=
      hasCompactSupport_of_eq_zero (((hgm_supp m).fderiv ℝ).fderiv ℝ) fun z hz ↦ by
        dsimp only [d2]; rw [hz]; simp
    obtain ⟨L, hL0, hL⟩ :=
      exists_lipschitz_of_contDiff_hasCompactSupport (hd2_cd.of_le (by norm_num)) hd2_supp
    exact ⟨L, hL0, fun z₁ z₂ ↦ by simpa [Real.norm_eq_abs, d2] using hL z₁ z₂⟩
  choose Ld1 hLd1_0 hLd1 using fun p : Fin N × Fin N ↦ hgm_d1_lip p.1 p.2
  choose Ld2 hLd2_0 hLd2 using fun p : Fin N × Fin N × Fin N ↦ hgm_d2_lip p.1 p.2.1 p.2.2
  obtain ⟨Mb_raw, hMb_raw⟩ := hbk_supp.exists_bound_of_continuous hbk_cd.continuous
  let Mb : ℝ := max Mb_raw 0
  have hMb0 : 0 ≤ Mb := le_max_right _ 0
  have hMb (z : Euc(N)) : ‖bk z‖ ≤ Mb := (hMb_raw z).trans (le_max_left _ 0)
  have hσ_bdd_ij : ∀ p : Fin N × Fin N, ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |σk z p.1 p.2| ≤ M := fun p ↦ by
    obtain ⟨M, hM⟩ := (hσk_cd_supp p.1 p.2).2.exists_bound_of_continuous
      (hσk_cd_supp p.1 p.2).1.continuous
    refine ⟨max M 0, le_max_right M 0, fun z ↦ ?_⟩
    have hMz : |σk z p.1 p.2| ≤ M := by simpa [Real.norm_eq_abs] using hM z
    exact hMz.trans (le_max_left M 0)
  choose Mσ hMσ0 hMσ using hσ_bdd_ij
  let Mσ_tot : ℝ := 1 + ∑ p : Fin N × Fin N, Mσ p
  have hMσ_tot_pos : 0 < Mσ_tot :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _ ↦ hMσ0 p)
  have hMσ_le (i j : Fin N) (z : Euc(N)) : |σk z i j| ≤ Mσ_tot :=
    (hMσ (i, j) z).trans ((Finset.single_le_sum (fun p _ ↦ hMσ0 p)
      (Finset.mem_univ (i, j))).trans (le_add_of_nonneg_left zero_le_one))
  have hLFk_bound : ∃ C_F : ℝ, 0 ≤ C_F ∧ ∀ z : Euc(N), eucGen bk σk Fk z ≤ C_F * Fk z := by
    let L_all : ℝ := (∑ p : Fin N × Fin N, Ld1 p) + ∑ p : Fin N × Fin N × Fin N, Ld2 p
    have hL_all0 : 0 ≤ L_all := add_nonneg (Finset.sum_nonneg fun p _ ↦ hLd1_0 p)
      (Finset.sum_nonneg fun p _ ↦ hLd2_0 p)
    let C_m : ℝ := 2 * L_all * Mb + (N : ℝ) * L_all * Mσ_tot ^ 2 +
      (N : ℝ) * (L_all * Mσ_tot) ^ 2
    have hCm0 : 0 ≤ C_m := by positivity
    refine ⟨(N : ℝ) * C_m, mul_nonneg (Nat.cast_nonneg N) hCm0, fun z ↦ ?_⟩
    by_cases hzθ : z ∈ tsupport θ
    · have hzW : z ∈ W := hθ_W hzθ
      let p : M := r z
      have hzOk : z ∈ O_k := by
        rw [mem_support]
        linarith [hξ_one z (hK₂_Vmid (Or.inl hzθ))]
      have hψ1 : ψ z = 1 := hψ_one z (hclOk_Vψ (subset_closure hzOk))
      have hvk_eq : vk z = z - f p := by simp only [vk, Set.indicator_of_mem hzW, hψ1, one_smul, p]
      have hFk_eq : Fk z = ‖z - f p‖ ^ 2 := by
        dsimp only [Fk, gm]; rw [hvk_eq, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]
      have hbk_z (i : Fin N) : (bk z).ofLp i =
          (θ z) ^ 2 * ((1 / 2 : ℝ) * (RiemannianGeometry.immersionMeanCurvature I f p).ofLp i) := by
        simp only [bk, Set.indicator_of_mem hzW, PiLp.smul_apply, smul_eq_mul, p]
      have hσk_z (i l : Fin N) : σk z i l = θ z * immersionProjMatrix I f p i l := by
        simp only [σk, Matrix.of_apply, Set.indicator_of_mem hzW, smul_eq_mul, p]
      have hm_le (m : Fin N) : 2 * gm m z * eucGen bk σk (gm m) z +
          ∑ l : Fin N, (∑ i : Fin N,
            fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) * σk z i l) ^ 2 ≤
          C_m * ‖z - f p‖ ^ 2 := by
        have hgen_fp : (∑ i : Fin N,
              fderiv ℝ (gm m) (f p) (EuclideanSpace.single i (1 : ℝ)) * (bk z).ofLp i) +
            (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
              fderiv ℝ (fderiv ℝ (gm m)) (f p) (EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single j (1 : ℝ)) * ∑ l : Fin N, σk z i l * σk z j l = 0 := by
          have hid := halfLaplaceBeltrami_comp_isometricImmersion hf_cmd hf_inner
            ((hgm_cd m).of_le (by simp)) p
          dsimp only at hid
          rw [hgm_comp_f m, ProbabilityTheory.halfLaplaceBeltrami_zero] at hid
          have hσ2 (i j l : Fin N) : σk z i l * σk z j l =
              (θ z) ^ 2 * (immersionProjMatrix I f p i l * immersionProjMatrix I f p j l) := by
            rw [hσk_z i l, hσk_z j l]; ring
          simp_rw [hbk_z, hσ2, ← Finset.mul_sum]
          have hfactor :
              (∑ i : Fin N, fderiv ℝ (gm m) (f p) (EuclideanSpace.single i (1 : ℝ)) *
                ((θ z) ^ 2 * ((1 / 2 : ℝ) *
                  (RiemannianGeometry.immersionMeanCurvature I f p).ofLp i))) +
              (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
                fderiv ℝ (fderiv ℝ (gm m)) (f p) (EuclideanSpace.single i (1 : ℝ))
                  (EuclideanSpace.single j (1 : ℝ)) *
                  ((θ z) ^ 2 * ∑ l : Fin N,
                    immersionProjMatrix I f p i l * immersionProjMatrix I f p j l) =
              (θ z) ^ 2 *
                ((∑ i : Fin N, fderiv ℝ (gm m) (f p) (EuclideanSpace.single i (1 : ℝ)) *
                  ((1 / 2 : ℝ) * (RiemannianGeometry.immersionMeanCurvature I f p).ofLp i)) +
                (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
                  fderiv ℝ (fderiv ℝ (gm m)) (f p) (EuclideanSpace.single i (1 : ℝ))
                    (EuclideanSpace.single j (1 : ℝ)) * ∑ l : Fin N,
                      immersionProjMatrix I f p i l * immersionProjMatrix I f p j l) := by
            rw [mul_add]; congr 1
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            · rw [← mul_assoc, mul_comm ((θ z) ^ 2) (1 / 2 : ℝ), mul_assoc]; congr 1
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hfactor, ← hid, mul_zero]
        have hgrad_fp (l : Fin N) : ∑ i : Fin N,
            fderiv ℝ (gm m) (f p) (EuclideanSpace.single i (1 : ℝ)) * σk z i l = 0 := by
          obtain ⟨v_l, hv_l⟩ := exists_mvfderiv_eq_immersionProjMatrix_col (I := I) f p l
          have hσ_eq (i : Fin N) : σk z i l = θ z * (mvfderiv I f p v_l).ofLp i := by
            rw [hσk_z i l, hv_l i]
          simp_rw [hσ_eq]
          have hsum : (∑ i : Fin N, fderiv ℝ (gm m) (f p) (EuclideanSpace.single i (1 : ℝ)) *
              (θ z * (mvfderiv I f p v_l).ofLp i)) =
              θ z * fderiv ℝ (gm m) (f p) (mvfderiv I f p v_l) := by
            rw [clm_apply_eq_sum_single (fderiv ℝ (gm m) (f p)) (mvfderiv I f p v_l),
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have hmv0 : fderiv ℝ (gm m) (f p) (mvfderiv I f p v_l) =
              mvfderiv I (gm m ∘ f) p v_l :=
            (PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt
              (((hgm_cd m).differentiable (by simp) (f p)).hasFDerivAt)
              (hf_cmd.mdifferentiable (by simp) p) v_l).symm
          rw [hsum, hmv0, hgm_comp_f m, mvfderiv_zero, zero_apply, mul_zero]
        have hgm_abs : |gm m z| ≤ ‖z - f p‖ := by
          dsimp only [gm]; rw [hvk_eq]; exact PiLp.norm_apply_le (z - f p) m
        have hsum_d1 : ∑ i : Fin N, Ld1 (m, i) ≤ L_all := by
          have hsub_sum : ∑ i : Fin N, Ld1 (m, i) ≤ ∑ q : Fin N × Fin N, Ld1 q := by
            rw [Fintype.sum_prod_type]
            exact Finset.single_le_sum (fun m' _ ↦ Finset.sum_nonneg fun i _ ↦ hLd1_0 (m', i))
              (Finset.mem_univ m)
          exact hsub_sum.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun q _ ↦ hLd2_0 q))
        have hdiff1 : |∑ i : Fin N,
            (fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) -
              fderiv ℝ (gm m) (f p) (EuclideanSpace.single i (1 : ℝ))) * (bk z).ofLp i| ≤
            L_all * Mb * ‖z - f p‖ := by
          calc |∑ i : Fin N, (fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) -
                  fderiv ℝ (gm m) (f p) (EuclideanSpace.single i (1 : ℝ))) * (bk z).ofLp i|
              ≤ ∑ i : Fin N, (Ld1 (m, i) * ‖z - f p‖) * Mb := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                rw [abs_mul]
                exact mul_le_mul (hLd1 (m, i) z (f p))
                  ((PiLp.norm_apply_le (bk z) i).trans (hMb z)) (abs_nonneg _)
                  (mul_nonneg (hLd1_0 (m, i)) (norm_nonneg _))
            _ = (∑ i : Fin N, Ld1 (m, i)) * Mb * ‖z - f p‖ := by
                rw [Finset.sum_mul, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ ≤ L_all * Mb * ‖z - f p‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_d1 hMb0)
                  (norm_nonneg _)
        have hdiff2 : |(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            (fderiv ℝ (fderiv ℝ (gm m)) z (EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single j (1 : ℝ)) -
              fderiv ℝ (fderiv ℝ (gm m)) (f p) (EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single j (1 : ℝ))) * ∑ l : Fin N, σk z i l * σk z j l| ≤
            (1 / 2 : ℝ) * (N : ℝ) * L_all * Mσ_tot ^ 2 * ‖z - f p‖ := by
          have hσ_sum_abs (i j : Fin N) :
              |∑ l : Fin N, σk z i l * σk z j l| ≤ (N : ℝ) * Mσ_tot ^ 2 := by
            calc |∑ l : Fin N, σk z i l * σk z j l|
                ≤ ∑ _l : Fin N, Mσ_tot * Mσ_tot := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
                  rw [abs_mul]
                  exact mul_le_mul (hMσ_le i l z) (hMσ_le j l z) (abs_nonneg _) hMσ_tot_pos.le
              _ = (N : ℝ) * Mσ_tot ^ 2 := by simp [sq]
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hinner_le : |∑ i : Fin N, ∑ j : Fin N,
              (fderiv ℝ (fderiv ℝ (gm m)) z (EuclideanSpace.single i (1 : ℝ))
                  (EuclideanSpace.single j (1 : ℝ)) -
                fderiv ℝ (fderiv ℝ (gm m)) (f p) (EuclideanSpace.single i (1 : ℝ))
                  (EuclideanSpace.single j (1 : ℝ))) * ∑ l : Fin N, σk z i l * σk z j l| ≤
              (N : ℝ) * L_all * Mσ_tot ^ 2 * ‖z - f p‖ := by
            calc |∑ i : Fin N, ∑ j : Fin N,
                  (fderiv ℝ (fderiv ℝ (gm m)) z (EuclideanSpace.single i (1 : ℝ))
                      (EuclideanSpace.single j (1 : ℝ)) -
                    fderiv ℝ (fderiv ℝ (gm m)) (f p) (EuclideanSpace.single i (1 : ℝ))
                      (EuclideanSpace.single j (1 : ℝ))) * ∑ l : Fin N, σk z i l * σk z j l|
                ≤ ∑ i : Fin N, ∑ j : Fin N, (Ld2 (m, i, j) * ‖z - f p‖) *
                    ((N : ℝ) * Mσ_tot ^ 2) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                  rw [abs_mul]
                  exact mul_le_mul (hLd2 (m, i, j) z (f p)) (hσ_sum_abs i j) (abs_nonneg _)
                    (mul_nonneg (hLd2_0 (m, i, j)) (norm_nonneg _))
              _ = (∑ i : Fin N, ∑ j : Fin N, Ld2 (m, i, j)) *
                    ((N : ℝ) * Mσ_tot ^ 2 * ‖z - f p‖) := by
                  simp_rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ L_all * ((N : ℝ) * Mσ_tot ^ 2 * ‖z - f p‖) := by
                  have hsub2 : ∑ i : Fin N, ∑ j : Fin N, Ld2 (m, i, j) ≤
                      ∑ q : Fin N × Fin N × Fin N, Ld2 q := by
                    rw [Fintype.sum_prod_type]
                    refine (Finset.single_le_sum
                      (fun m' _ ↦ Finset.sum_nonneg fun r _ ↦ hLd2_0 (m', r.1, r.2))
                      (Finset.mem_univ m)).trans_eq' (by rw [Fintype.sum_prod_type])
                  exact mul_le_mul_of_nonneg_right
                    (hsub2.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun q _ ↦ hLd1_0 q)))
                    (by positivity)
              _ = (N : ℝ) * L_all * Mσ_tot ^ 2 * ‖z - f p‖ := by ring
          linarith [hinner_le]
        have hLgm_abs : |eucGen bk σk (gm m) z| ≤
            (L_all * Mb + (1 / 2 : ℝ) * (N : ℝ) * L_all * Mσ_tot ^ 2) * ‖z - f p‖ := by
          have hsub_eq : eucGen bk σk (gm m) z =
              (∑ i : Fin N, (fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) -
                  fderiv ℝ (gm m) (f p) (EuclideanSpace.single i (1 : ℝ))) * (bk z).ofLp i) +
              (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
                (fderiv ℝ (fderiv ℝ (gm m)) z (EuclideanSpace.single i (1 : ℝ))
                    (EuclideanSpace.single j (1 : ℝ)) -
                  fderiv ℝ (fderiv ℝ (gm m)) (f p) (EuclideanSpace.single i (1 : ℝ))
                    (EuclideanSpace.single j (1 : ℝ))) * ∑ l : Fin N, σk z i l * σk z j l := by
            dsimp only [eucGen]
            simp_rw [sub_mul, Finset.sum_sub_distrib]
            linarith [hgen_fp]
          rw [hsub_eq]; exact (abs_add_le _ _).trans (by linarith [hdiff1, hdiff2])
        have hterm_quad : ∑ l : Fin N,
            (∑ i : Fin N,
              fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) * σk z i l) ^ 2 ≤
            (N : ℝ) * (L_all * Mσ_tot) ^ 2 * ‖z - f p‖ ^ 2 := by
          have hl_le (l : Fin N) :
              |∑ i : Fin N,
                fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) * σk z i l| ≤
                L_all * Mσ_tot * ‖z - f p‖ := by
            have hsub_l : ∑ i : Fin N,
                fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) * σk z i l =
                ∑ i : Fin N, (fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) -
                  fderiv ℝ (gm m) (f p) (EuclideanSpace.single i (1 : ℝ))) * σk z i l := by
              simp_rw [sub_mul, Finset.sum_sub_distrib, hgrad_fp l, sub_zero]
            rw [hsub_l]
            calc |∑ i : Fin N, (fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) -
                    fderiv ℝ (gm m) (f p) (EuclideanSpace.single i (1 : ℝ))) * σk z i l|
                ≤ ∑ i : Fin N, (Ld1 (m, i) * ‖z - f p‖) * Mσ_tot := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                  rw [abs_mul]
                  exact mul_le_mul (hLd1 (m, i) z (f p)) (hMσ_le i l z) (abs_nonneg _)
                    (mul_nonneg (hLd1_0 (m, i)) (norm_nonneg _))
              _ = (∑ i : Fin N, Ld1 (m, i)) * (Mσ_tot * ‖z - f p‖) := by
                  simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ L_all * Mσ_tot * ‖z - f p‖ := by
                  nlinarith [mul_le_mul_of_nonneg_right hsum_d1
                    (mul_nonneg hMσ_tot_pos.le (norm_nonneg (z - f p)))]
          calc ∑ l : Fin N,
                (∑ i : Fin N,
                  fderiv ℝ (gm m) z (EuclideanSpace.single i (1 : ℝ)) * σk z i l) ^ 2
              ≤ ∑ _l : Fin N, (L_all * Mσ_tot * ‖z - f p‖) ^ 2 := by
                refine Finset.sum_le_sum fun l _ ↦ ?_
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hl_le l) 2
            _ = (N : ℝ) * (L_all * Mσ_tot) ^ 2 * ‖z - f p‖ ^ 2 := by simp; ring
        have hterm_lin : 2 * gm m z * eucGen bk σk (gm m) z ≤
            (2 * L_all * Mb + (N : ℝ) * L_all * Mσ_tot ^ 2) * ‖z - f p‖ ^ 2 := by
          have habs_mul : |2 * gm m z * eucGen bk σk (gm m) z| ≤
              (2 * L_all * Mb + (N : ℝ) * L_all * Mσ_tot ^ 2) * ‖z - f p‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            calc 2 * |gm m z| * |eucGen bk σk (gm m) z|
                ≤ (2 * ‖z - f p‖) *
                    ((L_all * Mb + (1 / 2 : ℝ) * (N : ℝ) * L_all * Mσ_tot ^ 2) * ‖z - f p‖) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hgm_abs zero_le_two) hLgm_abs
                    (abs_nonneg _) (by positivity)
              _ = (2 * L_all * Mb + (N : ℝ) * L_all * Mσ_tot ^ 2) * ‖z - f p‖ ^ 2 := by ring
          exact (le_abs_self _).trans habs_mul
        dsimp only [C_m]
        linarith [hterm_lin, hterm_quad]
      rw [hFk_eq, show eucGen bk σk Fk z = _ from eucGen_sum_sq_eq bk σk hgm_cd z]
      calc (∑ m : Fin N, _) ≤ ∑ _m : Fin N, C_m * ‖z - f p‖ ^ 2 :=
            Finset.sum_le_sum fun m _ ↦ hm_le m
        _ = (N : ℝ) * C_m * ‖z - f p‖ ^ 2 := by simp; ring
    · have hθ0 : θ z = 0 := image_eq_zero_of_notMem_tsupport hzθ
      have hbk0 : bk z = 0 := by
        by_cases hzW : z ∈ W <;> simp only [bk, hzW, Set.indicator_of_mem, Set.indicator_of_notMem,
          not_false_eq_true, hθ0, zero_pow two_ne_zero, zero_smul]
      have hσk0 : ∀ i l, σk z i l = 0 := fun i l ↦ by
        by_cases hzW : z ∈ W <;> simp only [σk, Matrix.of_apply, hzW, Set.indicator_of_mem,
          Set.indicator_of_notMem, not_false_eq_true, hθ0, zero_smul]
      have hLF0 : eucGen bk σk Fk z = 0 := by simp [eucGen, hbk0, hσk0]
      rw [hLF0]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨C_F, hCF0, hLFk_le⟩ := hLFk_bound
  have hFk_fy : Fk (f y) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      have h0 : gm m (f y) = 0 := congrFun (hgm_comp_f m) y
      simp [h0]
  have hFk_indist : ∀ᵐ ω₀ ∂P₀, ∀ t : ℝ≥0, Fk (Zk t ω₀) = 0 :=
    ae_zero_of_eucGen_le_mul hbk_cd.continuous (fun i j ↦ (hσk_cd_supp i j).1.continuous)
      hZk.isStronglyPredictable hZk.ae_continuous hZk_loc hFk_cd hFk_supp
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hFk_fy hCF0 hLFk_le
  have hG_indist : (fun t ω₀ ↦ G_out (Zk t ω₀)) ≡ᵐ[P₀] 0 :=
    (indist_iff_forall_ae_eq (hZk.ae_continuous.mono fun _ hc ↦ hG_cd.continuous.comp hc)
      (.of_forall fun _ ↦ continuous_const)).mpr hG_ae_zero
  refine ⟨bk, σk, Zk, hlip_tot, hbk_on_ball, hZk, ?_⟩
  filter_upwards [hG_indist, hFk_indist] with ω₀ hG0 hF0 t
  have hGt : G_out (Zk t ω₀) = 0 := hG0 t
  have hξt : ξ (Zk t ω₀) = 1 := by dsimp [G_out] at hGt; linarith
  have hzOk : Zk t ω₀ ∈ O_k := by rw [mem_support]; linarith [hξt]
  have hzU₃ : Zk t ω₀ ∈ U₃ := hOk_U₃ (subset_closure hzOk)
  have hψt : ψ (Zk t ω₀) = 1 := hψ_one (Zk t ω₀) (hclOk_Vψ (subset_closure hzOk))
  have hFt : Fk (Zk t ω₀) = 0 := hF0 t
  have hgm0 : ∀ m : Fin N, gm m (Zk t ω₀) = 0 := fun m ↦ by
    have hle : (gm m (Zk t ω₀)) ^ 2 ≤ Fk (Zk t ω₀) :=
      Finset.single_le_sum (f := fun m' : Fin N ↦ (gm m' (Zk t ω₀)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
    exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hFt) (sq_nonneg _))
  have hvk0 : vk (Zk t ω₀) = 0 := by ext m; exact hgm0 m
  simp only [vk, Set.indicator_of_mem hzU₃.1, hψt, one_smul] at hvk0
  exact ⟨hzU₃.1, sub_eq_zero.mp hvk0, hzU₃.2⟩

/-- **Truncated extrinsic Hsu–Itô SDE family on Nash's isometric embedding**: for any proper smooth
boundaryless Riemannian manifold `(M, g)` and starting point `y : M`, there exist an ambient
dimension `N`, a `C^∞` isometric embedding `f : M → ℝ^N`, an open tubular neighborhood `W ⊇ f(M)`
with smooth retraction `r : ℝ^N → M` (`r ∘ f = id`), and a sequence of globally Lipschitz SDE
solutions `(Z_k)_{k ∈ ℕ}` on `MultiWienerSpace (Fin N)` started at `f y` such that:
1. `(b_k, σ_k)` agrees with `((1/2) H_M ∘ r, P_M ∘ r)` on `f(closedBall y (k + 1))`, and
2. almost surely for all `t ≥ 0`, `Z_k t ω = f (r (Z_k t ω))` and `r (Z_k t ω) ∈ B(y, k + 3)`. -/
theorem exists_truncatedExtrinsicBrownianSDE_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (y : M) :
    ∃ (N : ℕ) (f : M → Euc(N)) (W : Set (Euc(N))) (r : Euc(N) → M)
      (b : ℕ → Euc(N) → Euc(N)) (σ : ℕ → Euc(N) → Matrix (Fin N) (Fin N) ℝ)
      (Z : ℕ → ℝ≥0 → MultiWienerSpace (Fin N) → Euc(N)),
      IsIsometricEmbedding I 𝓘(ℝ, Euc(N)) ∞ f ∧
      IsOpen W ∧ range f ⊆ W ∧ ContMDiffOn 𝓘(ℝ, Euc(N)) I ∞ r W ∧ (∀ p : M, r (f p) = p) ∧
      (∀ k : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : Euc(N),
        ‖b k z₁ - b k z₂‖ ≤ L * ‖z₁ - z₂‖ ∧
          ∀ i j : Fin N, |σ k z₁ i j - σ k z₂ i j| ≤ L * ‖z₁ - z₂‖) ∧
      (∀ k : ℕ, ∀ p ∈ Metric.closedBall y (k + 1 : ℝ),
        b k (f p) = (1 / 2 : ℝ) • RiemannianGeometry.immersionMeanCurvature I f p ∧
          σ k (f p) = immersionProjMatrix I f p) ∧
      (∀ k : ℕ, IsMultiItoSDESolution (multiWienerFiltration (Fin N))
        (multiWienerCoord (κ := Fin N)) (multiWienerMeasure (Fin N))
        (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j) (b k) (σ k) (fun _ ↦ f y) (Z k)) ∧
      (∀ k : ℕ, ∀ᵐ ω₀ ∂(multiWienerMeasure (Fin N)), ∀ t : ℝ≥0,
        Z k t ω₀ ∈ W ∧ Z k t ω₀ = f (r (Z k t ω₀)) ∧ r (Z k t ω₀) ∈ Metric.ball y (k + 3 : ℝ)) := by
  classical
  let _ : Nonempty M := ⟨y⟩
  obtain ⟨f, hf⟩ := TauCeti.exists_isIsometricEmbedding_euclideanSpace_nash_proof (I := I) (M := M)
  have hf_inner : ∀ p (v w : TangentSpace I p),
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f p v, mvfderiv I f p w⟫_ℝ := fun p v w ↦ by
    rw [← PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  let f_emb := SmoothEmbedding.ofIsSmoothEmbedding f hf.isSmoothEmbedding
  obtain ⟨W, hW_open, hfW, -, r, hr_cmd, hrf⟩ :=
    f_emb.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  have hfW' : range f ⊆ W := by rwa [SmoothEmbedding.coe_ofIsSmoothEmbedding] at hfW
  have hrf' : ∀ p : M, r (f p) = p := fun p ↦ by
    simpa only [f_emb, SmoothEmbedding.ofIsSmoothEmbedding_apply] using hrf p
  choose b σ Z hlip hball hSDE hinv using fun k : ℕ ↦
    exists_truncatedExtrinsicBrownianSDE_step hf.contMDiff hf_inner hW_open hfW' hr_cmd hrf' y k
  exact ⟨_, f, W, r, b, σ, Z, hf, hW_open, hfW', hr_cmd, hrf', hlip, hball, hSDE, hinv⟩

end TruncatedExtrinsicSDE

end PaperLib.ProbabilityTheory

end
end
