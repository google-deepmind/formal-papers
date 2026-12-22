module

public import PaperLib.InformationTheory.FisherInformation.FisherRao.Geodesics
public import PaperLib.InformationTheory.KullbackLeibler.FiniteJensenShannon

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Congruent Markov Embeddings and Chentsov's Uniqueness Theorem

Finite-alphabet formalization of Chentsov's uniqueness theorem under standard Lean axioms,
characterizing the Fisher–Rao metric as the unique continuous family of Riemannian metrics on
finite open probability simplices $\Delta_n^\circ$ invariant under congruent Markov embeddings:

1. **Congruent Markov embeddings**: `InformationTheory.MarkovCongruence` models surjective state
   refinements $\pi : \kappa \twoheadrightarrow \iota$ with positive fiber-normalized splitting
   weights, inducing row-stochastic matrices `MarkovCongruence.toMatrix`, smooth embeddings
   `MarkovCongruence.mapOpenSimplex` matching `InformationTheory.markovPushforward`, tangent
   embeddings `MarkovCongruence.mapTangent` matching `mfderiv`, composition, bijections, uniform
   refinements, and rational subdivisions, together with congruent Markov invariance of
   `InformationTheory.fisherRaoInner`, `InformationTheory.fisherRaoRiemannianMetric`, and
   `InformationTheory.jsdBase2RiemannianMetric`.
2. **Chentsov's uniqueness theorem**: On `OpenProbSimplex (Fin n)` ($n \ge 1$), any symmetric,
   positive-definite, continuous family `InformationTheory.StatisticalMetricFamily` invariant under
   all `MarkovCongruence` embeddings is a unique positive scalar multiple of
   `InformationTheory.fisherRaoBilin` (`InformationTheory.chentsov_uniqueness`), deduced via
   $S_n$-invariance at the uniform distribution, two-way uniform subdivision $U_2 \to U_{2n}$ and
   $U_n \to U_{2n}$, rational simplex splitting $p \mapsto U_N$, and density of positive rational
   distributions (`InformationTheory.dense_rational_openProbSimplex`).
3. **Riemannian bundle corollary and sharpness witnesses**: `chentsov_uniqueness_riemannianMetric`
   transfers uniqueness to smooth Riemannian bundle metrics `Bundle.ContMDiffRiemannianMetric`,
   while explicit witnesses on `Fin 2` and `Fin 4` show sharpness of every hypothesis (Euclidean
   flat metric, $S_n$-invariant conformal distortion, non-congruent stochastic contraction, and the
   zero metric).

## Main declarations

* `InformationTheory.MarkovCongruence`, `InformationTheory.MarkovCongruence.toMatrix`,
  `InformationTheory.MarkovCongruence.mapOpenSimplex`,
  `InformationTheory.MarkovCongruence.mapTangent`, `InformationTheory.MarkovCongruence.comp`,
  `InformationTheory.MarkovCongruence.ofEquiv`,
  `InformationTheory.MarkovCongruence.uniformRefine`,
  `InformationTheory.MarkovCongruence.rationalSubdivision`: congruent Markov embeddings and basic
  operations.
* `InformationTheory.fisherRaoInner_mapTangent_markovCongruence`,
  `InformationTheory.fisherRaoRiemannianMetric_pullback_markovCongruence`,
  `InformationTheory.jsdBase2RiemannianMetric_pullback_markovCongruence`: congruent Markov
  invariance of the Fisher–Rao and base-$2$ Jensen–Shannon metrics.
* `InformationTheory.StatisticalMetricFamily`, `InformationTheory.IsCongruentMarkovInvariant`,
  `InformationTheory.IsSymmetricPosDefMetricFamily`, `InformationTheory.IsContinuousMetricFamily`:
  metric family invariance, definiteness, and continuity predicates.
* `InformationTheory.eq_smul_sum_mul_of_perm_invariant`,
  `InformationTheory.dense_rational_openProbSimplex`, `InformationTheory.chentsov_uniqueness`,
  `InformationTheory.chentsov_uniqueness_riemannianMetric`: Chentsov's uniqueness theorem at both
  algebraic and Riemannian bundle levels.
* `InformationTheory.not_isCongruentMarkovInvariant_euclideanSimplexFamily`,
  `InformationTheory.not_isCongruentMarkovInvariant_conformalFisherRao`,
  `InformationTheory.nonCongruentMarkov_not_preserve_fisherRao`,
  `InformationTheory.not_isSymmetricPosDefMetricFamily_zero`: sharpness witnesses.

## References

* Brian Keith-Norambuena, *An Information-Geometric Justification for Composite Coherence in
  Event-Based Narrative Extraction*, arXiv:2606.29118 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Finset Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

namespace InformationTheory

/-! ### Section 1: Congruent Markov Embeddings and Fisher–Rao Invariance -/

section MarkovCongruenceSection

/-- A congruent Markov embedding from `ι` to `κ`: a surjective partition `proj : κ → ι` equipped
with strictly positive splitting weights `weight : κ → ℝ` summing to `1` on every fiber. -/
@[ext]
structure MarkovCongruence (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] where
  /-- Coarse-graining surjection mapping refined states `κ` onto source states `ι`. -/
  proj : κ → ι
  /-- Surjectivity ensuring every source state has a nonempty fiber. -/
  proj_surjective : Function.Surjective proj
  /-- Conditional splitting probabilities within each fiber. -/
  weight : κ → ℝ
  /-- Strict positivity of every splitting weight. -/
  weight_pos : ∀ j, 0 < weight j
  /-- Normalization of splitting weights over each fiber `proj ⁻¹' {i}`. -/
  fiber_sum : ∀ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ proj j = i), weight j = 1

/-- Summation over fibers collapses `∑ j, f (K.proj j) * K.weight j` to `∑ i, f i`. -/
theorem MarkovCongruence.sum_comp_mul_weight {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) (f : ι → ℝ) :
    ∑ j : κ, f (K.proj j) * K.weight j = ∑ i : ι, f i := by
  rw [← Finset.sum_fiberwise Finset.univ K.proj fun j ↦ f (K.proj j) * K.weight j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ j ∈ Finset.univ.filter (fun j ↦ K.proj j = i), f (K.proj j) * K.weight j
      = ∑ j ∈ Finset.univ.filter (fun j ↦ K.proj j = i), f i * K.weight j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    _ = f i * ∑ j ∈ Finset.univ.filter (fun j ↦ K.proj j = i), K.weight j :=
        (Finset.mul_sum _ _ _).symm
    _ = f i := by rw [K.fiber_sum i, mul_one]

/-- Row-stochastic Markov transition matrix `ι × κ → ℝ` associated with `K`. -/
def MarkovCongruence.toMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ if K.proj j = i then K.weight j else 0

lemma MarkovCongruence.toMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) :
    K.toMatrix = Matrix.of fun i j ↦ if K.proj j = i then K.weight j else 0 := by rfl

@[simp, grind =]
theorem MarkovCongruence.toMatrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) (i : ι) (j : κ) :
    K.toMatrix i j = if K.proj j = i then K.weight j else 0 := by rfl

theorem MarkovCongruence.toMatrix_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) (i : ι) (j : κ) : 0 ≤ K.toMatrix i j := by
  rw [K.toMatrix_apply]; split_ifs
  · exact (K.weight_pos j).le
  · exact le_rfl

theorem MarkovCongruence.toMatrix_row_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) (i : ι) : ∑ j : κ, K.toMatrix i j = 1 := by
  simp_rw [K.toMatrix_apply, ← Finset.sum_filter]
  exact K.fiber_sum i

theorem MarkovCongruence.toMatrix_col_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) (j : κ) : ∑ i : ι, K.toMatrix i j = K.weight j := by
  simp

/-- Pushforward of `OpenProbSimplex ι` along a congruent Markov embedding `K`. -/
def MarkovCongruence.mapOpenSimplex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) (p : OpenProbSimplex ι) : OpenProbSimplex κ :=
  OpenProbSimplex.ofFun (fun j ↦ p.toProbSimplex.weights (K.proj j) * K.weight j)
    (fun j ↦ mul_pos (openProbSimplex_pos p (K.proj j)) (K.weight_pos j))
    (by rw [K.sum_comp_mul_weight (fun i ↦ p.toProbSimplex.weights i), openProbSimplex_sum_weights])

@[simp, grind =]
theorem MarkovCongruence.mapOpenSimplex_weights {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (K : MarkovCongruence ι κ) (p : OpenProbSimplex ι) (j : κ) :
    (K.mapOpenSimplex p).toProbSimplex.weights j =
      p.toProbSimplex.weights (K.proj j) * K.weight j := by
  simp [MarkovCongruence.mapOpenSimplex]

/-- Compatibility of `MarkovCongruence.mapOpenSimplex` with `markovPushforward`. -/
theorem MarkovCongruence.mapOpenSimplex_coe_eq_markovPushforward {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] (K : MarkovCongruence ι κ) (p : OpenProbSimplex ι) :
    (K.mapOpenSimplex p).toProbSimplex =
      markovPushforward K.toMatrix K.toMatrix_nonneg K.toMatrix_row_sum p.toProbSimplex := by
  refine ProbSimplex.ext fun j ↦ ?_
  rw [K.mapOpenSimplex_weights, markovPushforward_weights]
  have hsum : ∑ i : ι, p.toProbSimplex.weights i * K.toMatrix i j =
      p.toProbSimplex.weights (K.proj j) * K.weight j := by
    simp only [K.toMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact hsum.symm

/-- Injectivity of `K.mapOpenSimplex`. -/
theorem MarkovCongruence.mapOpenSimplex_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (K : MarkovCongruence ι κ) : Function.Injective K.mapOpenSimplex := by
  intro p q hpq
  refine OpenProbSimplex.ext fun i ↦ ?_
  obtain ⟨j, rfl⟩ := K.proj_surjective i
  have hj := congrArg (fun r : OpenProbSimplex κ ↦ r.toProbSimplex.weights j) hpq
  simp only [K.mapOpenSimplex_weights] at hj
  exact mul_right_cancel₀ (K.weight_pos j).ne' hj

/-- Continuity of `K.mapOpenSimplex`. -/
theorem MarkovCongruence.continuous_mapOpenSimplex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (K : MarkovCongruence ι κ) : Continuous K.mapOpenSimplex := by
  rw [isEmbedding_toProbSimplex.continuous_iff]
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ κ).continuous_iff]
  have hpi : Continuous (fun p : OpenProbSimplex ι ↦
      fun j : κ ↦ p.toProbSimplex.weights (K.proj j) * K.weight j) :=
    continuous_pi fun j ↦
      ((Convexity.StdSimplex.continuous_weights_apply ℝ (K.proj j)).comp
        continuous_toProbSimplex).mul continuous_const
  exact hpi.congr fun p ↦ funext fun j ↦ (K.mapOpenSimplex_weights p j).symm

/-- Pushforward linear map on zero-sum tangent spaces induced by `K`. -/
def MarkovCongruence.mapTangent {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) : simplexTangent ι →ₗ[ℝ] simplexTangent κ where
  toFun u := ⟨fun j ↦ u.val (K.proj j) * K.weight j, by
    rw [mem_simplexTangent_sum_iff, K.sum_comp_mul_weight (fun i ↦ u.val i)]
    exact mem_simplexTangent_sum_iff.mp u.property⟩
  map_add' u v := by ext j; simp [add_mul]
  map_smul' c u := by ext j; simp [mul_assoc]

@[simp, grind =]
theorem MarkovCongruence.mapTangent_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) (u : simplexTangent ι) (j : κ) :
    (K.mapTangent u).val j = u.val (K.proj j) * K.weight j := by rfl

theorem MarkovCongruence.mapTangent_injective {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (K : MarkovCongruence ι κ) : Function.Injective K.mapTangent := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  ext i
  obtain ⟨j, rfl⟩ := K.proj_surjective i
  have hj := congrArg (fun v : simplexTangent κ ↦ v.val j) hu
  simp only [K.mapTangent_apply, ZeroMemClass.coe_zero, Pi.zero_apply, mul_eq_zero] at hj
  exact hj.resolve_right (K.weight_pos j).ne'

/-- Analyticity of `K.mapOpenSimplex` between finite-dimensional simplex manifolds. -/
theorem MarkovCongruence.contMDiff_mapOpenSimplex {k m : ℕ}
    (K : MarkovCongruence (Fin (k + 1)) (Fin (m + 1))) {r : ℕ∞ω} :
    ContMDiff (𝓡 k) (𝓡 m) r K.mapOpenSimplex := by
  rw [contMDiff_openProbSimplex_iff m]
  let L : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a : Fin m ↦
        K.weight (Fin.castSucc a) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
            (K.proj (Fin.castSucc a)))
  have hcomp : openSimplexCoordProj m ∘ K.mapOpenSimplex =
      L ∘ fun p : OpenProbSimplex (Fin (k + 1)) ↦
        (p.toProbSimplex.weights : Fin (k + 1) → ℝ) := by
    ext p a
    simp only [Function.comp_apply, openSimplexCoordProj_apply, K.mapOpenSimplex_weights, L,
      ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      PiLp.coe_symm_continuousLinearEquiv, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, WithLp.ofLp_toLp, smul_eq_mul, mul_comm]
  rw [hcomp]
  exact L.contMDiff.comp (contMDiff_openProbSimplex_weights k)

/-- Under `openSimplexTangentEquiv`, the manifold differential of `K.mapOpenSimplex` is
`K.mapTangent`. -/
theorem openSimplexTangentEquiv_mfderiv_mapOpenSimplex {k m : ℕ}
    (K : MarkovCongruence (Fin (k + 1)) (Fin (m + 1))) (p : OpenProbSimplex (Fin (k + 1)))
    (u : TangentSpace (𝓡 k) p) :
    openSimplexTangentEquiv m (K.mapOpenSimplex p)
        (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p u) =
      K.mapTangent (openSimplexTangentEquiv k p u) := by
  ext j
  have hmdK : MDifferentiableAt (𝓡 k) (𝓡 m) K.mapOpenSimplex p :=
    (K.contMDiff_mapOpenSimplex (r := 1) p).mdifferentiableAt one_ne_zero
  have hmdW : MDifferentiableAt (𝓡 m) 𝓘(ℝ, Fin (m + 1) → ℝ)
      (fun q : OpenProbSimplex (Fin (m + 1)) ↦ (q.toProbSimplex.weights : Fin (m + 1) → ℝ))
      (K.mapOpenSimplex p) :=
    (contMDiff_openProbSimplex_weights m (K.mapOpenSimplex p)).mdifferentiableAt one_ne_zero
  let L : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearMap.pi fun j' : Fin (m + 1) ↦
      K.weight j' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) (K.proj j')
  have hcomp :
      (fun q : OpenProbSimplex (Fin (m + 1)) ↦ (q.toProbSimplex.weights : Fin (m + 1) → ℝ)) ∘
        K.mapOpenSimplex =
      L ∘ fun q : OpenProbSimplex (Fin (k + 1)) ↦
        (q.toProbSimplex.weights : Fin (k + 1) → ℝ) := by
    ext q j'
    simp only [Function.comp_apply, K.mapOpenSimplex_weights, L, ContinuousLinearMap.pi_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  have hw : MDifferentiableAt (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun q : OpenProbSimplex (Fin (k + 1)) ↦ (q.toProbSimplex.weights : Fin (k + 1) → ℝ)) p :=
    (contMDiff_openProbSimplex_weights k p).mdifferentiableAt one_ne_zero
  rw [← mvfderiv_openProbSimplex_weights_apply m (K.mapOpenSimplex p) _,
    ← mvfderiv_comp_apply p hmdW hmdK u, hcomp, L.mvfderiv_comp_apply hw u,
    mvfderiv_openProbSimplex_weights_apply k p u]
  simp only [L, ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, K.mapTangent_apply, mul_comm]

/-- Identity congruent Markov embedding. -/
def MarkovCongruence.id (ι : Type*) [Fintype ι] [DecidableEq ι] : MarkovCongruence ι ι where
  proj := _root_.id
  proj_surjective := Function.surjective_id
  weight := fun _ ↦ 1
  weight_pos _ := zero_lt_one
  fiber_sum i := by
    have hset : Finset.univ.filter (fun j : ι ↦ _root_.id j = i) = {i} := by
      ext j; simp
    rw [hset, Finset.sum_singleton]

@[simp]
theorem MarkovCongruence.mapOpenSimplex_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : OpenProbSimplex ι) : (MarkovCongruence.id ι).mapOpenSimplex p = p := by
  ext i; simp [MarkovCongruence.id]

@[simp]
theorem MarkovCongruence.mapTangent_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : simplexTangent ι) : (MarkovCongruence.id ι).mapTangent u = u := by
  ext i; simp [MarkovCongruence.id]

/-- Composition of congruent Markov embeddings `K : MarkovCongruence ι κ` and
`L : MarkovCongruence κ μ`. -/
def MarkovCongruence.comp {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ] (L : MarkovCongruence κ μ) (K : MarkovCongruence ι κ) :
    MarkovCongruence ι μ where
  proj := K.proj ∘ L.proj
  proj_surjective := K.proj_surjective.comp L.proj_surjective
  weight k := K.weight (L.proj k) * L.weight k
  weight_pos k := mul_pos (K.weight_pos (L.proj k)) (L.weight_pos k)
  fiber_sum i := by
    have heq : (∑ k ∈ Finset.univ.filter (fun k ↦ (K.proj ∘ L.proj) k = i),
        K.weight (L.proj k) * L.weight k) =
        ∑ k : μ, (if K.proj (L.proj k) = i then K.weight (L.proj k) else 0) * L.weight k := by
      simp only [Function.comp_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [heq, L.sum_comp_mul_weight (fun j ↦ if K.proj j = i then K.weight j else 0)]
    simpa [Finset.sum_filter] using K.fiber_sum i

@[simp]
theorem MarkovCongruence.mapOpenSimplex_comp {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ] (L : MarkovCongruence κ μ) (K : MarkovCongruence ι κ)
    (p : OpenProbSimplex ι) :
    (L.comp K).mapOpenSimplex p = L.mapOpenSimplex (K.mapOpenSimplex p) := by
  ext k; simp [MarkovCongruence.comp, mul_assoc]

@[simp]
theorem MarkovCongruence.mapTangent_comp {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ] (L : MarkovCongruence κ μ) (K : MarkovCongruence ι κ)
    (u : simplexTangent ι) :
    (L.comp K).mapTangent u = L.mapTangent (K.mapTangent u) := by
  ext k; simp [MarkovCongruence.comp, mul_assoc]

/-- Congruent Markov embedding induced by a bijection `e : κ ≃ ι`. -/
def MarkovCongruence.ofEquiv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (e : κ ≃ ι) :
    MarkovCongruence ι κ where
  proj := e
  proj_surjective := e.surjective
  weight _ := 1
  weight_pos _ := zero_lt_one
  fiber_sum i := by
    have hset : Finset.univ.filter (fun j : κ ↦ e j = i) = {e.symm i} := by
      ext j; simp [← e.eq_symm_apply]
    rw [hset, Finset.sum_singleton]

theorem MarkovCongruence.mapOpenSimplex_ofEquiv_weights {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (e : κ ≃ ι) (p : OpenProbSimplex ι) (j : κ) :
    ((MarkovCongruence.ofEquiv e).mapOpenSimplex p).toProbSimplex.weights j =
      p.toProbSimplex.weights (e j) := by
  simp [MarkovCongruence.ofEquiv]

theorem MarkovCongruence.mapTangent_ofEquiv_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (e : κ ≃ ι) (u : simplexTangent ι) (j : κ) :
    ((MarkovCongruence.ofEquiv e).mapTangent u).val j = u.val (e j) := by
  simp [MarkovCongruence.ofEquiv]

@[simp]
theorem MarkovCongruence.mapOpenSimplex_ofEquiv_uniform {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) :
    (MarkovCongruence.ofEquiv σ).mapOpenSimplex (uniformOpenProbSimplex n) =
      uniformOpenProbSimplex n := by
  ext i
  rw [MarkovCongruence.mapOpenSimplex_weights, uniformOpenProbSimplex_weights,
    uniformOpenProbSimplex_weights]
  simp [MarkovCongruence.ofEquiv]

/-- Equivalence of `OpenProbSimplex ι` and `OpenProbSimplex κ` induced by `e : ι ≃ κ`. -/
def equivOpenSimplex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    OpenProbSimplex ι ≃ OpenProbSimplex κ where
  toFun p := OpenProbSimplex.ofFun (fun j ↦ p.toProbSimplex.weights (e.symm j))
    (fun j ↦ openProbSimplex_pos p (e.symm j))
    (by rw [Equiv.sum_comp e.symm (fun i ↦ p.toProbSimplex.weights i), openProbSimplex_sum_weights])
  invFun q := OpenProbSimplex.ofFun (fun i ↦ q.toProbSimplex.weights (e i))
    (fun i ↦ openProbSimplex_pos q (e i))
    (by rw [Equiv.sum_comp e (fun j ↦ q.toProbSimplex.weights j), openProbSimplex_sum_weights])
  left_inv p := OpenProbSimplex.ext fun i ↦ by simp
  right_inv q := OpenProbSimplex.ext fun j ↦ by simp

@[simp, grind =]
theorem equivOpenSimplex_weights {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (p : OpenProbSimplex ι) (j : κ) :
    (equivOpenSimplex e p).toProbSimplex.weights j = p.toProbSimplex.weights (e.symm j) := by
  simp [equivOpenSimplex]

/-- Linear equivalence of `simplexTangent ι` and `simplexTangent κ` induced by `e : ι ≃ κ`. -/
def equivTangent {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    simplexTangent ι ≃ₗ[ℝ] simplexTangent κ where
  toFun u := ⟨fun j ↦ u.val (e.symm j), by
    rw [mem_simplexTangent_sum_iff, Equiv.sum_comp e.symm (fun i ↦ u.val i)]
    exact mem_simplexTangent_sum_iff.mp u.property⟩
  map_add' u v := by ext j; rfl
  map_smul' c u := by ext j; rfl
  invFun v := ⟨fun i ↦ v.val (e i), by
    rw [mem_simplexTangent_sum_iff, Equiv.sum_comp e (fun j ↦ v.val j)]
    exact mem_simplexTangent_sum_iff.mp v.property⟩
  left_inv u := by ext i; simp
  right_inv v := by ext j; simp

@[simp, grind =]
theorem equivTangent_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (u : simplexTangent ι) (j : κ) : (equivTangent e u).val j = u.val (e.symm j) := by rfl

/-- Transport a `MarkovCongruence ι κ` along equivalences `e₁ : ι ≃ ι'` and `e₂ : κ ≃ κ'`. -/
def MarkovCongruence.congr {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq ι'] (K : MarkovCongruence ι κ) (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') :
    MarkovCongruence ι' κ' where
  proj := e₁ ∘ K.proj ∘ e₂.symm
  proj_surjective := e₁.surjective.comp (K.proj_surjective.comp e₂.symm.surjective)
  weight := K.weight ∘ e₂.symm
  weight_pos k := K.weight_pos (e₂.symm k)
  fiber_sum i' := by
    have hbij :
        (∑ k ∈ Finset.univ.filter (fun k ↦ (e₁ ∘ K.proj ∘ e₂.symm) k = i'),
          (K.weight ∘ e₂.symm) k) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ K.proj j = e₁.symm i'), K.weight j := by
      refine Finset.sum_bij (fun k _ ↦ e₂.symm k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and] at hk ⊢
        exact e₁.eq_symm_apply.mpr hk
      · intro k₁ _ k₂ _ hk; exact e₂.symm.injective hk
      · intro j hj
        refine ⟨e₂ j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply,
          Equiv.symm_apply_apply, true_and] at hj ⊢
        exact e₁.eq_symm_apply.mp hj
    rw [hbij, K.fiber_sum (e₁.symm i')]

theorem MarkovCongruence.congr_mapOpenSimplex {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] [DecidableEq ι] [DecidableEq ι'] (K : MarkovCongruence ι κ)
    (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') (p : OpenProbSimplex ι) :
    (K.congr e₁ e₂).mapOpenSimplex (equivOpenSimplex e₁ p) =
      equivOpenSimplex e₂ (K.mapOpenSimplex p) := by
  ext k'; simp [MarkovCongruence.congr]

theorem MarkovCongruence.congr_mapTangent {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] [DecidableEq ι] [DecidableEq ι'] (K : MarkovCongruence ι κ)
    (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') (u : simplexTangent ι) :
    (K.congr e₁ e₂).mapTangent (equivTangent e₁ u) = equivTangent e₂ (K.mapTangent u) := by
  ext k'; simp [MarkovCongruence.congr]

/-- Uniform $r$-fold refinement `MarkovCongruence ι (ι × Fin r)` splitting each state equally into
$r \ge 1$ copies. -/
def MarkovCongruence.uniformRefine (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) [NeZero r] :
    MarkovCongruence ι (ι × Fin r) where
  proj := Prod.fst
  proj_surjective i := ⟨(i, 0), rfl⟩
  weight _ := (r : ℝ)⁻¹
  weight_pos _ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos r))
  fiber_sum i := by
    refine (Finset.sum_bij (s := Finset.univ) (fun (b : Fin r) _ ↦ (i, b)) ?_ ?_ ?_
      (fun _ _ ↦ rfl)).symm.trans ?_
    · intro b _; simp
    · intro b₁ _ b₂ _ hb; exact (Prod.ext_iff.mp hb).2
    · intro ⟨i', b⟩ hj
      have hi' : i' = i := (Finset.mem_filter.mp hj).2
      exact ⟨b, Finset.mem_univ _, by subst hi'; rfl⟩
    · simp [NeZero.ne r]

/-- Uniform splitting `Fin 2 → Fin (2 * n)` via `Fin 2 × Fin n ≃ Fin (2 * n)`. -/
def MarkovCongruence.uniformProdLeft (n : ℕ) [NeZero n] :
    MarkovCongruence (Fin 2) (Fin (2 * n)) where
  proj j := (finProdFinEquiv.symm j).1
  proj_surjective a := ⟨finProdFinEquiv (a, 0), by simp⟩
  weight _ := (n : ℝ)⁻¹
  weight_pos _ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  fiber_sum a := by
    refine (Finset.sum_bij (s := Finset.univ) (fun (b : Fin n) _ ↦ finProdFinEquiv (a, b))
      ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm.trans ?_
    · intro b _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    · intro b₁ _ b₂ _ hb; exact (Prod.ext_iff.mp (finProdFinEquiv.injective hb)).2
    · intro j hj
      refine ⟨(finProdFinEquiv.symm j).2, Finset.mem_univ _, ?_⟩
      have h1 : (finProdFinEquiv.symm j).1 = a := (Finset.mem_filter.mp hj).2
      rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply]
    · simp [NeZero.ne n]

/-- Uniform $2$-fold splitting `Fin n → Fin (2 * n)` via `Fin 2 × Fin n ≃ Fin (2 * n)`. -/
def MarkovCongruence.uniformProdRight (n : ℕ) :
    MarkovCongruence (Fin n) (Fin (2 * n)) where
  proj j := (finProdFinEquiv.symm j).2
  proj_surjective b := ⟨finProdFinEquiv (0, b), by simp⟩
  weight _ := (2 : ℝ)⁻¹
  weight_pos _ := by norm_num
  fiber_sum b := by
    refine (Finset.sum_bij (s := Finset.univ) (fun (a : Fin 2) _ ↦ finProdFinEquiv (a, b))
      ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm.trans ?_
    · intro a _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    · intro a₁ _ a₂ _ ha; exact (Prod.ext_iff.mp (finProdFinEquiv.injective ha)).1
    · intro j hj
      refine ⟨(finProdFinEquiv.symm j).1, Finset.mem_univ _, ?_⟩
      have h2 : (finProdFinEquiv.symm j).2 = b := (Finset.mem_filter.mp hj).2
      rw [← h2, Prod.mk.eta, Equiv.apply_symm_apply]
    · norm_num

@[simp]
theorem MarkovCongruence.mapOpenSimplex_uniformProdLeft (n : ℕ) [NeZero n] :
    (MarkovCongruence.uniformProdLeft n).mapOpenSimplex (uniformOpenProbSimplex 2) =
      uniformOpenProbSimplex (2 * n) := by
  ext j
  simp only [mapOpenSimplex_weights, uniformOpenProbSimplex_weights, Nat.cast_mul,
    Nat.cast_ofNat, mul_inv]
  rfl

@[simp]
theorem MarkovCongruence.mapOpenSimplex_uniformProdRight (n : ℕ) [NeZero n] :
    (MarkovCongruence.uniformProdRight n).mapOpenSimplex (uniformOpenProbSimplex n) =
      uniformOpenProbSimplex (2 * n) := by
  ext j
  simp only [mapOpenSimplex_weights, uniformOpenProbSimplex_weights, Nat.cast_mul,
    Nat.cast_ofNat, mul_inv]
  exact mul_comm _ _

/-- Explicit rational subdivision `MarkovCongruence (Fin m) (Fin N)` mapping a rational distribution
$p_i = r_i / N$ ($r_i > 0$, $\sum r_i = N$) onto the uniform distribution $U_N$. -/
def MarkovCongruence.rationalSubdivision {m N : ℕ} (r : Fin m → ℕ) (hr : ∀ i, 0 < r i)
    (hN : ∑ i, r i = N) : MarkovCongruence (Fin m) (Fin N) :=
  let e : (Σ i : Fin m, Fin (r i)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [hN])
  { proj := fun j ↦ (e.symm j).1
    proj_surjective := fun i ↦ ⟨e ⟨i, ⟨0, hr i⟩⟩, by simp⟩
    weight := fun j ↦ (r (e.symm j).1 : ℝ)⁻¹
    weight_pos := fun j ↦ inv_pos.mpr (Nat.cast_pos.mpr (hr (e.symm j).1))
    fiber_sum := fun i ↦ by
      refine (Finset.sum_bij (s := Finset.univ)
        (f := fun _ : Fin (r i) ↦ (r i : ℝ)⁻¹)
        (fun (a : Fin (r i)) _ ↦ e ⟨i, a⟩) ?_ ?_ ?_ (fun a _ ↦ ?_)).symm.trans ?_
      · intro a _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      · intro a₁ _ a₂ _ ha
        have hsig : (⟨i, a₁⟩ : Σ i' : Fin m, Fin (r i')) = ⟨i, a₂⟩ := e.injective ha
        exact eq_of_heq (Sigma.ext_iff.mp hsig).2
      · intro j hj
        have h1 : (e.symm j).1 = i := (Finset.mem_filter.mp hj).2
        let a : Fin (r i) := Fin.cast (congrArg r h1) (e.symm j).2
        refine ⟨a, Finset.mem_univ _, ?_⟩
        have hsig : (⟨i, a⟩ : Σ i' : Fin m, Fin (r i')) = e.symm j := by
          refine Sigma.ext h1.symm ?_
          change HEq (Fin.cast (congrArg r h1) (e.symm j).2) (e.symm j).2
          cases h1; rfl
        rw [hsig, Equiv.apply_symm_apply]
      · simp only [Equiv.symm_apply_apply]
      · simp [(hr i).ne'] }

theorem MarkovCongruence.mapOpenSimplex_rationalSubdivision {m N : ℕ} [NeZero N]
    (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) (hN : ∑ i, r i = N) (p : OpenProbSimplex (Fin m))
    (hp : ∀ i, p.toProbSimplex.weights i = (r i : ℝ) / (N : ℝ)) :
    (MarkovCongruence.rationalSubdivision r hr hN).mapOpenSimplex p =
      uniformOpenProbSimplex N := by
  ext j
  simp only [mapOpenSimplex_weights, uniformOpenProbSimplex_weights]
  set i := (MarkovCongruence.rationalSubdivision r hr hN).proj j
  have hp_i : p.toProbSimplex.weights i = (r i : ℝ) / (N : ℝ) := hp i
  have hw_j : (MarkovCongruence.rationalSubdivision r hr hN).weight j = (r i : ℝ)⁻¹ := rfl
  rw [hp_i, hw_j]
  have hri : (r i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hr i).ne'
  field_simp [hri]

/-- Fisher–Rao inner product is invariant under every congruent Markov embedding. -/
theorem fisherRaoInner_mapTangent_markovCongruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (K : MarkovCongruence ι κ) (p : OpenProbSimplex ι) (u v : simplexTangent ι) :
    fisherRaoInner (K.mapOpenSimplex p) (K.mapTangent u) (K.mapTangent v) =
      fisherRaoInner p u v := by
  simp only [fisherRaoInner_def, K.mapOpenSimplex_weights, K.mapTangent_apply]
  have hterm : ∀ j : κ,
      (u.val (K.proj j) * K.weight j) * (v.val (K.proj j) * K.weight j) /
        (p.toProbSimplex.weights (K.proj j) * K.weight j) =
      (u.val (K.proj j) * v.val (K.proj j) / p.toProbSimplex.weights (K.proj j)) *
        K.weight j := fun j ↦ by
    have hw : K.weight j ≠ 0 := (K.weight_pos j).ne'
    have hp : p.toProbSimplex.weights (K.proj j) ≠ 0 := openProbSimplex_ne_zero p (K.proj j)
    field_simp [hw, hp]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
    K.sum_comp_mul_weight (fun i ↦ u.val i * v.val i / p.toProbSimplex.weights i)]

/-- Congruent Markov invariance of the Fisher–Rao Riemannian bundle metric. -/
theorem fisherRaoRiemannianMetric_pullback_markovCongruence {k m : ℕ}
    (K : MarkovCongruence (Fin (k + 1)) (Fin (m + 1))) (p : OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace (𝓡 k) p) :
    (fisherRaoRiemannianMetric m).inner (K.mapOpenSimplex p)
        (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p u)
        (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p v) =
      (fisherRaoRiemannianMetric k).inner p u v := by
  rw [fisherRaoRiemannianMetric_inner, fisherRaoRiemannianMetric_inner,
    openSimplexTangentEquiv_mfderiv_mapOpenSimplex,
    openSimplexTangentEquiv_mfderiv_mapOpenSimplex,
    fisherRaoInner_mapTangent_markovCongruence]

/-- Congruent Markov invariance of the base-$2$ Jensen–Shannon Riemannian bundle metric. -/
theorem jsdBase2RiemannianMetric_pullback_markovCongruence {k m : ℕ}
    (K : MarkovCongruence (Fin (k + 1)) (Fin (m + 1))) (p : OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace (𝓡 k) p) :
    (jsdBase2RiemannianMetric m).inner (K.mapOpenSimplex p)
        (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p u)
        (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p v) =
      (jsdBase2RiemannianMetric k).inner p u v := by
  rw [jsdBase2RiemannianMetric_inner, jsdBase2RiemannianMetric_inner,
    fisherRaoRiemannianMetric_pullback_markovCongruence]

end MarkovCongruenceSection

/-! ### Section 2: Statistical Metric Families and Permutation-Invariant Bilinear Forms -/

section MetricFamiliesAndPerm

/-- A family of bilinear forms on the tangent spaces of all finite open probability simplices
`OpenProbSimplex (Fin n)` ($n \ge 1$). -/
abbrev StatisticalMetricFamily : Type :=
  ∀ (n : ℕ) [NeZero n],
    OpenProbSimplex (Fin n) → simplexTangent (Fin n) →ₗ[ℝ] simplexTangent (Fin n) →ₗ[ℝ] ℝ

/-- Invariance of a `StatisticalMetricFamily` under all congruent Markov embeddings. -/
def IsCongruentMarkovInvariant (g : StatisticalMetricFamily) : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (K : MarkovCongruence (Fin m) (Fin n))
    (p : OpenProbSimplex (Fin m)) (u v : simplexTangent (Fin m)),
    g n (K.mapOpenSimplex p) (K.mapTangent u) (K.mapTangent v) = g m p u v

/-- Symmetry and strict positive definiteness on every finite open probability simplex. -/
def IsSymmetricPosDefMetricFamily (g : StatisticalMetricFamily) : Prop :=
  (∀ (n : ℕ) [NeZero n] (p : OpenProbSimplex (Fin n)) (u v : simplexTangent (Fin n)),
    g n p u v = g n p v u) ∧
  (∀ (n : ℕ) [NeZero n] (p : OpenProbSimplex (Fin n)) {u : simplexTangent (Fin n)},
    u ≠ 0 → 0 < g n p u u)

/-- Pointwise continuity in `p : OpenProbSimplex (Fin n)` for fixed tangent vectors `u, v`. -/
def IsContinuousMetricFamily (g : StatisticalMetricFamily) : Prop :=
  ∀ (n : ℕ) [NeZero n] (u v : simplexTangent (Fin n)),
    Continuous (fun p : OpenProbSimplex (Fin n) ↦ g n p u v)

/-- The canonical Fisher–Rao `StatisticalMetricFamily`. -/
def fisherRaoMetricFamily : StatisticalMetricFamily :=
  fun _ _ p ↦ fisherRaoBilin p

@[simp, grind =]
theorem fisherRaoMetricFamily_apply (n : ℕ) [NeZero n] (p : OpenProbSimplex (Fin n))
    (u v : simplexTangent (Fin n)) :
    fisherRaoMetricFamily n p u v = fisherRaoInner p u v := by
  simp [fisherRaoMetricFamily]

theorem fisherRao_isCongruentMarkovInvariant :
    IsCongruentMarkovInvariant fisherRaoMetricFamily := fun _ _ _ _ K p u v ↦ by
  simp [fisherRaoMetricFamily_apply, fisherRaoInner_mapTangent_markovCongruence]

theorem fisherRao_isSymmetricPosDefMetricFamily :
    IsSymmetricPosDefMetricFamily fisherRaoMetricFamily :=
  ⟨fun _ _ p u v ↦ by simp [fisherRaoMetricFamily_apply, fisherRaoInner_comm],
   fun _ _ p _ hu ↦ by simp [fisherRaoMetricFamily_apply, fisherRaoInner_pos_of_ne_zero p hu]⟩

theorem fisherRao_isContinuousMetricFamily :
    IsContinuousMetricFamily fisherRaoMetricFamily := by
  intro n _ u v
  simp only [fisherRaoMetricFamily_apply, fisherRaoInner_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hw : Continuous (fun p : OpenProbSimplex (Fin n) ↦ p.toProbSimplex.weights i) :=
    (Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_toProbSimplex
  exact continuous_const.div hw (fun p ↦ openProbSimplex_ne_zero p i)

/-- Pairwise difference vector $e_i - e_j \in T_0 \Delta_n$. -/
def diffVec {n : ℕ} (i j : Fin n) : simplexTangent (Fin n) :=
  ⟨fun k ↦ (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0), by
    simp [Finset.sum_sub_distrib]⟩

@[simp, grind =]
theorem diffVec_apply {n : ℕ} (i j k : Fin n) :
    (diffVec i j).val k = (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0) := by rfl

private lemma diffVec_sub_diffVec {n : ℕ} (i j k : Fin n) :
    diffVec i k - diffVec j k = diffVec i j := by
  ext m; simp only [Submodule.coe_sub, Pi.sub_apply, diffVec_apply]; ring

private lemma tangentBasisVec_eq_diffVec (n : ℕ) [NeZero n] (a : Fin (n - 1)) :
    tangentBasisVec n a = diffVec (coordFin a) (lastFin n) := by
  ext i
  simp only [tangentBasisVec_apply, diffVec_apply]
  have h1 : (i = coordFin a) ↔ i.val = a.val := Fin.ext_iff
  have h2 : (i = lastFin n) ↔ i.val = n - 1 := Fin.ext_iff
  simp [h1, h2]

private lemma sum_diffVec_mul_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∑ m : Fin n, (diffVec i j).val m * (diffVec i j).val m = 2 := by
  have hterm : ∀ m : Fin n, (diffVec i j).val m * (diffVec i j).val m =
      (if m = i then (1 : ℝ) else 0) + (if m = j then 1 else 0) := fun m ↦ by
    by_cases hmi : m = i <;> by_cases hmj : m = j
    · exact False.elim (hij (hmi.symm.trans hmj))
    · simp [hmi, hij]
    · simp [hmj, hij.symm]
    · simp [hmi, hmj]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib]
  simp; norm_num

private lemma sum_diffVec_mul_distinct {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    ∑ m : Fin n, (diffVec i k).val m * (diffVec j k).val m = 1 := by
  have hterm : ∀ m : Fin n, (diffVec i k).val m * (diffVec j k).val m =
      if m = k then (1 : ℝ) else 0 := fun m ↦ by
    by_cases hmi : m = i <;> by_cases hmj : m = j <;> by_cases hmk : m = k
    · exact False.elim (hik (hmi.symm.trans hmk))
    · exact False.elim (hij (hmi.symm.trans hmj))
    · exact False.elim (hik (hmi.symm.trans hmk))
    · simp [hmi, hij, hik]
    · exact False.elim (hjk (hmj.symm.trans hmk))
    · simp [hmj, hij.symm, hjk]
    · simp [hmk, hik.symm, hjk.symm]
    · simp [hmi, hmj, hmk]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
  simp

private lemma mapTangent_swap_diffVec {n : ℕ} (a b i j : Fin n) :
    (MarkovCongruence.ofEquiv (Equiv.swap a b)).mapTangent (diffVec i j) =
      diffVec (Equiv.swap a b i) (Equiv.swap a b j) := by
  ext m
  simp only [MarkovCongruence.mapTangent_ofEquiv_apply, diffVec_apply]
  have h1 : (Equiv.swap a b m = i) ↔ m = Equiv.swap a b i := by
    rw [← (Equiv.swap a b).eq_symm_apply, Equiv.symm_swap]
  have h2 : (Equiv.swap a b m = j) ↔ m = Equiv.swap a b j := by
    rw [← (Equiv.swap a b).eq_symm_apply, Equiv.symm_swap]
  simp only [h1, h2]

/-- Any symmetric $S_n$-invariant bilinear form on `simplexTangent (Fin n)` ($n \ge 2$) is a
scalar multiple of the standard Euclidean inner product $\sum_i u_i v_i$. -/
theorem eq_smul_sum_mul_of_perm_invariant {n : ℕ} (hn : 2 ≤ n)
    (B : simplexTangent (Fin n) →ₗ[ℝ] simplexTangent (Fin n) →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u)
    (hPerm : ∀ (σ : Equiv.Perm (Fin n)) (u v : simplexTangent (Fin n)),
      B ((MarkovCongruence.ofEquiv σ).mapTangent u)
        ((MarkovCongruence.ofEquiv σ).mapTangent v) = B u v) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let A : ℝ := B (diffVec i₀ i₁) (diffVec i₀ i₁) / 2
    ∀ u v : simplexTangent (Fin n), B u v = A * ∑ i : Fin n, u.val i * v.val i := by
  intro i₀ i₁ A
  have hi01 : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  have hdiag : ∀ i j : Fin n, i ≠ j → B (diffVec i j) (diffVec i j) = 2 * A := by
    intro i j hij
    have hstep1 : B (diffVec i j) (diffVec i j) =
        B (diffVec i₀ (Equiv.swap i i₀ j)) (diffVec i₀ (Equiv.swap i i₀ j)) := by
      have h1 := hPerm (Equiv.swap i i₀) (diffVec i j) (diffVec i j)
      rw [mapTangent_swap_diffVec, Equiv.swap_apply_left] at h1
      exact h1.symm
    set j' := Equiv.swap i i₀ j
    have hj'0 : j' ≠ i₀ := by
      intro h
      have h2 := congrArg (Equiv.swap i i₀) h
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h2
      exact hij h2.symm
    have hstep2 : B (diffVec i₀ j') (diffVec i₀ j') = B (diffVec i₀ i₁) (diffVec i₀ i₁) := by
      have h2 := hPerm (Equiv.swap j' i₁) (diffVec i₀ j') (diffVec i₀ j')
      rw [mapTangent_swap_diffVec, Equiv.swap_apply_of_ne_of_ne hj'0.symm hi01,
        Equiv.swap_apply_left] at h2
      exact h2.symm
    rw [hstep1, hstep2]
    dsimp [A]; ring
  have hoff : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → B (diffVec i k) (diffVec j k) = A := by
    intro i j k hij hik hjk
    have hsub : diffVec i j = diffVec i k - diffVec j k := (diffVec_sub_diffVec i j k).symm
    have h2A : B (diffVec i j) (diffVec i j) = 2 * A := hdiag i j hij
    rw [hsub] at h2A
    simp only [map_sub, LinearMap.sub_apply, hdiag i k hik, hdiag j k hjk,
      hSymm (diffVec j k) (diffVec i k)] at h2A
    linarith
  have hbasis : ∀ a b : Fin (n - 1),
      B (tangentBasis n a) (tangentBasis n b) =
        A * ∑ i : Fin n, (tangentBasis n a).val i * (tangentBasis n b).val i := by
    intro a b
    have : NeZero n := ⟨by omega⟩
    rw [tangentBasis_apply, tangentBasis_apply, tangentBasisVec_eq_diffVec,
      tangentBasisVec_eq_diffVec]
    have ha_ne : coordFin a ≠ lastFin n := by
      intro h; have ha := a.isLt; have hv : a.val = n - 1 := congrArg Fin.val h; omega
    have hb_ne : coordFin b ≠ lastFin n := by
      intro h; have hb := b.isLt; have hv : b.val = n - 1 := congrArg Fin.val h; omega
    by_cases hab : a = b
    · subst hab
      rw [hdiag _ _ ha_ne, sum_diffVec_mul_self ha_ne]; ring
    · have hcab : coordFin a ≠ coordFin b := by
        intro h; have hv := congrArg Fin.val h; exact hab (Fin.ext hv)
      rw [hoff _ _ _ hcab ha_ne hb_ne, sum_diffVec_mul_distinct hcab ha_ne hb_ne, mul_one]
  let E : simplexTangent (Fin n) →ₗ[ℝ] simplexTangent (Fin n) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ A * ∑ i : Fin n, u.val i * v.val i)
      (fun u₁ u₂ v ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, add_mul, sum_add_distrib, mul_add])
      (fun c u v ↦ by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring)
      (fun u v₁ v₂ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, sum_add_distrib, mul_add])
      (fun c u v ↦ by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hsum : (∑ i : Fin n, u.val i * (c * v.val i)) =
            c * ∑ i : Fin n, u.val i * v.val i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; ring)
  have hE : B = E := (tangentBasis n).ext fun a ↦ (tangentBasis n).ext fun b ↦ hbasis a b
  intro u v
  exact congrFun (congrArg DFunLike.coe (congrArg (fun M ↦ M u) hE)) v

end MetricFamiliesAndPerm

/-! ### Section 3: Uniform Refinement, Rational Subdivision, and Chentsov's Uniqueness Theorem -/

section ChentsovProof

private lemma sum_tangentBasisVec_fin2_sq :
    ∑ i : Fin 2, (tangentBasisVec 2 0).val i * (tangentBasisVec 2 0).val i = 2 := by
  simp [Fin.sum_univ_two, tangentBasisVec_apply]; norm_num

private lemma uniform_scaling_of_markovInvariant (g : StatisticalMetricFamily)
    (hInv : IsCongruentMarkovInvariant g) (hSymm : IsSymmetricPosDefMetricFamily g) :
    let c : ℝ := g 2 (uniformOpenProbSimplex 2) (tangentBasisVec 2 0) (tangentBasisVec 2 0) / 4
    ∀ (n : ℕ) [NeZero n] (u v : simplexTangent (Fin n)),
      g n (uniformOpenProbSimplex n) u v = c * fisherRaoInner (uniformOpenProbSimplex n) u v := by
  intro c n hn u v
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hn_eq : n = 1 := by have := NeZero.pos n; omega
    subst hn_eq
    have hu0 : u = 0 := by
      ext i; fin_cases i
      have h := mem_simplexTangent_sum_iff.mp u.property
      simpa using h
    subst hu0
    simp [fisherRaoInner_def]
  · have hperm : ∀ (m : ℕ) [NeZero m] (σ : Equiv.Perm (Fin m)) (x y : simplexTangent (Fin m)),
        g m (uniformOpenProbSimplex m) ((MarkovCongruence.ofEquiv σ).mapTangent x)
          ((MarkovCongruence.ofEquiv σ).mapTangent y) =
          g m (uniformOpenProbSimplex m) x y := fun m hm σ x y ↦ by
      have hinv := hInv m m (MarkovCongruence.ofEquiv σ) (uniformOpenProbSimplex m) x y
      rwa [MarkovCongruence.mapOpenSimplex_ofEquiv_uniform] at hinv
    have hA_fn : ∀ (m : ℕ) [NeZero m] (hm : 2 ≤ m),
        let i₀ : Fin m := ⟨0, by omega⟩
        let i₁ : Fin m := ⟨1, by omega⟩
        let A : ℝ := g m (uniformOpenProbSimplex m) (diffVec i₀ i₁) (diffVec i₀ i₁) / 2
        ∀ x y : simplexTangent (Fin m),
          g m (uniformOpenProbSimplex m) x y = A * ∑ i : Fin m, x.val i * y.val i :=
      fun m _ hm ↦ eq_smul_sum_mul_of_perm_invariant hm (g m (uniformOpenProbSimplex m))
        (hSymm.1 m _) (hperm m)
    have hn2_mul : 2 ≤ 2 * n := by omega
    have h0_2n : 0 < 2 * n := by omega
    have h1_2n : 1 < 2 * n := by omega
    have h0_n : 0 < n := by omega
    have h1_n : 1 < n := by omega
    set A2n := g (2 * n) (uniformOpenProbSimplex (2 * n)) (diffVec ⟨0, h0_2n⟩ ⟨1, h1_2n⟩)
      (diffVec ⟨0, h0_2n⟩ ⟨1, h1_2n⟩) / 2
    have h2n_eq : ∀ x y : simplexTangent (Fin (2 * n)),
        g (2 * n) (uniformOpenProbSimplex (2 * n)) x y =
          A2n * ∑ j : Fin (2 * n), x.val j * y.val j := hA_fn (2 * n) hn2_mul
    set An := g n (uniformOpenProbSimplex n) (diffVec ⟨0, h0_n⟩ ⟨1, h1_n⟩)
      (diffVec ⟨0, h0_n⟩ ⟨1, h1_n⟩) / 2
    have hn_eq : ∀ x y : simplexTangent (Fin n),
        g n (uniformOpenProbSimplex n) x y = An * ∑ i : Fin n, x.val i * y.val i := hA_fn n hn2
    have hK1 := hInv 2 (2 * n) (MarkovCongruence.uniformProdLeft n) (uniformOpenProbSimplex 2)
      (tangentBasisVec 2 0) (tangentBasisVec 2 0)
    rw [MarkovCongruence.mapOpenSimplex_uniformProdLeft, h2n_eq] at hK1
    have hsum1 :
        ∑ j : Fin (2 * n), ((MarkovCongruence.uniformProdLeft n).mapTangent
          (tangentBasisVec 2 0)).val j * ((MarkovCongruence.uniformProdLeft n).mapTangent
          (tangentBasisVec 2 0)).val j = 2 / (n : ℝ) := by
      rw [← finProdFinEquiv.sum_comp]
      have hterm : ∀ p : Fin 2 × Fin n,
          ((MarkovCongruence.uniformProdLeft n).mapTangent (tangentBasisVec 2 0)).val
            (finProdFinEquiv p) *
          ((MarkovCongruence.uniformProdLeft n).mapTangent (tangentBasisVec 2 0)).val
            (finProdFinEquiv p) =
            (n : ℝ)⁻¹ ^ 2 * ((tangentBasisVec 2 0).val p.1 * (tangentBasisVec 2 0).val p.1) := by
        intro p
        simp only [MarkovCongruence.mapTangent_apply, MarkovCongruence.uniformProdLeft,
          Equiv.symm_apply_apply]
        ring
      rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Fintype.sum_prod_type]
      have hinner : ∀ a : Fin 2, (∑ _ : Fin n,
          (n : ℝ)⁻¹ ^ 2 * ((tangentBasisVec 2 0).val a * (tangentBasisVec 2 0).val a)) =
          (n : ℝ)⁻¹ * ((tangentBasisVec 2 0).val a * (tangentBasisVec 2 0).val a) := fun a ↦ by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        field_simp [hn_pos]
      rw [Finset.sum_congr rfl fun a _ ↦ hinner a, ← Finset.mul_sum, sum_tangentBasisVec_fin2_sq]
      ring
    rw [hsum1] at hK1
    have hA2n_val : A2n = 2 * c * (n : ℝ) := by
      have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have h4c : g 2 (uniformOpenProbSimplex 2) (tangentBasisVec 2 0) (tangentBasisVec 2 0) =
          4 * c := by
        dsimp [c]; ring
      rw [h4c] at hK1
      field_simp [hn_pos] at hK1 ⊢
      linarith
    let w : simplexTangent (Fin n) := diffVec ⟨0, h0_n⟩ ⟨1, h1_n⟩
    have hw_sq : ∑ i : Fin n, w.val i * w.val i = 2 :=
      sum_diffVec_mul_self (by intro h; have hv := congrArg Fin.val h; simp at hv)
    have hK2 := hInv n (2 * n) (MarkovCongruence.uniformProdRight n) (uniformOpenProbSimplex n) w w
    rw [MarkovCongruence.mapOpenSimplex_uniformProdRight, h2n_eq, hn_eq, hw_sq] at hK2
    have hsum2 :
        ∑ j : Fin (2 * n), ((MarkovCongruence.uniformProdRight n).mapTangent w).val j *
          ((MarkovCongruence.uniformProdRight n).mapTangent w).val j = 1 := by
      rw [← finProdFinEquiv.sum_comp]
      have hterm : ∀ p : Fin 2 × Fin n,
          ((MarkovCongruence.uniformProdRight n).mapTangent w).val (finProdFinEquiv p) *
            ((MarkovCongruence.uniformProdRight n).mapTangent w).val (finProdFinEquiv p) =
            ((2 : ℝ)⁻¹ ^ 2) * (w.val p.2 * w.val p.2) := fun p ↦ by
        simp only [MarkovCongruence.mapTangent_apply, MarkovCongruence.uniformProdRight,
          Equiv.symm_apply_apply]
        ring
      rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
        nsmul_eq_mul]
      rw [← Finset.mul_sum, hw_sq]
      norm_num
    rw [hsum2, mul_one, hA2n_val] at hK2
    have hAn_val : An = c * (n : ℝ) := by linarith
    rw [hn_eq, hAn_val, fisherRaoInner_def]
    simp only [uniformOpenProbSimplex_weights, div_inv_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Density of strictly positive rational distributions in `OpenProbSimplex (Fin n)`: every
$p \in \Delta_n^\circ$ is the limit of a sequence $q_M \in \Delta_n^\circ$ with rational weights
$q_{M,i} = r_{M,i} / N_M$. -/
theorem dense_rational_openProbSimplex {n : ℕ} [NeZero n] (p : OpenProbSimplex (Fin n)) :
    ∃ (r : ℕ → Fin n → ℕ) (N : ℕ → ℕ) (q : ℕ → OpenProbSimplex (Fin n)),
      (∀ M i, 0 < r M i) ∧
      (∀ M, ∑ i, r M i = N M) ∧
      (∀ M i, (q M).toProbSimplex.weights i = (r M i : ℝ) / (N M : ℝ)) ∧
      Tendsto q atTop (𝓝 p) := by
  let r : ℕ → Fin n → ℕ := fun M i ↦ ⌊(M : ℝ) * p.toProbSimplex.weights i⌋₊ + 1
  let N : ℕ → ℕ := fun M ↦ ∑ i : Fin n, r M i
  have hr_pos : ∀ M i, 0 < r M i := fun M i ↦ Nat.succ_pos _
  have hN_pos : ∀ M, 0 < N M := fun M ↦ by
    have : 0 < r M 0 := hr_pos M 0
    exact lt_of_lt_of_le this (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (r M i)) (mem_univ 0))
  let q : ℕ → OpenProbSimplex (Fin n) := fun M ↦
    OpenProbSimplex.ofFun (fun i ↦ (r M i : ℝ) / (N M : ℝ))
      (fun i ↦ div_pos (Nat.cast_pos.mpr (hr_pos M i)) (Nat.cast_pos.mpr (hN_pos M)))
      (by
        rw [← Finset.sum_div]
        have hN_sum : (∑ i : Fin n, (r M i : ℝ)) = (N M : ℝ) := by simp [N]
        rw [hN_sum, div_self (Nat.cast_ne_zero.mpr (hN_pos M).ne')])
  refine ⟨r, N, q, hr_pos, fun _ ↦ rfl, fun M i ↦ by simp [q], ?_⟩
  have hemb : Topology.IsEmbedding
      (fun s : OpenProbSimplex (Fin n) ↦ (s.toProbSimplex.weights : Fin n → ℝ)) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).comp
      isEmbedding_toProbSimplex
  rw [hemb.tendsto_nhds_iff, tendsto_pi_nhds]
  have hcoord : ∀ i : Fin n,
      Tendsto (fun M : ℕ ↦ (r M i : ℝ) / (M : ℝ)) atTop
        (𝓝 (p.toProbSimplex.weights i)) := fun i ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hlt : (M : ℝ) * p.toProbSimplex.weights i < (r M i : ℝ) := by
        simpa [r, Nat.cast_add, Nat.cast_one] using
          Nat.lt_floor_add_one ((M : ℝ) * p.toProbSimplex.weights i)
      exact ((lt_div_iff₀ hM_pos).mpr (by simpa [mul_comm] using hlt)).le
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hle : (r M i : ℝ) ≤ (M : ℝ) * p.toProbSimplex.weights i + 1 := by
        have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (openProbSimplex_nonneg p i))
        simp only [r, Nat.cast_add, Nat.cast_one]
        linarith
      rw [div_le_iff₀ hM_pos]
      calc (r M i : ℝ) ≤ (M : ℝ) * p.toProbSimplex.weights i + 1 := hle
        _ = (p.toProbSimplex.weights i + (M : ℝ)⁻¹) * (M : ℝ) := by
          rw [add_mul, inv_mul_cancel₀ hM_pos.ne']; ring
  have hden : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
    have heq : (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) = fun M ↦ ∑ i : Fin n, (r M i : ℝ) / (M : ℝ) := by
      ext M; simp [N, Finset.sum_div]
    rw [heq, ← openProbSimplex_sum_weights p]
    exact tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i
  intro i
  have hdiv := (hcoord i).div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
  have hM_pos : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  simp only [Function.comp_apply, Pi.div_apply]
  have hq_w : (q M).toProbSimplex.weights i = (r M i : ℝ) / (N M : ℝ) :=
    OpenProbSimplex.ofFun_weights _ _ _ i
  rw [hq_w]
  field_simp [hM_pos]

/-- **Chentsov's uniqueness theorem**: every symmetric, positive-definite, continuous family of
Riemannian metrics across finite open probability simplices that is invariant under all congruent
Markov embeddings is a unique positive constant multiple of the Fisher–Rao metric. -/
theorem chentsov_uniqueness (g : StatisticalMetricFamily)
    (hInv : IsCongruentMarkovInvariant g) (hSymm : IsSymmetricPosDefMetricFamily g)
    (hCont : IsContinuousMetricFamily g) :
    ∃! c : ℝ, 0 < c ∧
      ∀ (n : ℕ) [NeZero n] (p : OpenProbSimplex (Fin n)) (u v : simplexTangent (Fin n)),
        g n p u v = c * fisherRaoInner p u v := by
  let c : ℝ := g 2 (uniformOpenProbSimplex 2) (tangentBasisVec 2 0) (tangentBasisVec 2 0) / 4
  have hc_pos : 0 < c := by
    have hne : tangentBasisVec 2 0 ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : simplexTangent (Fin 2) ↦ v.val 0) h
      simp [tangentBasisVec_apply] at h0
    exact div_pos (hSymm.2 2 (uniformOpenProbSimplex 2) hne) (by norm_num)
  have hunif := uniform_scaling_of_markovInvariant g hInv hSymm
  have hrat : ∀ (m : ℕ) [NeZero m] (r : Fin m → ℕ) (N : ℕ) [NeZero N] (hr : ∀ i, 0 < r i)
      (hN : ∑ i, r i = N) (p : OpenProbSimplex (Fin m))
      (hp : ∀ i, p.toProbSimplex.weights i = (r i : ℝ) / (N : ℝ)) (u v : simplexTangent (Fin m)),
      g m p u v = c * fisherRaoInner p u v := by
    intro m hm r N hN_nz hr hN p hp u v
    let K := MarkovCongruence.rationalSubdivision r hr hN
    have h1 := hInv m N K p u v
    have hpK : K.mapOpenSimplex p = uniformOpenProbSimplex N :=
      MarkovCongruence.mapOpenSimplex_rationalSubdivision r hr hN p hp
    rw [hpK, hunif N (K.mapTangent u) (K.mapTangent v), ← hpK,
      fisherRaoInner_mapTangent_markovCongruence] at h1
    exact h1.symm
  refine ⟨c, ⟨hc_pos, fun n hn p u v ↦ ?_⟩, fun c' ⟨_, hc'⟩ ↦ ?_⟩
  · obtain ⟨r, N, q, hr_pos, hN_sum, hq_rat, hq_tend⟩ := dense_rational_openProbSimplex p
    have hseq : ∀ M : ℕ, g n (q M) u v = c * fisherRaoInner (q M) u v := fun M ↦ by
      have : NeZero (N M) := ⟨by
        have h0 : 0 < r M 0 := hr_pos M 0
        have hle : r M 0 ≤ N M := by
          rw [← hN_sum M]
          exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (r M i)) (mem_univ 0)
        omega⟩
      exact hrat n (r M) (N M) (hr_pos M) (hN_sum M) (q M) (hq_rat M) u v
    have hL : Tendsto (fun M ↦ g n (q M) u v) atTop (𝓝 (g n p u v)) :=
      ((hCont n u v).tendsto p).comp hq_tend
    have hfr_cont : Continuous (fun s : OpenProbSimplex (Fin n) ↦ fisherRaoInner s u v) := by
      simpa only [fisherRaoMetricFamily_apply] using fisherRao_isContinuousMetricFamily n u v
    have hR : Tendsto (fun M ↦ c * fisherRaoInner (q M) u v) atTop (𝓝 (c * fisherRaoInner p u v)) :=
      ((continuous_const.mul hfr_cont).tendsto p).comp hq_tend
    exact tendsto_nhds_unique (hL.congr fun M ↦ hseq M) hR
  · have h2 := hc' 2 (uniformOpenProbSimplex 2) (tangentBasisVec 2 0) (tangentBasisVec 2 0)
    have hfr : fisherRaoInner (uniformOpenProbSimplex 2) (tangentBasisVec 2 0)
        (tangentBasisVec 2 0) = 4 := by
      simp [fisherRaoInner_def, Fin.sum_univ_two, tangentBasisVec_apply]; norm_num
    rw [hfr] at h2
    dsimp [c]
    linarith

end ChentsovProof

/-! ### Section 4: Riemannian Bundle Uniqueness Corollary and Sharpness Witnesses -/

section BundleCorollaryAndSharpness

private def riemannianInducedFamily
    (g : ∀ k : ℕ, Bundle.ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p)) :
    StatisticalMetricFamily :=
  fun n _ p ↦
    let k := n - 1
    let e : Fin n ≃ Fin (k + 1) := finCongr (Nat.sub_add_cancel (NeZero.pos n)).symm
    let p' : OpenProbSimplex (Fin (k + 1)) := equivOpenSimplex e p
    let T : simplexTangent (Fin n) →ₗ[ℝ] TangentSpace (𝓡 k) p' :=
      (openSimplexTangentEquiv k p').symm.toLinearMap.comp (equivTangent e).toLinearMap
    LinearMap.mk₂ ℝ (fun u v ↦ (g k).inner p' (T u) (T v))
      (fun u₁ u₂ v ↦ by simp only [map_add, add_apply])
      (fun c u v ↦ by simp only [map_smul, smul_apply, smul_eq_mul])
      (fun u v₁ v₂ ↦ by simp only [map_add])
      (fun c u v ↦ by simp only [map_smul, smul_eq_mul])

private lemma riemannianInducedFamily_succ
    (g : ∀ k : ℕ, Bundle.ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p))
    (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) (u v : simplexTangent (Fin (k + 1))) :
    riemannianInducedFamily g (k + 1) p u v =
      (g k).inner p ((openSimplexTangentEquiv k p).symm u)
        ((openSimplexTangentEquiv k p).symm v) := by
  let e : Fin (k + 1) ≃ Fin ((k + 1 - 1) + 1) :=
    finCongr (Nat.sub_add_cancel (NeZero.pos (k + 1))).symm
  have hp : equivOpenSimplex e p = p := OpenProbSimplex.ext fun i ↦ by simp [e]
  have hu : equivTangent e u = u := simplexTangent.ext fun i ↦ by simp [e]
  have hv : equivTangent e v = v := simplexTangent.ext fun i ↦ by simp [e]
  have hdep : ∀ (q : OpenProbSimplex (Fin (k + 1))), q = p →
      ∀ (x : simplexTangent (Fin (k + 1))), x = u →
      ∀ (y : simplexTangent (Fin (k + 1))), y = v →
        (g k).inner q ((openSimplexTangentEquiv k q).symm x)
          ((openSimplexTangentEquiv k q).symm y) =
        (g k).inner p ((openSimplexTangentEquiv k p).symm u)
          ((openSimplexTangentEquiv k p).symm v) := by
    rintro q rfl x rfl y rfl; rfl
  dsimp [riemannianInducedFamily]
  exact hdep _ hp _ hu _ hv

private lemma continuous_inner_openSimplexTangentEquiv_symm
    (g : ∀ k : ℕ, Bundle.ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p))
    (k : ℕ) (u v : simplexTangent (Fin (k + 1))) :
    Continuous (fun p : OpenProbSimplex (Fin (k + 1)) ↦
      (g k).inner p ((openSimplexTangentEquiv k p).symm u)
        ((openSimplexTangentEquiv k p).symm v)) := by
  let _ : Bundle.RiemannianBundle
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p) :=
    ⟨(g k).toRiemannianMetric⟩
  let p₀ : OpenProbSimplex (Fin (k + 1)) := uniformOpenProbSimplex (k + 1)
  let ψ : EuclideanSpace ℝ (Fin k) → OpenProbSimplex (Fin (k + 1)) :=
    (chartAt (EuclideanSpace ℝ (Fin k)) p₀).symm
  let U : Set (EuclideanSpace ℝ (Fin k)) := (chartAt (EuclideanSpace ℝ (Fin k)) p₀).target
  have hU_open : IsOpen U := (chartAt (EuclideanSpace ℝ (Fin k)) p₀).open_target
  have hψ : ContMDiffOn (𝓡 k) (𝓡 k) ω ψ U := contMDiffOn_chart_symm
  let ξ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun a : Fin k ↦ u.val (Fin.castSucc a)
  let η : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun a : Fin k ↦ v.val (Fin.castSucc a)
  have hdiffOn : ContDiffOn ℝ ∞
      (fun θ : EuclideanSpace ℝ (Fin k) ↦
        (g k).inner (ψ θ) (mfderiv (𝓡 k) (𝓡 k) ψ θ ξ) (mfderiv (𝓡 k) (𝓡 k) ψ θ η)) U := by
    have hd := hψ.contDiffOn_inner_mfderiv (m := ∞) (n := ω)
      (le_top : (∞ : ℕ∞ω) + 1 ≤ ω) hU_open ξ η
    refine hd.congr fun θ _ ↦ ?_
    exact (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle (g k) (ψ θ) _ _).symm
  have hmemU : ∀ p : OpenProbSimplex (Fin (k + 1)), openSimplexCoordProj k p ∈ U := fun p ↦ by
    have hsrc : (chartAt (EuclideanSpace ℝ (Fin k)) p₀).source = Set.univ := by simp
    have hp_mem : p ∈ (chartAt (EuclideanSpace ℝ (Fin k)) p₀).source := by rw [hsrc]; trivial
    have heq_chart : chartAt (EuclideanSpace ℝ (Fin k)) p₀ p = openSimplexCoordProj k p := rfl
    rw [← heq_chart]
    exact (chartAt (EuclideanSpace ℝ (Fin k)) p₀).map_source hp_mem
  have hψ_proj : ∀ p : OpenProbSimplex (Fin (k + 1)), ψ (openSimplexCoordProj k p) = p := fun p ↦ by
    have hsrc : (chartAt (EuclideanSpace ℝ (Fin k)) p₀).source = Set.univ := by simp
    have hp_mem : p ∈ (chartAt (EuclideanSpace ℝ (Fin k)) p₀).source := by rw [hsrc]; trivial
    exact (chartAt (EuclideanSpace ℝ (Fin k)) p₀).left_inv hp_mem
  have hmf : ∀ (p : OpenProbSimplex (Fin (k + 1))) (w : simplexTangent (Fin (k + 1))),
      mfderiv (𝓡 k) (𝓡 k) ψ (openSimplexCoordProj k p)
          (WithLp.toLp 2 fun a : Fin k ↦ w.val (Fin.castSucc a)) =
        (openSimplexTangentEquiv k p).symm w := by
    intro p w
    let ζ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun a : Fin k ↦ w.val (Fin.castSucc a)
    apply (openSimplexTangentEquiv k p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ext i
    have hcomp_w : ∀ a : Fin k,
        (openSimplexTangentEquiv k p
          (mfderiv (𝓡 k) (𝓡 k) ψ (openSimplexCoordProj k p) ζ)).val (Fin.castSucc a) =
          w.val (Fin.castSucc a) := fun a ↦ by
      have hψ_at : MDifferentiableAt (𝓡 k) (𝓡 k) ψ (openSimplexCoordProj k p) :=
        (hψ.mdifferentiableOn (by simp) (openSimplexCoordProj k p) (hmemU p)).mdifferentiableAt
          (hU_open.mem_nhds (hmemU p))
      have hproj_at : MDifferentiableAt (𝓡 k) (𝓡 k) (openSimplexCoordProj k) p :=
        ((contMDiff_openSimplexCoordProj k (m := 1)) p).mdifferentiableAt one_ne_zero
      have hid : (openSimplexCoordProj k ∘ ψ) =ᶠ[𝓝 (openSimplexCoordProj k p)] _root_.id := by
        filter_upwards [hU_open.mem_nhds (hmemU p)] with θ hθ
        exact (chartAt (EuclideanSpace ℝ (Fin k)) p₀).right_inv hθ
      have hmvf_id :
          mvfderiv (𝓡 k) (openSimplexCoordProj k ∘ ψ) (openSimplexCoordProj k p) ζ = ζ := by
        rw [mvfderiv_eq_fderiv]
        change fderiv ℝ (openSimplexCoordProj k ∘ ψ) (openSimplexCoordProj k p)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (openSimplexCoordProj k p) ζ) = ζ
        rw [hid.fderiv_eq (𝕜 := ℝ), fderiv_id (𝕜 := ℝ), ContinuousLinearMap.id_apply]
        rfl
      have hψ_eq : ψ (openSimplexCoordProj k p) = p := hψ_proj p
      have hproj_at' : MDifferentiableAt (𝓡 k) (𝓡 k) (openSimplexCoordProj k)
          (ψ (openSimplexCoordProj k p)) := by
        rw [hψ_eq]; exact hproj_at
      have hmvf_proj :
          mvfderiv (𝓡 k) (openSimplexCoordProj k) (ψ (openSimplexCoordProj k p))
            (mfderiv (𝓡 k) (𝓡 k) ψ (openSimplexCoordProj k p) ζ) = ζ := by
        rw [← mvfderiv_comp_apply (openSimplexCoordProj k p) hproj_at' hψ_at ζ]
        exact hmvf_id
      have hcoord_mvf : ∀ (q : OpenProbSimplex (Fin (k + 1))) (_ : q = p)
          (v : TangentSpace (𝓡 k) q),
          (mvfderiv (𝓡 k) (openSimplexCoordProj k) q v) a =
            (openSimplexTangentEquiv k p v).val (Fin.castSucc a) := by
        rintro q rfl v
        let L : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun b : Fin k ↦
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
                (Fin.castSucc b))
        have hL_eq : openSimplexCoordProj k =
            L ∘ fun s : OpenProbSimplex (Fin (k + 1)) ↦
              (s.toProbSimplex.weights : Fin (k + 1) → ℝ) := by
          ext s b; simp [L, openSimplexCoordProj_apply]
        have hw_at : MDifferentiableAt (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ)
            (fun s : OpenProbSimplex (Fin (k + 1)) ↦
              (s.toProbSimplex.weights : Fin (k + 1) → ℝ)) q :=
          (contMDiff_openProbSimplex_weights k q).mdifferentiableAt one_ne_zero
        rw [hL_eq, L.mvfderiv_comp_apply hw_at v, mvfderiv_openProbSimplex_weights_apply]
        simp [L]
      have hcomp_eq := congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z a) hmvf_proj
      rw [hcoord_mvf _ hψ_eq] at hcomp_eq
      exact hcomp_eq
    refine Fin.lastCases ?_ hcomp_w i
    have hsum1 := mem_simplexTangent_sum_iff.mp
      (openSimplexTangentEquiv k p (mfderiv (𝓡 k) (𝓡 k) ψ (openSimplexCoordProj k p) ζ)).property
    have hsum2 := mem_simplexTangent_sum_iff.mp w.property
    rw [Fin.sum_univ_castSucc] at hsum1 hsum2
    have hsub :
        (∑ a : Fin k, (openSimplexTangentEquiv k p
          (mfderiv (𝓡 k) (𝓡 k) ψ (openSimplexCoordProj k p) ζ)).val (Fin.castSucc a)) =
          ∑ a : Fin k, w.val (Fin.castSucc a) :=
      Finset.sum_congr rfl fun a _ ↦ hcomp_w a
    linarith
  have heq_fun :
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦
        (g k).inner p ((openSimplexTangentEquiv k p).symm u)
          ((openSimplexTangentEquiv k p).symm v)) =
        (fun θ : EuclideanSpace ℝ (Fin k) ↦
          (g k).inner (ψ θ) (mfderiv (𝓡 k) (𝓡 k) ψ θ ξ) (mfderiv (𝓡 k) (𝓡 k) ψ θ η)) ∘
          openSimplexCoordProj k := by
    ext p
    dsimp only [Function.comp_apply]
    have hinner_eq : ∀ (q : OpenProbSimplex (Fin (k + 1))) (_ : q = p)
        (x y : TangentSpace (𝓡 k) q),
        x = (openSimplexTangentEquiv k p).symm u →
        y = (openSimplexTangentEquiv k p).symm v →
        (g k).inner p ((openSimplexTangentEquiv k p).symm u)
          ((openSimplexTangentEquiv k p).symm v) =
          (g k).inner q x y := by
      rintro q rfl x y rfl rfl; rfl
    exact hinner_eq (ψ (openSimplexCoordProj k p)) (hψ_proj p)
      (mfderiv (𝓡 k) (𝓡 k) ψ (openSimplexCoordProj k p) ξ)
      (mfderiv (𝓡 k) (𝓡 k) ψ (openSimplexCoordProj k p) η)
      (hmf p u) (hmf p v)
  rw [heq_fun]
  exact hdiffOn.continuousOn.comp_continuous (isOpenEmbedding_openSimplexCoordProj k).continuous
    hmemU

/-- **Chentsov's uniqueness theorem for Riemannian bundle metrics**: any smooth family of
Riemannian metrics `g k` on `OpenProbSimplex (Fin (k + 1))` invariant under the manifold
differentials of all congruent Markov embeddings `K.mapOpenSimplex` is a unique positive scalar
multiple of `fisherRaoRiemannianMetric`. -/
theorem chentsov_uniqueness_riemannianMetric
    (g : ∀ k : ℕ, Bundle.ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p))
    (hInv : ∀ (k m : ℕ) (K : MarkovCongruence (Fin (k + 1)) (Fin (m + 1)))
      (p : OpenProbSimplex (Fin (k + 1))) (u v : TangentSpace (𝓡 k) p),
      (g m).inner (K.mapOpenSimplex p)
          (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p u)
          (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p v) =
        (g k).inner p u v) :
    ∃! c : ℝ, 0 < c ∧
      ∀ (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) (u v : TangentSpace (𝓡 k) p),
        (g k).inner p u v = c * (fisherRaoRiemannianMetric k).inner p u v := by
  let G : StatisticalMetricFamily := riemannianInducedFamily g
  have hG_inv : IsCongruentMarkovInvariant G := by
    intro m n hm hn K p u v
    let km := m - 1
    let kn := n - 1
    let em : Fin m ≃ Fin (km + 1) := finCongr (Nat.sub_add_cancel (NeZero.pos m)).symm
    let en : Fin n ≃ Fin (kn + 1) := finCongr (Nat.sub_add_cancel (NeZero.pos n)).symm
    let K' : MarkovCongruence (Fin (km + 1)) (Fin (kn + 1)) := K.congr em en
    let p' : OpenProbSimplex (Fin (km + 1)) := equivOpenSimplex em p
    let u' : TangentSpace (𝓡 km) p' := (openSimplexTangentEquiv km p').symm (equivTangent em u)
    let v' : TangentSpace (𝓡 km) p' := (openSimplexTangentEquiv km p').symm (equivTangent em v)
    have hstep := hInv km kn K' p' u' v'
    have hK'p : K'.mapOpenSimplex p' = equivOpenSimplex en (K.mapOpenSimplex p) :=
      K.congr_mapOpenSimplex em en p
    have hK'u :
        mfderiv (𝓡 km) (𝓡 kn) K'.mapOpenSimplex p' u' =
          (openSimplexTangentEquiv kn (equivOpenSimplex en (K.mapOpenSimplex p))).symm
            (equivTangent en (K.mapTangent u)) := by
      apply (openSimplexTangentEquiv kn _).injective
      rw [← hK'p, openSimplexTangentEquiv_mfderiv_mapOpenSimplex,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
        K.congr_mapTangent em en u]
    have hK'v :
        mfderiv (𝓡 km) (𝓡 kn) K'.mapOpenSimplex p' v' =
          (openSimplexTangentEquiv kn (equivOpenSimplex en (K.mapOpenSimplex p))).symm
            (equivTangent en (K.mapTangent v)) := by
      apply (openSimplexTangentEquiv kn _).injective
      rw [← hK'p, openSimplexTangentEquiv_mfderiv_mapOpenSimplex,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
        K.congr_mapTangent em en v]
    dsimp [G, riemannianInducedFamily]
    change (g kn).inner (equivOpenSimplex en (K.mapOpenSimplex p))
        ((openSimplexTangentEquiv kn (equivOpenSimplex en (K.mapOpenSimplex p))).symm
          (equivTangent en (K.mapTangent u)))
        ((openSimplexTangentEquiv kn (equivOpenSimplex en (K.mapOpenSimplex p))).symm
          (equivTangent en (K.mapTangent v))) =
      (g km).inner p' u' v'
    rw [← hK'u, ← hK'v, ← hK'p, hstep]
  have hG_symm : IsSymmetricPosDefMetricFamily G := by
    refine ⟨fun n hn p u v ↦ (g (n - 1)).symm _ _ _, fun n hn p u hu ↦ ?_⟩
    dsimp [G, riemannianInducedFamily]
    apply (g (n - 1)).pos _ _
    intro hzero
    apply hu
    have h1 := congrArg (openSimplexTangentEquiv (n - 1) _) hzero
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
    exact (equivTangent _).injective h1
  have hG_cont : IsContinuousMetricFamily G := by
    intro n hn u v
    let k := n - 1
    let e : Fin n ≃ Fin (k + 1) := finCongr (Nat.sub_add_cancel (NeZero.pos n)).symm
    have heqv_cont : Continuous (equivOpenSimplex e) := by
      rw [isEmbedding_toProbSimplex.continuous_iff]
      rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).continuous_iff]
      have hpi : Continuous (fun p : OpenProbSimplex (Fin n) ↦
          fun j : Fin (k + 1) ↦ p.toProbSimplex.weights (e.symm j)) :=
        continuous_pi fun j ↦
          (Convexity.StdSimplex.continuous_weights_apply ℝ (e.symm j)).comp
            continuous_toProbSimplex
      exact hpi.congr fun p ↦ funext fun j ↦ (equivOpenSimplex_weights e p j).symm
    exact (continuous_inner_openSimplexTangentEquiv_symm g k (equivTangent e u)
      (equivTangent e v)).comp heqv_cont
  obtain ⟨c, ⟨hc_pos, hc_eq⟩, hc_uniq⟩ := chentsov_uniqueness G hG_inv hG_symm hG_cont
  refine ⟨c, ⟨hc_pos, fun k p u v ↦ ?_⟩, fun c' ⟨hc'_pos, hc'⟩ ↦ ?_⟩
  · have hsucc := hc_eq (k + 1) p (openSimplexTangentEquiv k p u) (openSimplexTangentEquiv k p v)
    rw [riemannianInducedFamily_succ] at hsucc
    simpa [fisherRaoRiemannianMetric_inner] using hsucc
  · refine hc_uniq c' ⟨hc'_pos, fun n hn p u v ↦ ?_⟩
    dsimp [G, riemannianInducedFamily]
    rw [hc' (n - 1) _ _ _]
    simp only [fisherRaoRiemannianMetric_inner, ContinuousLinearEquiv.apply_symm_apply]
    rw [fisherRaoInner_def, fisherRaoInner_def]
    let e : Fin n ≃ Fin ((n - 1) + 1) := finCongr (Nat.sub_add_cancel (NeZero.pos n)).symm
    have hsum := e.symm.sum_comp (fun i ↦ u.val i * v.val i / p.toProbSimplex.weights i)
    simp only [equivOpenSimplex_weights, equivTangent_apply] at hsum ⊢
    rw [hsum]

/-- Flat Euclidean metric family $\sum_i u_i v_i$ on `OpenProbSimplex (Fin n)`. -/
def euclideanSimplexFamily : StatisticalMetricFamily :=
  fun n _ _ ↦ LinearMap.mk₂ ℝ (fun u v : simplexTangent (Fin n) ↦ ∑ i, u.val i * v.val i)
    (fun u₁ u₂ v ↦ by simp only [Submodule.coe_add, Pi.add_apply, add_mul, sum_add_distrib])
    (fun c u v ↦ by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun u v₁ v₂ ↦ by simp only [Submodule.coe_add, Pi.add_apply, mul_add, sum_add_distrib])
    (fun c u v ↦ by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h : (∑ i : Fin n, u.val i * (c * v.val i)) = c * ∑ i : Fin n, u.val i * v.val i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h])

/-- Sharpness witness: the flat Euclidean metric is symmetric, positive-definite, and continuous,
yet fails congruent Markov invariance (`IsCongruentMarkovInvariant`). -/
theorem not_isCongruentMarkovInvariant_euclideanSimplexFamily :
    IsSymmetricPosDefMetricFamily euclideanSimplexFamily ∧
    IsContinuousMetricFamily euclideanSimplexFamily ∧
    ¬ IsCongruentMarkovInvariant euclideanSimplexFamily := by
  refine ⟨⟨fun n hn p u v ↦ by
      dsimp [euclideanSimplexFamily]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      fun n hn p u hu ↦ ?_⟩, fun n hn u v ↦ continuous_const, fun hInv ↦ ?_⟩
  · dsimp [euclideanSimplexFamily]
    have hnn : 0 ≤ ∑ i : Fin n, u.val i * u.val i :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    refine hnn.lt_of_ne' fun h0 ↦ hu ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _] at h0
    ext i; exact mul_self_eq_zero.mp (h0 i (mem_univ i))
  · have h24 := hInv 2 4 (MarkovCongruence.uniformProdLeft 2) (uniformOpenProbSimplex 2)
      (tangentBasisVec 2 0) (tangentBasisVec 2 0)
    have hL : euclideanSimplexFamily 4
        ((MarkovCongruence.uniformProdLeft 2).mapOpenSimplex (uniformOpenProbSimplex 2))
        ((MarkovCongruence.uniformProdLeft 2).mapTangent (tangentBasisVec 2 0))
        ((MarkovCongruence.uniformProdLeft 2).mapTangent (tangentBasisVec 2 0)) = 1 := by
      simp only [euclideanSimplexFamily, LinearMap.mk₂_apply]
      rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [MarkovCongruence.uniformProdLeft, tangentBasisVec_apply]; norm_num
    have hR : euclideanSimplexFamily 2 (uniformOpenProbSimplex 2) (tangentBasisVec 2 0)
        (tangentBasisVec 2 0) = 2 := by
      simp only [euclideanSimplexFamily, LinearMap.mk₂_apply]
      rw [Fin.sum_univ_two]
      simp [tangentBasisVec_apply]; norm_num
    linarith

/-- Conformal Fisher–Rao distortion $(1 + \sum_i p_i^2) g^{\mathrm{FR}}_p(u, v)$, which is $S_n$-
invariant, positive-definite, and continuous, yet fails congruent Markov invariance. -/
def conformalFisherRaoFamily : StatisticalMetricFamily :=
  fun n _ p ↦ (1 + ∑ i : Fin n, p.toProbSimplex.weights i ^ 2) • fisherRaoBilin p

/-- Sharpness witness: $S_n$-invariance, positive-definiteness, and continuity alone do not force
uniqueness — `conformalFisherRaoFamily` satisfies all three yet fails
`IsCongruentMarkovInvariant`. -/
theorem not_isCongruentMarkovInvariant_conformalFisherRao :
    IsSymmetricPosDefMetricFamily conformalFisherRaoFamily ∧
    IsContinuousMetricFamily conformalFisherRaoFamily ∧
    (∀ (n : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n)) (p : OpenProbSimplex (Fin n))
      (u v : simplexTangent (Fin n)),
      conformalFisherRaoFamily n ((MarkovCongruence.ofEquiv σ).mapOpenSimplex p)
        ((MarkovCongruence.ofEquiv σ).mapTangent u)
        ((MarkovCongruence.ofEquiv σ).mapTangent v) =
        conformalFisherRaoFamily n p u v) ∧
    ¬ IsCongruentMarkovInvariant conformalFisherRaoFamily := by
  have hfactor_pos : ∀ (n : ℕ) (p : OpenProbSimplex (Fin n)),
      0 < 1 + ∑ i : Fin n, p.toProbSimplex.weights i ^ 2 := fun n p ↦
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨⟨fun n hn p u v ↦ by simp [conformalFisherRaoFamily, fisherRaoInner_comm],
      fun n hn p u hu ↦ by
        simp only [conformalFisherRaoFamily, LinearMap.smul_apply, smul_eq_mul,
          fisherRaoBilin_apply]
        exact mul_pos (hfactor_pos n p) (fisherRaoInner_pos_of_ne_zero p hu)⟩, ?_,
      ?_, fun hInv ↦ ?_⟩
  · intro n hn u v
    have hc1 : Continuous
        (fun p : OpenProbSimplex (Fin n) ↦ 1 + ∑ i : Fin n, p.toProbSimplex.weights i ^ 2) :=
      continuous_const.add <| continuous_finsetSum Finset.univ fun i _ ↦
        ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_toProbSimplex).pow 2
    have hfr_cont : Continuous (fun p : OpenProbSimplex (Fin n) ↦ fisherRaoInner p u v) := by
      simpa only [fisherRaoMetricFamily_apply] using fisherRao_isContinuousMetricFamily n u v
    have hprod : Continuous (fun p : OpenProbSimplex (Fin n) ↦
        (1 + ∑ i : Fin n, p.toProbSimplex.weights i ^ 2) * fisherRaoInner p u v) :=
      hc1.mul hfr_cont
    simpa only [conformalFisherRaoFamily, LinearMap.smul_apply, smul_eq_mul,
      fisherRaoBilin_apply] using hprod
  · intro n hn σ p u v
    simp only [conformalFisherRaoFamily, LinearMap.smul_apply, smul_eq_mul, fisherRaoBilin_apply]
    have hsum : (∑ i : Fin n,
        ((MarkovCongruence.ofEquiv σ).mapOpenSimplex p).toProbSimplex.weights i ^ 2) =
        ∑ i : Fin n, p.toProbSimplex.weights i ^ 2 := by
      simp_rw [MarkovCongruence.mapOpenSimplex_ofEquiv_weights]
      exact Equiv.sum_comp σ (fun i ↦ p.toProbSimplex.weights i ^ 2)
    rw [hsum, fisherRaoInner_mapTangent_markovCongruence]
  · have h24 := hInv 2 4 (MarkovCongruence.uniformProdLeft 2) (uniformOpenProbSimplex 2)
      (tangentBasisVec 2 0) (tangentBasisVec 2 0)
    rw [MarkovCongruence.mapOpenSimplex_uniformProdLeft] at h24
    simp only [conformalFisherRaoFamily, LinearMap.smul_apply, smul_eq_mul,
      fisherRaoBilin_apply] at h24
    have hfr : fisherRaoInner (uniformOpenProbSimplex 2) (tangentBasisVec 2 0)
        (tangentBasisVec 2 0) = 4 := by
      simp [fisherRaoInner_def, Fin.sum_univ_two, tangentBasisVec_apply]; norm_num
    have hfr4 : fisherRaoInner (uniformOpenProbSimplex 4)
        ((MarkovCongruence.uniformProdLeft 2).mapTangent (tangentBasisVec 2 0))
        ((MarkovCongruence.uniformProdLeft 2).mapTangent (tangentBasisVec 2 0)) = 4 := by
      rw [← MarkovCongruence.mapOpenSimplex_uniformProdLeft 2,
        fisherRaoInner_mapTangent_markovCongruence, hfr]
    have h4 : (1 + ∑ i : Fin 4, (uniformOpenProbSimplex 4).toProbSimplex.weights i ^ 2) =
        5 / 4 := by
      rw [Fin.sum_univ_four]; simp only [uniformOpenProbSimplex_weights]; norm_num
    have h2 : (1 + ∑ i : Fin 2, (uniformOpenProbSimplex 2).toProbSimplex.weights i ^ 2) =
        3 / 2 := by
      rw [Fin.sum_univ_two]; simp only [uniformOpenProbSimplex_weights]; norm_num
    rw [hfr4, hfr, h4, h2] at h24
    norm_num at h24

/-- Non-congruent stochastic contraction witness on `Fin 2`: a strictly positive binary symmetric
channel `K` is row-stochastic, does not arise from any `MarkovCongruence`, and strictly contracts
the Fisher–Rao metric at `uniformOpenProbSimplex 2`. -/
theorem nonCongruentMarkov_not_preserve_fisherRao :
    let K : Matrix (Fin 2) (Fin 2) ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    (∀ i j, 0 ≤ K i j) ∧ (∀ i, ∑ j, K i j = 1) ∧
    (¬ ∃ M : MarkovCongruence (Fin 2) (Fin 2), M.toMatrix = K) ∧
    (let p := uniformOpenProbSimplex 2
     let u := tangentBasisVec 2 0
     let q := OpenProbSimplex.ofFun (fun j ↦ ∑ i, p.toProbSimplex.weights i * K i j)
       (fun j ↦ by fin_cases j <;> simp [K, p] <;> norm_num)
       (by simp [Fin.sum_univ_two, K, p]; norm_num)
     let Ku : simplexTangent (Fin 2) := ⟨fun j ↦ ∑ i, u.val i * K i j, by
       simp [Fin.sum_univ_two, K, u, tangentBasisVec_apply]⟩
     fisherRaoInner q Ku Ku < fisherRaoInner p u u) := by
  intro K
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [K],
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two, K] <;> norm_num, fun ⟨M, hM⟩ ↦ ?_, ?_⟩
  · have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) hM
    have h1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0) hM
    simp only [MarkovCongruence.toMatrix_apply, K, Matrix.cons_val_zero] at h0 h1
    split_ifs at h0 h1 with hp0 hp1
    · rw [hp0] at hp1; exact absurd hp1 (by decide)
    · norm_num at h1
    · norm_num at h0
    · norm_num at h0
  · dsimp
    rw [fisherRaoInner_def, fisherRaoInner_def]
    simp [Fin.sum_univ_two, K, tangentBasisVec_apply]
    norm_num

/-- Sharpness witness: the zero metric family satisfies `IsCongruentMarkovInvariant` and
`IsContinuousMetricFamily`, so strict positive definiteness is essential for `0 < c`. -/
theorem not_isSymmetricPosDefMetricFamily_zero :
    let zeroFamily : StatisticalMetricFamily := fun _ _ _ ↦ 0
    IsCongruentMarkovInvariant zeroFamily ∧
    IsContinuousMetricFamily zeroFamily ∧
    ¬ IsSymmetricPosDefMetricFamily zeroFamily := by
  intro zeroFamily
  refine ⟨fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ continuous_const, fun ⟨_, hpos⟩ ↦ ?_⟩
  have hne : tangentBasisVec 2 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : simplexTangent (Fin 2) ↦ v.val 0) h
    simp [tangentBasisVec_apply] at h0
  have hlt := hpos 2 (uniformOpenProbSimplex 2) hne
  simp [zeroFamily] at hlt

end BundleCorollaryAndSharpness

end InformationTheory

end
