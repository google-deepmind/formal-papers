module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Instances.Matrix

import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Normalized Haar Measure on Orthogonal Groups and Truncated Subblocks

This module develops normalized Haar probability measure on `Matrix.orthogonalGroup (Fin d) ℝ`,
canonical actions on Euclidean space and the unit sphere, uniform-sphere and Beta block-norm laws,
truncated top-left subblocks with two-sided $O(n)$ invariance, and the coset-free lower-right
factorization $\mu_d = ((R, H) \mapsto R \mathrm{diag}(1, H))_\# (\mu_d \otimes \mu_{d-1})$.
The exact product-of-Betas law for truncated Gram determinants is proved in
`PaperLib.MeasureTheory.Group.OrthogonalHaar.GramDeterminant`.

## Main declarations

- `Matrix.truncSubblock`: top-left $n \times m$ truncation of a `Fin d₁ × Fin d₂` matrix.
- `Matrix.OrthogonalGroup.haarProbMeasure`,
  `Matrix.OrthogonalGroup.eq_haarProbMeasure_of_isMulLeftInvariant`: normalized Haar probability
  measure $\mu_d$ on `Matrix.orthogonalGroup (Fin d) ℝ`, with probability, Haar, left/right/inverse
  invariance, and uniqueness.
- `Matrix.OrthogonalGroup.toLinearIsometryEquiv`, `Matrix.OrthogonalGroup.actSphere`,
  `Matrix.OrthogonalGroup.map_actSphere_haarProbMeasure`: canonical $O(d)$ action on
  $\mathbb{R}^d$ and $\mathbb{S}^{d-1}$, transitivity on $\mathbb{S}^{d-1}$, and pushforward to
  `TauCeti.Probability.uniformSphereMeasure`.
- `Matrix.OrthogonalGroup.map_sum_sq_col_zero_haarProbMeasure`,
  `Matrix.OrthogonalGroup.map_sum_sq_row_zero_haarProbMeasure`: $\mathrm{Beta}(n/2, l/2)$ laws for
  the squared Euclidean norms of the first $n$ entries of column $0$ and row $0$ of
  $R \sim \mu_{n+l}$.
- `Matrix.OrthogonalGroup.congrEquiv`, `Matrix.OrthogonalGroup.fromBlocksTopLeft`,
  `Matrix.OrthogonalGroup.topLeftSubblock`, `Matrix.OrthogonalGroup.truncBlock`: dimension cast,
  upper-left block embedding $O(n) \hookrightarrow O(n+l)$, top-left square and rectangular
  subblocks, and two-sided $O(n)$ invariance.
- `Matrix.OrthogonalGroup.fromBlocksTail`,
  `Matrix.OrthogonalGroup.map_mul_fromBlocksTail_haarProbMeasure`: lower-right block embedding
  $O(d-1) \hookrightarrow O(d)$ and coset-free Haar factorization.

## References

* Dong Qichao, *Lyapunov exponents for products of truncated orthogonal matrices*,
  arXiv:2505.04928 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set ProbabilityTheory

/-! ### 1. Truncated Submatrices of Finite-Indexed Matrices -/

namespace Matrix

section TruncSubblock

variable {α : Type*} {d₁ d₂ : ℕ}

/-- Top-left $n \times m$ submatrix of a `Fin d₁ × Fin d₂` matrix `M` along `Fin.castLE`. -/
def truncSubblock (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂) (M : Matrix (Fin d₁) (Fin d₂) α) :
    Matrix (Fin n) (Fin m) α :=
  M.submatrix (Fin.castLE hn) (Fin.castLE hm)

theorem truncSubblock_def (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂)
    (M : Matrix (Fin d₁) (Fin d₂) α) :
    truncSubblock n m hn hm M = M.submatrix (Fin.castLE hn) (Fin.castLE hm) := rfl

@[simp, grind =]
theorem truncSubblock_apply (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂)
    (M : Matrix (Fin d₁) (Fin d₂) α) (i : Fin n) (j : Fin m) :
    truncSubblock n m hn hm M i j = M (Fin.castLE hn i) (Fin.castLE hm j) := rfl

@[simp, grind =]
theorem truncSubblock_transpose (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂)
    (M : Matrix (Fin d₁) (Fin d₂) α) :
    (truncSubblock n m hn hm M)ᵀ = truncSubblock m n hm hn Mᵀ := rfl

@[simp]
theorem truncSubblock_zero [Zero α] (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂) :
    truncSubblock n m hn hm (0 : Matrix (Fin d₁) (Fin d₂) α) = 0 := rfl

@[simp]
theorem truncSubblock_add [Add α] (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂)
    (M N : Matrix (Fin d₁) (Fin d₂) α) :
    truncSubblock n m hn hm (M + N) =
      truncSubblock n m hn hm M + truncSubblock n m hn hm N := rfl

@[simp]
theorem truncSubblock_sub [Sub α] (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂)
    (M N : Matrix (Fin d₁) (Fin d₂) α) :
    truncSubblock n m hn hm (M - N) =
      truncSubblock n m hn hm M - truncSubblock n m hn hm N := rfl

@[simp]
theorem truncSubblock_neg [Neg α] (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂)
    (M : Matrix (Fin d₁) (Fin d₂) α) :
    truncSubblock n m hn hm (-M) = -truncSubblock n m hn hm M := rfl

@[simp]
theorem truncSubblock_smul {R : Type*} [SMul R α] (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂)
    (c : R) (M : Matrix (Fin d₁) (Fin d₂) α) :
    truncSubblock n m hn hm (c • M) = c • truncSubblock n m hn hm M := rfl

@[simp]
theorem truncSubblock_one [Zero α] [One α] {d : ℕ} (n : ℕ) (hn : n ≤ d) :
    truncSubblock n n hn hn (1 : Matrix (Fin d) (Fin d) α) = 1 := by
  ext i j; simp [Matrix.one_apply, Fin.ext_iff]

/-- Nested truncation collapses to a single truncation. -/
theorem truncSubblock_truncSubblock {n m k p : ℕ} (hk : k ≤ n) (hp : p ≤ m)
    (hn : n ≤ d₁) (hm : m ≤ d₂) (M : Matrix (Fin d₁) (Fin d₂) α) :
    truncSubblock k p hk hp (truncSubblock n m hn hm M) =
      truncSubblock k p (hk.trans hn) (hp.trans hm) M := rfl

@[continuity, fun_prop]
theorem continuous_truncSubblock [TopologicalSpace α] (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂) :
    Continuous (truncSubblock n m hn hm : Matrix (Fin d₁) (Fin d₂) α → Matrix (Fin n) (Fin m) α) :=
  continuous_matrix fun i j ↦ continuous_id.matrix_elem (Fin.castLE hn i) (Fin.castLE hm j)

@[fun_prop]
theorem measurable_truncSubblock [MeasurableSpace α] (n m : ℕ) (hn : n ≤ d₁) (hm : m ≤ d₂) :
    Measurable (truncSubblock n m hn hm : Matrix (Fin d₁) (Fin d₂) α → Matrix (Fin n) (Fin m) α) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply

end TruncSubblock

end Matrix

namespace Matrix.OrthogonalGroup

/-! ### 2. Normalized Haar Probability Measure on $O(d)$ -/

section HaarMeasure

instance instSecondCountableTopology (d : ℕ) :
    SecondCountableTopology (Matrix.orthogonalGroup (Fin d) ℝ) :=
  TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin d) (Fin d) ℝ) Subtype.val

instance instBorelSpace (d : ℕ) : BorelSpace (Matrix.orthogonalGroup (Fin d) ℝ) :=
  Subtype.borelSpace _

instance instMeasurableMul₂ (d : ℕ) : MeasurableMul₂ (Matrix.orthogonalGroup (Fin d) ℝ) :=
  ContinuousMul.measurableMul₂

instance instMeasurableInv (d : ℕ) : MeasurableInv (Matrix.orthogonalGroup (Fin d) ℝ) :=
  ⟨continuous_inv.measurable⟩

@[continuity, fun_prop]
theorem continuous_coe_matrix (d : ℕ) :
    Continuous (Subtype.val : Matrix.orthogonalGroup (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
  continuous_subtypeVal

@[continuity, fun_prop]
theorem continuous_coe_matrix_apply {d : ℕ} (i j : Fin d) :
    Continuous (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ (g : Matrix (Fin d) (Fin d) ℝ) i j) :=
  continuous_subtypeVal.matrix_elem i j

@[fun_prop]
theorem measurable_coe_matrix_apply {d : ℕ} (i j : Fin d) :
    Measurable (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ (g : Matrix (Fin d) (Fin d) ℝ) i j) :=
  (continuous_coe_matrix_apply i j).measurable

/-- The normalized Haar probability measure $\mu_d$ on `Matrix.orthogonalGroup (Fin d) ℝ`. -/
def haarProbMeasure (d : ℕ) : Measure (Matrix.orthogonalGroup (Fin d) ℝ) :=
  TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ)

theorem haarProbMeasure_def (d : ℕ) :
    haarProbMeasure d = TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ) := rfl

instance instIsProbabilityMeasureHaarProbMeasure (d : ℕ) :
    IsProbabilityMeasure (haarProbMeasure d) := by rw [haarProbMeasure_def]; infer_instance

instance instIsHaarMeasureHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsHaarMeasure := by rw [haarProbMeasure_def]; infer_instance

instance instIsMulLeftInvariantHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsMulLeftInvariant := inferInstance

instance instIsMulRightInvariantHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsMulRightInvariant := by rw [haarProbMeasure_def]; infer_instance

instance instIsInvInvariantHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsInvInvariant := by rw [haarProbMeasure_def]; infer_instance

/-- Any left-invariant probability measure on $O(d)$ coincides with `haarProbMeasure d`. -/
theorem eq_haarProbMeasure_of_isMulLeftInvariant (d : ℕ)
    (ν : Measure (Matrix.orthogonalGroup (Fin d) ℝ))
    [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] :
    ν = haarProbMeasure d :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν (haarProbMeasure d) (by simp)

end HaarMeasure

/-! ### 3. Euclidean and Unit-Sphere Actions, and Beta Block-Norm Laws -/

section ActionAndSphere

/-- Canonical linear isometry equivalence on `EuclideanSpace ℝ (Fin d)` induced by `g ∈ O(d)`. -/
def toLinearIsometryEquiv {d : ℕ} :
    Matrix.orthogonalGroup (Fin d) ℝ →*
      (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.toMonoidHom

theorem toLinearIsometryEquiv_def {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    toLinearIsometryEquiv g = Matrix.UnitaryGroup.toLinearIsometryEquiv g := rfl

@[simp, grind =]
theorem toLinearIsometryEquiv_apply {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    toLinearIsometryEquiv g x = WithLp.toLp 2 ((g : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_apply g x

/-- Coordinatewise formula for `toLinearIsometryEquiv g x`. -/
theorem toLinearIsometryEquiv_apply_ofLp {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (toLinearIsometryEquiv g x).ofLp i =
      ∑ j : Fin d, (g : Matrix (Fin d) (Fin d) ℝ) i j * x.ofLp j := by
  rw [toLinearIsometryEquiv_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]

@[grind =]
theorem toLinearIsometryEquiv_single {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin d) :
    toLinearIsometryEquiv g (EuclideanSpace.single j 1) =
      WithLp.toLp 2 ((g : Matrix (Fin d) (Fin d) ℝ).col j) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_single g j

theorem toLinearIsometryEquiv_injective (d : ℕ) :
    Function.Injective (toLinearIsometryEquiv (d := d)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.injective

theorem toLinearIsometryEquiv_surjective (d : ℕ) :
    Function.Surjective (toLinearIsometryEquiv (d := d)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.surjective

@[simp]
theorem det_toLinearIsometryEquiv {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    LinearMap.det (toLinearIsometryEquiv g).toLinearIsometry.toLinearMap =
      (g : Matrix (Fin d) (Fin d) ℝ).det :=
  Matrix.UnitaryGroup.det_toLinearIsometryEquiv g

@[continuity, fun_prop]
theorem continuous_toLinearIsometryEquiv (d : ℕ) :
    Continuous fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ((toLinearIsometryEquiv g).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv

/-- Canonical action of `g ∈ O(d)` on a unit vector `η ∈ 𝕊^{d-1}`. -/
def actSphere {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  toLinearIsometryEquiv g • η

theorem actSphere_def {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere g η = toLinearIsometryEquiv g • η := rfl

@[simp, grind =]
theorem coe_actSphere {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (actSphere g η : EuclideanSpace ℝ (Fin d)) =
      toLinearIsometryEquiv g (η : EuclideanSpace ℝ (Fin d)) := by
  rw [actSphere_def, LinearIsometryEquiv.coe_smul_unitSphere]

@[simp, grind =]
theorem actSphere_one {d : ℕ} (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere (1 : Matrix.orthogonalGroup (Fin d) ℝ) η = η := Subtype.ext (by simp)

@[simp, grind =]
theorem actSphere_mul {d : ℕ} (g₁ g₂ : Matrix.orthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere (g₁ * g₂) η = actSphere g₁ (actSphere g₂ η) :=
  Subtype.ext (by simp [actSphere_def, map_mul, mul_smul])

@[simp, grind =]
theorem actSphere_inv_actSphere {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere g⁻¹ (actSphere g η) = η := by rw [← actSphere_mul, inv_mul_cancel, actSphere_one]

@[simp, grind =]
theorem actSphere_actSphere_inv {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere g (actSphere g⁻¹ η) = η := by rw [← actSphere_mul, mul_inv_cancel, actSphere_one]

theorem actSphere_eq_iff {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (η η' : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    actSphere g η = η' ↔ η = actSphere g⁻¹ η' :=
  ⟨fun h ↦ by rw [← h, actSphere_inv_actSphere], fun h ↦ by rw [h, actSphere_actSphere_inv]⟩

instance instIsPretransitiveSphere (d : ℕ) :
    MulAction.IsPretransitive (Matrix.orthogonalGroup (Fin d) ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) where
  exists_smul_eq x y := by
    obtain ⟨e, he⟩ := MulAction.exists_smul_eq
      (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) x y
    obtain ⟨g, rfl⟩ := toLinearIsometryEquiv_surjective d e
    exact ⟨g, he⟩

@[continuity, fun_prop]
theorem continuous_actSphere {d : ℕ} :
    Continuous fun p : Matrix.orthogonalGroup (Fin d) ℝ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ actSphere p.1 p.2 :=
  Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere

@[continuity, fun_prop]
theorem continuous_actSphere_right {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    Continuous (actSphere g) :=
  continuous_actSphere.comp (continuous_const.prodMk continuous_id)

@[continuity, fun_prop]
theorem continuous_actSphere_left {d : ℕ}
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Continuous fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ actSphere g η :=
  continuous_actSphere.comp (continuous_id.prodMk continuous_const)

@[grind =]
theorem inner_actSphere {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (η ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪(actSphere g η : EuclideanSpace ℝ (Fin d)),
      (actSphere g ν : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      ⟪(η : EuclideanSpace ℝ (Fin d)), (ν : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  simp only [coe_actSphere, LinearIsometryEquiv.inner_map_map]

/-- The action of `g ∈ O(d)` on $\mathbb{S}^{d-1}$ preserves `uniformSphereMeasure`. -/
theorem measurePreserving_actSphere {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (actSphere g)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) where
  measurable := (continuous_actSphere_right g).measurable
  map_eq := by
    let e := toLinearIsometryEquiv g
    have heq : actSphere g = Subtype.map e (fun x hx ↦ by simpa using hx) :=
      funext fun η ↦ Subtype.ext (coe_actSphere g η)
    rw [heq]; exact e.map_uniformSphereMeasure

/-- **Uniform sphere pushforward under $O(d)$ Haar measure**: for any `d ≥ 1` and any unit vector
`v ∈ 𝕊^{d-1}`, the orbit map `g ↦ actSphere g v` pushes `haarProbMeasure d` forward to
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem map_actSphere_haarProbMeasure (d : ℕ) [NeZero d]
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (haarProbMeasure d).map (fun g ↦ actSphere g v) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let μ := haarProbMeasure d
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let α : Matrix.orthogonalGroup (Fin d) ℝ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun p ↦ actSphere p.1 p.2
  have hα : Measurable α := continuous_actSphere.measurable
  ext s hs
  have hlhs : ((μ.prod σ).map α) s = μ.map (fun g ↦ actSphere g v) s := by
    rw [Measure.map_apply hα hs, Measure.prod_apply_symm (hα hs)]
    have hconst : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        μ ((fun x ↦ (x, u)) ⁻¹' (α ⁻¹' s)) = μ.map (fun g ↦ actSphere g v) s := fun u ↦ by
      obtain ⟨h, hh⟩ := MulAction.exists_smul_eq (Matrix.orthogonalGroup (Fin d) ℝ) v u
      have hh' : actSphere h v = u := hh
      have hcomp : (fun g ↦ actSphere g u) = (fun g' ↦ actSphere g' v) ∘ (· * h) :=
        funext fun g ↦ by change actSphere g u = actSphere (g * h) v; rw [actSphere_mul, hh']
      have hmap : μ.map (fun g ↦ actSphere g u) = μ.map (fun g' ↦ actSphere g' v) := by
        rw [hcomp, ← Measure.map_map (continuous_actSphere_left v).measurable
          (measurable_mul_const h), map_mul_right_eq_self μ h]
      rw [← hmap, Measure.map_apply (continuous_actSphere_left u).measurable hs]; rfl
    rw [lintegral_congr hconst, lintegral_const, show σ Set.univ = 1 from measure_univ, mul_one]
  have hrhs : ((μ.prod σ).map α) s = σ s := by
    rw [Measure.map_apply hα hs, Measure.prod_apply (hα hs)]
    have hconst : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ,
        σ (Prod.mk g ⁻¹' (α ⁻¹' s)) = σ s := fun g ↦ by
      have hmp : σ s = (σ.map (actSphere g)) s :=
        congrArg (fun m ↦ m s) (measurePreserving_actSphere g).map_eq.symm
      rw [hmp, Measure.map_apply (continuous_actSphere_right g).measurable hs]; rfl
    rw [lintegral_congr hconst, lintegral_const, show μ Set.univ = 1 from measure_univ, mul_one]
  exact hlhs.symm.trans hrhs

/-- For `1 ≤ n`, `1 ≤ l`, and any `j₀ : Fin (n + l)`, the squared norm of the first `n` entries
of column `j₀` of `R ~ haarProbMeasure (n + l)` has law `betaMeasure (n / 2) (l / 2)`. -/
theorem map_sum_sq_col_haarProbMeasure {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (j₀ : Fin (n + l)) :
    (haarProbMeasure (n + l)).map
        (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
          ∑ i : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
            (Fin.castAdd l i) j₀) ^ 2) =
      ProbabilityTheory.betaMeasure ((n : ℝ) / 2) ((l : ℝ) / 2) := by
  have hne : NeZero (n + l) := ⟨by omega⟩
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + l))) 1 :=
    ⟨EuclideanSpace.single j₀ 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  let s : Finset (Fin (n + l)) := Finset.univ.image (Fin.castAdd l)
  have hs_ne : s.Nonempty := ⟨Fin.castAdd l ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsc_ne : sᶜ.Nonempty := by
    refine ⟨Fin.natAdd n ⟨0, hl⟩, Finset.mem_compl.mpr ?_⟩
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and, not_exists, Fin.ext_iff]
    intro i hi; have := Fin.isLt i; simp only [Fin.val_castAdd, Fin.val_natAdd] at hi; omega
  have hs_card : s.card = n := by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n l), Finset.card_univ,
      Fintype.card_fin]
  have hsc_card : sᶜ.card = l := by
    rw [Finset.card_compl, Fintype.card_fin, hs_card, Nat.add_sub_cancel_left]
  have hbeta := TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne
  rw [hs_card, hsc_card] at hbeta
  have hcomp :
      (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
        ∑ i ∈ s, ((actSphere R v : EuclideanSpace ℝ (Fin (n + l))).ofLp i) ^ 2) =
      (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦ ∑ i : Fin n,
        ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) (Fin.castAdd l i) j₀) ^ 2) := by
    funext R; rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castAdd_injective n l h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_actSphere, toLinearIsometryEquiv_single]; rfl
  rw [← hcomp]
  change ((haarProbMeasure (n + l)).map
      ((fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + l))) 1 ↦
        ∑ i ∈ s, (u.val i) ^ 2) ∘ (fun R ↦ actSphere R v))) = _
  rw [← Measure.map_map (by fun_prop) (continuous_actSphere_left v).measurable,
    map_actSphere_haarProbMeasure (n + l) v]
  exact hbeta

/-- For `1 ≤ n` and `1 ≤ l`, the squared norm of the first `n` entries of column `0` of
`R ~ haarProbMeasure (n + l)` has law `betaMeasure (n / 2) (l / 2)`. -/
theorem map_sum_sq_col_zero_haarProbMeasure {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) :
    (haarProbMeasure (n + l)).map
        (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
          ∑ i : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
            (Fin.castAdd l i) ⟨0, by omega⟩) ^ 2) =
      ProbabilityTheory.betaMeasure ((n : ℝ) / 2) ((l : ℝ) / 2) :=
  map_sum_sq_col_haarProbMeasure hn hl ⟨0, by omega⟩

/-- For `1 ≤ n`, `1 ≤ l`, and any `i₀ : Fin (n + l)`, the squared norm of the first `n` entries
of row `i₀` of `R ~ haarProbMeasure (n + l)` has law `betaMeasure (n / 2) (l / 2)`. -/
theorem map_sum_sq_row_haarProbMeasure {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (i₀ : Fin (n + l)) :
    (haarProbMeasure (n + l)).map
        (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
          ∑ j : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
            i₀ (Fin.castAdd l j)) ^ 2) =
      ProbabilityTheory.betaMeasure ((n : ℝ) / 2) ((l : ℝ) / 2) := by
  have hinv : (haarProbMeasure (n + l)).map (fun R ↦ R⁻¹) = haarProbMeasure (n + l) :=
    Measure.IsInvInvariant.inv_eq_self
  have hcomp :
      (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
        ∑ j : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) i₀ (Fin.castAdd l j)) ^ 2) =
      (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
        ∑ j : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) (Fin.castAdd l j) i₀) ^ 2) ∘
        Inv.inv := funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_inv, hinv]
  exact map_sum_sq_col_haarProbMeasure hn hl i₀

/-- For `1 ≤ n` and `1 ≤ l`, the squared norm of the first `n` entries of row `0` of
`R ~ haarProbMeasure (n + l)` has law `betaMeasure (n / 2) (l / 2)`. -/
theorem map_sum_sq_row_zero_haarProbMeasure {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) :
    (haarProbMeasure (n + l)).map
        (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
          ∑ j : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
            ⟨0, by omega⟩ (Fin.castAdd l j)) ^ 2) =
      ProbabilityTheory.betaMeasure ((n : ℝ) / 2) ((l : ℝ) / 2) :=
  map_sum_sq_row_haarProbMeasure hn hl ⟨0, by omega⟩

/-- Almost surely under `haarProbMeasure (n + l)` (`1 ≤ n`, `1 ≤ l`), the squared norm of the
first `n` entries of column `0` lies strictly in `(0, 1)`. -/
theorem ae_sum_sq_col_zero_mem_Ioo {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) :
    ∀ᵐ R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ∂haarProbMeasure (n + l),
      (∑ i : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
        (Fin.castAdd l i) ⟨0, by omega⟩) ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  let f : Matrix.orthogonalGroup (Fin (n + l)) ℝ → ℝ :=
    fun R ↦ ∑ i : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
      (Fin.castAdd l i) ⟨0, by omega⟩) ^ 2
  have hf : Measurable f := by fun_prop
  have hnull : (haarProbMeasure (n + l)) (f ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 := by
    rw [← Measure.map_apply hf measurableSet_Ioo.compl,
      map_sum_sq_col_zero_haarProbMeasure hn hl]
    exact ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_betaMeasure ((n : ℝ) / 2) ((l : ℝ) / 2))
  exact ae_iff.mpr hnull

end ActionAndSphere

/-! ### 4. Upper-Left Subblocks and Two-Sided $O(n)$ Invariance -/

section Subblocks

/-- Dimension-cast group isomorphism `O(d₁) ≃* O(d₂)` from `d₁ = d₂`. -/
def congrEquiv {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    Matrix.orthogonalGroup (Fin d₁) ℝ ≃* Matrix.orthogonalGroup (Fin d₂) ℝ where
  toFun g := ⟨Matrix.reindex (finCongr h) (finCongr h) (g : Matrix (Fin d₁) (Fin d₁) ℝ),
    Matrix.submatrix_equiv_mem_unitary.2 g.property⟩
  invFun g := ⟨Matrix.reindex (finCongr h.symm) (finCongr h.symm)
      (g : Matrix (Fin d₂) (Fin d₂) ℝ),
    Matrix.submatrix_equiv_mem_unitary.2 g.property⟩
  left_inv _ := Subtype.ext <| by ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  right_inv _ := Subtype.ext <| by ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  map_mul' _ _ := Subtype.ext <| by
    simp only [Matrix.reindex_apply, Matrix.UnitaryGroup.mul_val, Matrix.submatrix_mul_equiv]

@[simp, grind =]
theorem coe_congrEquiv_apply {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (g : Matrix.orthogonalGroup (Fin d₁) ℝ) (i j : Fin d₂) :
    (congrEquiv h g : Matrix (Fin d₂) (Fin d₂) ℝ) i j =
      (g : Matrix (Fin d₁) (Fin d₁) ℝ) (Fin.cast h.symm i) (Fin.cast h.symm j) := rfl

@[continuity, fun_prop]
theorem continuous_congrEquiv {d₁ d₂ : ℕ} (h : d₁ = d₂) : Continuous (congrEquiv h) :=
  continuous_induced_rng.2 <|
    (continuous_subtypeVal.matrix_reindex (finCongr h) (finCongr h)).congr fun _ ↦ rfl

@[fun_prop]
theorem measurable_congrEquiv {d₁ d₂ : ℕ} (h : d₁ = d₂) : Measurable (congrEquiv h) :=
  (continuous_congrEquiv h).measurable

/-- Dimension cast `congrEquiv h` pushes `haarProbMeasure d₁` forward to `haarProbMeasure d₂`. -/
theorem map_congrEquiv_haarProbMeasure {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    (haarProbMeasure d₁).map (congrEquiv h) = haarProbMeasure d₂ := by
  let ν := (haarProbMeasure d₁).map (congrEquiv h)
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_congrEquiv h).aemeasurable).2 inferInstance
  have hleft : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    have hcomm : (g * ·) ∘ congrEquiv h = congrEquiv h ∘ ((congrEquiv h).symm g * ·) :=
      funext fun x ↦ by simp [map_mul]
    change ν.map (g * ·) = ν; dsimp [ν]
    rw [Measure.map_map (measurable_const_mul g) (measurable_congrEquiv h), hcomm,
      ← Measure.map_map (measurable_congrEquiv h) (measurable_const_mul _),
      map_mul_left_eq_self (haarProbMeasure d₁)]⟩
  exact eq_haarProbMeasure_of_isMulLeftInvariant d₂ ν

/-- Upper-left block-diagonal embedding `O(n) →* O(n + l)` sending `U` to `diag(U, 1_l)`. -/
def fromBlocksTopLeft (n l : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ →* Matrix.orthogonalGroup (Fin (n + l)) ℝ where
  toFun U := ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (U : Matrix (Fin n) (Fin n) ℝ) 0 0 1),
    Matrix.submatrix_equiv_mem_unitary.2
      (Matrix.fromBlocks_zero_zero_mem_unitary_iff.2 ⟨U.property, one_mem _⟩)⟩
  map_one' := Subtype.ext <| by simp [Matrix.fromBlocks_one]
  map_mul' _ _ := Subtype.ext <| by
    simp only [Matrix.reindex_apply, Matrix.UnitaryGroup.mul_val, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one]

theorem coe_fromBlocksTopLeft (n l : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (fromBlocksTopLeft n l U : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (U : Matrix (Fin n) (Fin n) ℝ) 0 0 1) := rfl

@[simp, grind =]
theorem fromBlocksTopLeft_apply_castAdd_castAdd (n l : ℕ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    (fromBlocksTopLeft n l U : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
        (Fin.castAdd l i) (Fin.castAdd l j) = (U : Matrix (Fin n) (Fin n) ℝ) i j := by
  simp [coe_fromBlocksTopLeft]

@[simp, grind =]
theorem fromBlocksTopLeft_apply_castAdd_natAdd (n l : ℕ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) (k : Fin l) :
    (fromBlocksTopLeft n l U : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
        (Fin.castAdd l i) (Fin.natAdd n k) = 0 := by simp [coe_fromBlocksTopLeft]

@[simp, grind =]
theorem fromBlocksTopLeft_apply_natAdd_castAdd (n l : ℕ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (k : Fin l) (i : Fin n) :
    (fromBlocksTopLeft n l U : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
        (Fin.natAdd n k) (Fin.castAdd l i) = 0 := by simp [coe_fromBlocksTopLeft]

@[simp, grind =]
theorem fromBlocksTopLeft_apply_natAdd_natAdd (n l : ℕ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (k₁ k₂ : Fin l) :
    (fromBlocksTopLeft n l U : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
        (Fin.natAdd n k₁) (Fin.natAdd n k₂) = if k₁ = k₂ then 1 else 0 := by
  simp [coe_fromBlocksTopLeft, Matrix.one_apply]

theorem fromBlocksTopLeft_injective (n l : ℕ) :
    Function.Injective (fromBlocksTopLeft n l) := fun _ _ h ↦ by
  ext i j
  simpa [fromBlocksTopLeft_apply_castAdd_castAdd] using
    congrFun (congrFun (congrArg Subtype.val h) (Fin.castAdd l i)) (Fin.castAdd l j)

@[continuity, fun_prop]
theorem continuous_fromBlocksTopLeft (n l : ℕ) : Continuous (fromBlocksTopLeft n l) :=
  continuous_induced_rng.2 <|
    ((continuous_subtypeVal.matrix_fromBlocks continuous_const continuous_const
      continuous_const).matrix_reindex _ _).congr fun _ ↦ rfl

@[fun_prop]
theorem measurable_fromBlocksTopLeft (n l : ℕ) : Measurable (fromBlocksTopLeft n l) :=
  (continuous_fromBlocksTopLeft n l).measurable

/-- Left multiplication by `fromBlocksTopLeft n l U` acts on `Matrix.truncSubblock n m` by left
multiplication by `U`. -/
theorem truncSubblock_fromBlocksTopLeft_mul {n m l d₂ : ℕ} (hm : m ≤ d₂)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin (n + l)) (Fin d₂) ℝ) :
    Matrix.truncSubblock n m (Nat.le_add_right n l) hm
        ((fromBlocksTopLeft n l U : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) * M) =
      (U : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.truncSubblock n m (Nat.le_add_right n l) hm M := by
  ext i j; simp only [Matrix.truncSubblock_apply, Matrix.mul_apply]; rw [Fin.sum_univ_add]
  have hcast : ∀ p : Fin n, Fin.castLE (Nat.le_add_right n l) p = Fin.castAdd l p := fun _ ↦ rfl
  simp [hcast]

/-- Right multiplication by `fromBlocksTopLeft m l' V` acts on `Matrix.truncSubblock n m` by right
multiplication by `V`. -/
theorem truncSubblock_mul_fromBlocksTopLeft {n m l' d₁ : ℕ} (hn : n ≤ d₁)
    (M : Matrix (Fin d₁) (Fin (m + l')) ℝ) (V : Matrix.orthogonalGroup (Fin m) ℝ) :
    Matrix.truncSubblock n m hn (Nat.le_add_right m l')
        (M * (fromBlocksTopLeft m l' V : Matrix (Fin (m + l')) (Fin (m + l')) ℝ)) =
      Matrix.truncSubblock n m hn (Nat.le_add_right m l') M *
        (V : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j; simp only [Matrix.truncSubblock_apply, Matrix.mul_apply]; rw [Fin.sum_univ_add]
  have hcast : ∀ p : Fin m, Fin.castLE (Nat.le_add_right m l') p = Fin.castAdd l' p := fun _ ↦ rfl
  simp [hcast]

private lemma truncSubblock_congr_mul {n m d : ℕ} (hn : n ≤ d) (hm : m ≤ d)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix.truncSubblock n m hn hm
        ((congrEquiv (Nat.add_sub_of_le hn) (fromBlocksTopLeft n (d - n) U) * R :
          Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.truncSubblock n m hn hm (R : Matrix (Fin d) (Fin d) ℝ) := by
  let e := finCongr (Nat.add_sub_of_le hn)
  ext i j; simp only [Matrix.truncSubblock_apply, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h0 : ∑ k : Fin (d - n),
      (congrEquiv (Nat.add_sub_of_le hn) (fromBlocksTopLeft n (d - n) U) :
        Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hn i) (e (Fin.natAdd n k)) *
        (R : Matrix (Fin d) (Fin d) ℝ) (e (Fin.natAdd n k)) (Fin.castLE hm j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [coe_congrEquiv_apply, show Fin.cast (Nat.add_sub_of_le hn).symm (Fin.castLE hn i) =
          Fin.castAdd (d - n) i from Fin.ext rfl, show Fin.cast (Nat.add_sub_of_le hn).symm
          (e (Fin.natAdd n k)) = Fin.natAdd n k from Fin.ext (by simp [e]),
        fromBlocksTopLeft_apply_castAdd_natAdd, zero_mul]
  rw [h0, add_zero]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coe_congrEquiv_apply, show Fin.cast (Nat.add_sub_of_le hn).symm (Fin.castLE hn i) =
      Fin.castAdd (d - n) i from Fin.ext rfl, show Fin.cast (Nat.add_sub_of_le hn).symm
      (e (Fin.castAdd (d - n) p)) = Fin.castAdd (d - n) p from Fin.ext (by simp [e]),
    fromBlocksTopLeft_apply_castAdd_castAdd,
    show e (Fin.castAdd (d - n) p) = Fin.castLE hn p from Fin.ext (by simp [e])]

private lemma truncSubblock_mul_congr {n m d : ℕ} (hn : n ≤ d) (hm : m ≤ d)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (V : Matrix.orthogonalGroup (Fin m) ℝ) :
    Matrix.truncSubblock n m hn hm
        ((R * congrEquiv (Nat.add_sub_of_le hm) (fromBlocksTopLeft m (d - m) V) :
          Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.truncSubblock n m hn hm (R : Matrix (Fin d) (Fin d) ℝ) *
        (V : Matrix (Fin m) (Fin m) ℝ) := by
  let e := finCongr (Nat.add_sub_of_le hm)
  ext i j; simp only [Matrix.truncSubblock_apply, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h0 : ∑ k : Fin (d - m),
      (R : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hn i) (e (Fin.natAdd m k)) *
        (congrEquiv (Nat.add_sub_of_le hm) (fromBlocksTopLeft m (d - m) V) :
          Matrix (Fin d) (Fin d) ℝ) (e (Fin.natAdd m k)) (Fin.castLE hm j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [coe_congrEquiv_apply, show Fin.cast (Nat.add_sub_of_le hm).symm
          (e (Fin.natAdd m k)) = Fin.natAdd m k from Fin.ext (by simp [e]),
        show Fin.cast (Nat.add_sub_of_le hm).symm (Fin.castLE hm j) =
          Fin.castAdd (d - m) j from Fin.ext rfl,
        fromBlocksTopLeft_apply_natAdd_castAdd, mul_zero]
  rw [h0, add_zero]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coe_congrEquiv_apply, show Fin.cast (Nat.add_sub_of_le hm).symm
      (e (Fin.castAdd (d - m) p)) = Fin.castAdd (d - m) p from Fin.ext (by simp [e]),
    show Fin.cast (Nat.add_sub_of_le hm).symm (Fin.castLE hm j) =
      Fin.castAdd (d - m) j from Fin.ext rfl,
    fromBlocksTopLeft_apply_castAdd_castAdd,
    show e (Fin.castAdd (d - m) p) = Fin.castLE hm p from Fin.ext (by simp [e])]

/-- Top-left `n × n` subblock of an orthogonal matrix `R ∈ O(n + l)`. -/
def topLeftSubblock (n l : ℕ) (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ).submatrix (Fin.castAdd l) (Fin.castAdd l)

theorem topLeftSubblock_def (n l : ℕ) (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) :
    topLeftSubblock n l R =
      (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ).submatrix (Fin.castAdd l) (Fin.castAdd l) := rfl

@[simp, grind =]
theorem topLeftSubblock_apply (n l : ℕ) (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ)
    (i j : Fin n) :
    topLeftSubblock n l R i j =
      (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) (Fin.castAdd l i) (Fin.castAdd l j) := rfl

theorem topLeftSubblock_eq_truncSubblock (n l : ℕ)
    (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) :
    topLeftSubblock n l R =
      Matrix.truncSubblock n n (Nat.le_add_right n l) (Nat.le_add_right n l)
        (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) := rfl

@[simp]
theorem topLeftSubblock_fromBlocksTopLeft_mul (n l : ℕ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) :
    topLeftSubblock n l (fromBlocksTopLeft n l U * R) =
      (U : Matrix (Fin n) (Fin n) ℝ) * topLeftSubblock n l R :=
  truncSubblock_fromBlocksTopLeft_mul (Nat.le_add_right n l) U R.val

@[simp]
theorem topLeftSubblock_mul_fromBlocksTopLeft (n l : ℕ)
    (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    topLeftSubblock n l (R * fromBlocksTopLeft n l V) =
      topLeftSubblock n l R * (V : Matrix (Fin n) (Fin n) ℝ) :=
  truncSubblock_mul_fromBlocksTopLeft (Nat.le_add_right n l) R.val V

@[continuity, fun_prop]
theorem continuous_topLeftSubblock (n l : ℕ) : Continuous (topLeftSubblock n l) :=
  (Matrix.continuous_truncSubblock n n (Nat.le_add_right n l) (Nat.le_add_right n l)).comp
    continuous_subtypeVal

@[fun_prop]
theorem measurable_topLeftSubblock (n l : ℕ) : Measurable (topLeftSubblock n l) :=
  (continuous_topLeftSubblock n l).measurable

/-- Top-left `n × k` rectangular submatrix `A_k R` of `R ∈ O(n + l)` for `k ≤ n`. -/
def truncBlock {n k l : ℕ} (hk : k ≤ n)
    (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ).submatrix
    (Fin.castAdd l) (fun j : Fin k ↦ Fin.castAdd l (Fin.castLE hk j))

theorem truncBlock_def {n k l : ℕ} (hk : k ≤ n) (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) :
    truncBlock hk R =
      (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ).submatrix
        (Fin.castAdd l) (fun j : Fin k ↦ Fin.castAdd l (Fin.castLE hk j)) := rfl

@[simp, grind =]
theorem truncBlock_apply {n k l : ℕ} (hk : k ≤ n)
    (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) (i : Fin n) (j : Fin k) :
    truncBlock hk R i j =
      (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
        (Fin.castAdd l i) (Fin.castAdd l (Fin.castLE hk j)) := rfl

theorem truncBlock_eq_truncSubblock {n k l : ℕ} (hk : k ≤ n)
    (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) :
    truncBlock hk R =
      Matrix.truncSubblock n k (Nat.le_add_right n l) (hk.trans (Nat.le_add_right n l))
        (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) := rfl

@[simp]
theorem truncBlock_fromBlocksTopLeft_mul {n k l : ℕ} (hk : k ≤ n)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) :
    truncBlock hk (fromBlocksTopLeft n l U * R) =
      (U : Matrix (Fin n) (Fin n) ℝ) * truncBlock hk R :=
  truncSubblock_fromBlocksTopLeft_mul (hk.trans (Nat.le_add_right n l)) U R.val

@[continuity, fun_prop]
theorem continuous_truncBlock {n k l : ℕ} (hk : k ≤ n) :
    Continuous (truncBlock (n := n) (k := k) (l := l) hk) :=
  (Matrix.continuous_truncSubblock n k (Nat.le_add_right n l)
    (hk.trans (Nat.le_add_right n l))).comp continuous_subtypeVal

@[fun_prop]
theorem measurable_truncBlock {n k l : ℕ} (hk : k ≤ n) :
    Measurable (truncBlock (n := n) (k := k) (l := l) hk) :=
  (continuous_truncBlock hk).measurable

/-- Two-sided $(O(n), O(m))$ invariance of `Matrix.truncSubblock n m` under `haarProbMeasure d`. -/
theorem map_mul_truncSubblock_mul_haarProbMeasure {n m d : ℕ} (hn : n ≤ d) (hm : m ≤ d)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (V : Matrix.orthogonalGroup (Fin m) ℝ) :
    (haarProbMeasure d).map
        (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
          (U : Matrix (Fin n) (Fin n) ℝ) *
            Matrix.truncSubblock n m hn hm (R : Matrix (Fin d) (Fin d) ℝ) *
            (V : Matrix (Fin m) (Fin m) ℝ)) =
      (haarProbMeasure d).map
        (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
          Matrix.truncSubblock n m hn hm (R : Matrix (Fin d) (Fin d) ℝ)) := by
  let U_d := congrEquiv (Nat.add_sub_of_le hn) (fromBlocksTopLeft n (d - n) U)
  let V_d := congrEquiv (Nat.add_sub_of_le hm) (fromBlocksTopLeft m (d - m) V)
  have hmeas : Measurable (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
      Matrix.truncSubblock n m hn hm (R : Matrix (Fin d) (Fin d) ℝ)) :=
    (Matrix.measurable_truncSubblock n m hn hm).comp measurable_subtypeVal
  have hcomp :
      (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
        (U : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.truncSubblock n m hn hm (R : Matrix (Fin d) (Fin d) ℝ) *
          (V : Matrix (Fin m) (Fin m) ℝ)) =
      (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
        Matrix.truncSubblock n m hn hm (R : Matrix (Fin d) (Fin d) ℝ)) ∘
        ((· * V_d) ∘ (U_d * ·)) := funext fun R ↦ by
    simp only [Function.comp_apply]
    rw [truncSubblock_mul_congr hn hm, truncSubblock_congr_mul hn hm]
  rw [hcomp, ← Measure.map_map hmeas ((measurable_mul_const _).comp (measurable_const_mul _)),
    ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
    map_mul_left_eq_self (haarProbMeasure d), map_mul_right_eq_self (haarProbMeasure d)]

/-- Left $O(n)$ invariance of `Matrix.truncSubblock n m` under `haarProbMeasure (n + l)`. -/
theorem map_mul_truncSubblock_haarProbMeasure {n m l : ℕ} (hm : m ≤ n + l)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (haarProbMeasure (n + l)).map
        (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
          (U : Matrix (Fin n) (Fin n) ℝ) *
            Matrix.truncSubblock n m (Nat.le_add_right n l) hm
              (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)) =
      (haarProbMeasure (n + l)).map
        (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
          Matrix.truncSubblock n m (Nat.le_add_right n l) hm
            (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)) := by
  simpa using map_mul_truncSubblock_mul_haarProbMeasure (Nat.le_add_right n l) hm U 1

/-- Right $O(m)$ invariance of `Matrix.truncSubblock n m` under `haarProbMeasure (m + l')`. -/
theorem map_truncSubblock_mul_haarProbMeasure {n m l' : ℕ} (hn : n ≤ m + l')
    (V : Matrix.orthogonalGroup (Fin m) ℝ) :
    (haarProbMeasure (m + l')).map
        (fun R : Matrix.orthogonalGroup (Fin (m + l')) ℝ ↦
          Matrix.truncSubblock n m hn (Nat.le_add_right m l')
            (R : Matrix (Fin (m + l')) (Fin (m + l')) ℝ) *
            (V : Matrix (Fin m) (Fin m) ℝ)) =
      (haarProbMeasure (m + l')).map
        (fun R : Matrix.orthogonalGroup (Fin (m + l')) ℝ ↦
          Matrix.truncSubblock n m hn (Nat.le_add_right m l')
            (R : Matrix (Fin (m + l')) (Fin (m + l')) ℝ)) := by
  simpa using map_mul_truncSubblock_mul_haarProbMeasure hn (Nat.le_add_right m l') 1 V

/-- Left $O(n)$ invariance of `topLeftSubblock n l` under `haarProbMeasure (n + l)`. -/
theorem map_mul_topLeftSubblock_haarProbMeasure (n l : ℕ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (haarProbMeasure (n + l)).map
        (fun R ↦ (U : Matrix (Fin n) (Fin n) ℝ) * topLeftSubblock n l R) =
      (haarProbMeasure (n + l)).map (topLeftSubblock n l) :=
  map_mul_truncSubblock_haarProbMeasure (Nat.le_add_right n l) U

/-- Right $O(n)$ invariance of `topLeftSubblock n l` under `haarProbMeasure (n + l)`. -/
theorem map_topLeftSubblock_mul_haarProbMeasure (n l : ℕ)
    (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (haarProbMeasure (n + l)).map
        (fun R ↦ topLeftSubblock n l R * (V : Matrix (Fin n) (Fin n) ℝ)) =
      (haarProbMeasure (n + l)).map (topLeftSubblock n l) :=
  map_truncSubblock_mul_haarProbMeasure (Nat.le_add_right n l) V

/-- Two-sided $O(n)$ invariance (in particular conjugation invariance) of `topLeftSubblock n l`
under `haarProbMeasure (n + l)`. -/
theorem map_mul_topLeftSubblock_mul_haarProbMeasure (n l : ℕ)
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (haarProbMeasure (n + l)).map
        (fun R ↦ (U : Matrix (Fin n) (Fin n) ℝ) * topLeftSubblock n l R *
          (V : Matrix (Fin n) (Fin n) ℝ)) =
      (haarProbMeasure (n + l)).map (topLeftSubblock n l) :=
  map_mul_truncSubblock_mul_haarProbMeasure (Nat.le_add_right n l) (Nat.le_add_right n l) U V

end Subblocks

/-! ### 5. Coset-Free Product Factorization and Truncated Gram Determinants -/

section GramDeterminant

/-- Lower-right block-diagonal embedding `O(d - 1) →* O(d)` sending `H` to `diag(1, H)`. -/
def fromBlocksTail (d : ℕ) [NeZero d] :
    Matrix.orthogonalGroup (Fin (d - 1)) ℝ →* Matrix.orthogonalGroup (Fin d) ℝ :=
  (congrEquiv (Nat.add_sub_of_le (NeZero.one_le (n := d)))).toMonoidHom.comp
    (Matrix.UnitaryGroup.fromBlocksOne ℝ 1 (d - 1))

theorem fromBlocksTail_def (d : ℕ) [NeZero d] (H : Matrix.orthogonalGroup (Fin (d - 1)) ℝ) :
    fromBlocksTail d H =
      congrEquiv (Nat.add_sub_of_le (NeZero.one_le (n := d)))
        (Matrix.UnitaryGroup.fromBlocksOne ℝ 1 (d - 1) H) := rfl

@[simp, grind =]
theorem fromBlocksTail_apply_zero_zero (d : ℕ) [NeZero d]
    (H : Matrix.orthogonalGroup (Fin (d - 1)) ℝ) :
    (fromBlocksTail d H : Matrix (Fin d) (Fin d) ℝ) 0 0 = 1 := by
  rw [fromBlocksTail_def, coe_congrEquiv_apply,
    show Fin.cast (Nat.add_sub_of_le (NeZero.one_le (n := d))).symm (0 : Fin d) =
      Fin.castAdd (d - 1) 0 from Fin.ext rfl,
    Matrix.UnitaryGroup.fromBlocksOne_apply_castAdd_castAdd]; simp

@[simp, grind =]
theorem fromBlocksTail_apply_zero_succ (d : ℕ) [NeZero d]
    (H : Matrix.orthogonalGroup (Fin (d - 1)) ℝ) (j : Fin (d - 1)) :
    (fromBlocksTail d H : Matrix (Fin d) (Fin d) ℝ)
      0 ⟨j.val + 1, by omega⟩ = 0 := by
  rw [fromBlocksTail_def, coe_congrEquiv_apply,
    show Fin.cast (Nat.add_sub_of_le (NeZero.one_le (n := d))).symm (0 : Fin d) =
      Fin.castAdd (d - 1) 0 from Fin.ext rfl,
    show Fin.cast (Nat.add_sub_of_le (NeZero.one_le (n := d))).symm ⟨j.val + 1, by omega⟩ =
      Fin.natAdd 1 j from Fin.ext (by simp [Nat.add_comm]),
    Matrix.UnitaryGroup.fromBlocksOne_apply_castAdd_natAdd]

@[simp, grind =]
theorem fromBlocksTail_apply_succ_zero (d : ℕ) [NeZero d]
    (H : Matrix.orthogonalGroup (Fin (d - 1)) ℝ) (i : Fin (d - 1)) :
    (fromBlocksTail d H : Matrix (Fin d) (Fin d) ℝ)
      ⟨i.val + 1, by omega⟩ 0 = 0 := by
  rw [fromBlocksTail_def, coe_congrEquiv_apply,
    show Fin.cast (Nat.add_sub_of_le (NeZero.one_le (n := d))).symm ⟨i.val + 1, by omega⟩ =
      Fin.natAdd 1 i from Fin.ext (by simp [Nat.add_comm]),
    show Fin.cast (Nat.add_sub_of_le (NeZero.one_le (n := d))).symm (0 : Fin d) =
      Fin.castAdd (d - 1) 0 from Fin.ext rfl,
    Matrix.UnitaryGroup.fromBlocksOne_apply_natAdd_castAdd]

@[simp, grind =]
theorem fromBlocksTail_apply_succ_succ (d : ℕ) [NeZero d]
    (H : Matrix.orthogonalGroup (Fin (d - 1)) ℝ) (i j : Fin (d - 1)) :
    (fromBlocksTail d H : Matrix (Fin d) (Fin d) ℝ)
      ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      (H : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) i j := by
  rw [fromBlocksTail_def, coe_congrEquiv_apply,
    show Fin.cast (Nat.add_sub_of_le (NeZero.one_le (n := d))).symm ⟨i.val + 1, by omega⟩ =
      Fin.natAdd 1 i from Fin.ext (by simp [Nat.add_comm]),
    show Fin.cast (Nat.add_sub_of_le (NeZero.one_le (n := d))).symm ⟨j.val + 1, by omega⟩ =
      Fin.natAdd 1 j from Fin.ext (by simp [Nat.add_comm]),
    Matrix.UnitaryGroup.fromBlocksOne_apply_natAdd_natAdd]

@[continuity, fun_prop]
theorem continuous_fromBlocksTail (d : ℕ) [NeZero d] : Continuous (fromBlocksTail d) := by
  refine (continuous_congrEquiv _).comp (continuous_induced_rng.2 ?_)
  exact ((continuous_const.matrix_fromBlocks continuous_const continuous_const
    continuous_subtypeVal).matrix_reindex _ _).congr fun H ↦
      (Matrix.UnitaryGroup.coe_fromBlocksOne ℝ 1 H).symm

@[fun_prop]
theorem measurable_fromBlocksTail (d : ℕ) [NeZero d] : Measurable (fromBlocksTail d) :=
  (continuous_fromBlocksTail d).measurable

/-- **Coset-free Haar factorization**: pushing `(haarProbMeasure d).prod (haarProbMeasure (d - 1))`
forward along `(R, H) ↦ R * fromBlocksTail d H` recovers `haarProbMeasure d`. -/
theorem map_mul_fromBlocksTail_haarProbMeasure (d : ℕ) [NeZero d] :
    ((haarProbMeasure d).prod (haarProbMeasure (d - 1))).map
        (fun p : Matrix.orthogonalGroup (Fin d) ℝ ×
            Matrix.orthogonalGroup (Fin (d - 1)) ℝ ↦
          p.1 * fromBlocksTail d p.2) =
      haarProbMeasure d := by
  let Φ : Matrix.orthogonalGroup (Fin d) ℝ × Matrix.orthogonalGroup (Fin (d - 1)) ℝ →
      Matrix.orthogonalGroup (Fin d) ℝ := fun p ↦ p.1 * fromBlocksTail d p.2
  have hΦ : Measurable Φ := measurable_fst.mul ((measurable_fromBlocksTail d).comp measurable_snd)
  let ν := ((haarProbMeasure d).prod (haarProbMeasure (d - 1))).map Φ
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hleft : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    let T : Matrix.orthogonalGroup (Fin d) ℝ × Matrix.orthogonalGroup (Fin (d - 1)) ℝ →
        Matrix.orthogonalGroup (Fin d) ℝ × Matrix.orthogonalGroup (Fin (d - 1)) ℝ :=
      Prod.map (g * ·) id
    have hT_mp : MeasurePreserving T ((haarProbMeasure d).prod (haarProbMeasure (d - 1)))
        ((haarProbMeasure d).prod (haarProbMeasure (d - 1))) :=
      (measurePreserving_mul_left (haarProbMeasure d) g).prod (MeasurePreserving.id _)
    have hcomm : (g * ·) ∘ Φ = Φ ∘ T := funext fun p ↦ by simp [Φ, T, mul_assoc]
    change ν.map (g * ·) = ν; dsimp [ν]
    rw [Measure.map_map (measurable_const_mul g) hΦ, hcomm,
      ← Measure.map_map hΦ hT_mp.measurable, hT_mp.map_eq]⟩
  exact eq_haarProbMeasure_of_isMulLeftInvariant d ν

end GramDeterminant

end Matrix.OrthogonalGroup
