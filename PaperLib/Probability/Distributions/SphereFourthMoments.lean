module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quadratic and Fourth-Moment Identities on the Euclidean Unit Sphere

Second- and fourth-moment formulas for `u ↦ ⟪u, M u⟫` and `u ↦ u uᵀ` under
`TauCeti.Probability.uniformSphereMeasure` on `EuclideanSpace ℝ ι` and subspaces
`W : Submodule ℝ (EuclideanSpace ℝ ι)`, proved under standard Lean axioms.
Matrix Bochner integrals use `open scoped Matrix.Norms.L2Operator`; entrywise `ℝ` identities
need no matrix norm.

## Main declarations (`ProbabilityTheory.*`)
`integrable_continuous_uniformSphereMeasure`, `integral_coord_mul_coord_uniformSphereMeasure`,
`integral_outer_uniformSphereMeasure`, `integral_quadratic_uniformSphereMeasure`,
`integral_quadratic_symmPart_uniformSphereMeasure`,
`HasLaw.integral_quadratic_uniformSphereMeasure`,
`integral_coord_sq_mul_sq_uniformSphereMeasure`, `integral_four_coords_uniformSphereMeasure`,
`integral_quadratic_mul_coord_mul_coord_uniformSphereMeasure`,
`integral_quadratic_mul_centeredCoord_uniformSphereMeasure`,
`integral_quadratic_smul_outer_uniformSphereMeasure`,
`integral_quadratic_smul_centeredOuter_uniformSphereMeasure`,
`HasLaw.integral_quadratic_smul_outer_uniformSphereMeasure`,
`HasLaw.integral_quadratic_smul_centeredOuter_uniformSphereMeasure`,
`integral_subspaceSphere_quadratic`, `integral_subspaceSphere_quadratic_smul_outer`,
`integral_subspaceSphere_quadratic_smul_centeredOuter`,
`integral_orthogonalSphere_quadratic_smul_centeredOuter`.

## References

* Jonas Bresch, *Generalization of Zeroth-Order Method for Quotients of Quadratic Functions*,
  arXiv:2604.26913 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory Matrix Real Metric Module TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

namespace ProbabilityTheory

private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

private abbrev Euc (ι : Type*) := EuclideanSpace ℝ ι

/-! ### Compact-Sphere Integrability and Second-Moment Identities -/
section SecondMoments

private lemma cont_coord {ι : Type*} [Fintype ι] (i : ι) :
    Continuous fun u : Sphere (Euc ι) ↦ (u : Euc ι) i :=
  (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_subtypeVal

private lemma cont_outer {ι : Type*} [Fintype ι] :
    Continuous fun u : Sphere (Euc ι) ↦ Matrix.of fun i j ↦ (u : Euc ι) i * (u : Euc ι) j :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (cont_coord i).mul (cont_coord j)

private lemma cont_quad {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    Continuous fun u : Sphere (Euc ι) ↦ ⟪(u : Euc ι), Matrix.toEuclideanLin M (u : Euc ι)⟫ :=
  continuous_subtypeVal.inner
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp continuous_subtypeVal)

private lemma eval_int {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {μ : Measure α} {F : α → Matrix ι ι ℝ} (hF : Integrable F μ) (a b : ι) :
    (∫ u, F u ∂μ) a b = ∫ u, F u a b ∂μ :=
  ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.integral_comp_comm hF).symm

/-- Every continuous map on the unit sphere of a finite-dimensional real inner product space is
Bochner integrable under `uniformSphereMeasure`. -/
theorem integrable_continuous_uniformSphereMeasure {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    {g : Metric.sphere (0 : E) 1 → F} (hg : Continuous g) :
    Integrable g (uniformSphereMeasure E) :=
  hg.integrable_of_hasCompactSupport <| @HasCompactSupport.of_compactSpace _ _ _ _
    (isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)) g

/-- Expected squared coordinate `u_i ^ 2` under `uniformSphereMeasure`. -/
private theorem integral_coord_sq_uniformSphereMeasure {ι : Type*} [Fintype ι] (i : ι) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ((u : EuclideanSpace ℝ ι) i) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      1 / (Fintype.card ι : ℝ) := by
  classical
  simpa [sq, EuclideanSpace.inner_single_left, finrank_euclideanSpace] using
    integral_inner_mul_inner_uniformSphereMeasure (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))

/-- Mixed coordinate second moment `∫ u_i * u_j` under `uniformSphereMeasure`. -/
theorem integral_coord_mul_coord_uniformSphereMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (u : EuclideanSpace ℝ ι) i * (u : EuclideanSpace ℝ ι) j
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      if i = j then 1 / (Fintype.card ι : ℝ) else 0 := by
  have h := integral_inner_mul_inner_uniformSphereMeasure
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul, PiLp.single_apply,
    finrank_euclideanSpace] at h; rw [h]; by_cases hij : i = j <;> simp [hij, one_div]

/-- Matrix-valued second moment `∫ u uᵀ` under `uniformSphereMeasure`. -/
theorem integral_outer_uniformSphereMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      Matrix.of (fun i j ↦ (u : EuclideanSpace ℝ ι) i * (u : EuclideanSpace ℝ ι) j)
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι)) =
      (1 / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) := by
  ext i j; rw [eval_int (F := fun u : Sphere (Euc ι) ↦ Matrix.of fun a b ↦
    (u : Euc ι) a * (u : Euc ι) b) (integrable_continuous_uniformSphereMeasure cont_outer) i j]
  simp only [Matrix.of_apply, integral_coord_mul_coord_uniformSphereMeasure, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]; by_cases hij : i = j <;> simp [hij]

private lemma quad_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (x : Euc ι) :
    ⟪x, Matrix.toEuclideanLin M x⟫ = ∑ i, ∑ j, M i j * (x i * x j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin]
  simp only [dotProduct, mulVec, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Expected quadratic form `∫ ⟪u, M.toEuclideanLin u⟫` equals `M.trace / Fintype.card ι`. -/
theorem integral_quadratic_uniformSphereMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (M : Matrix ι ι ℝ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪(u : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M (u : EuclideanSpace ℝ ι)⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      M.trace / (Fintype.card ι : ℝ) := by
  let μ := uniformSphereMeasure (Euc ι)
  have hint (i j : ι) : Integrable
      (fun u : Sphere (Euc ι) ↦ M i j * ((u : Euc ι) i * (u : Euc ι) j)) μ :=
    integrable_continuous_uniformSphereMeasure
      (continuous_const.mul ((cont_coord i).mul (cont_coord j)))
  rw [integral_congr_ae (Filter.Eventually.of_forall fun u : Sphere (Euc ι) ↦
      quad_eq_sum M (u : Euc ι)),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  have hrow (i : ι) : (∫ u, ∑ j, M i j * ((u : Euc ι) i * (u : Euc ι) j) ∂μ) =
      M i i * (1 / (Fintype.card ι : ℝ)) := by
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    simp [μ, integral_const_mul, integral_coord_mul_coord_uniformSphereMeasure]
  simp_rw [hrow, ← Finset.sum_mul, Matrix.trace]
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]; rfl

/-- Symmetrized trace form of `integral_quadratic_uniformSphereMeasure`. -/
theorem integral_quadratic_symmPart_uniformSphereMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (M : Matrix ι ι ℝ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪(u : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M (u : EuclideanSpace ℝ ι)⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ((1 / 2 : ℝ) • (M + Mᵀ)).trace / (Fintype.card ι : ℝ) := by
  rw [integral_quadratic_uniformSphereMeasure]; congr 1
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]; ring

/-- `HasLaw` wrapper for `integral_quadratic_uniformSphereMeasure`. -/
theorem HasLaw.integral_quadratic_uniformSphereMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Ω → Metric.sphere (0 : EuclideanSpace ℝ ι) 1}
    (hU : HasLaw U (uniformSphereMeasure (EuclideanSpace ℝ ι)) P) (M : Matrix ι ι ℝ) :
    ∫ ω, ⟪(U ω : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M (U ω : EuclideanSpace ℝ ι)⟫ ∂P =
      M.trace / (Fintype.card ι : ℝ) :=
  (hU.integral_comp (cont_quad M).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_quadratic_uniformSphereMeasure M)

end SecondMoments

/-! ### Coordinate Fourth Moments and the Isotropic Fourth-Moment Tensor -/
section CoordinateFourthMoments

private lemma sphere_sum_sq {ι : Type*} [Fintype ι] (u : Sphere (Euc ι)) :
    ∑ r : ι, ((u : Euc ι) r) ^ 2 = 1 := by
  have h1 := EuclideanSpace.real_norm_sq_eq (u : Euc ι)
  rw [mem_sphere_zero_iff_norm.mp u.property, one_pow] at h1; simpa using h1.symm

private lemma sphere_map_int {ι : Type*} [Fintype ι] (f : Euc ι ≃ₗᵢ[ℝ] Euc ι)
    {g : Sphere (Euc ι) → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂uniformSphereMeasure (Euc ι) =
      ∫ u, g (Subtype.map f (fun _ hx ↦ by simpa using hx) u) ∂uniformSphereMeasure (Euc ι) := by
  conv_lhs => rw [← f.map_uniformSphereMeasure]
  exact integral_map (f.continuous.measurable.subtype_map _).aemeasurable hg.aestronglyMeasurable

/-- Diagonal coordinate fourth moment: `∫ u_i ^ 4 = 3 / (d * (d + 2))`. -/
private theorem integral_coord_pow_four_uniformSphereMeasure {ι : Type*} [Fintype ι] (i : ι) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ((u : EuclideanSpace ℝ ι) i) ^ 4 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      3 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  have : Nonempty ι := ⟨i⟩; rcases subsingleton_or_nontrivial ι with _ | _
  · have : Unique ι := uniqueOfSubsingleton i
    have hu4 (u : Sphere (Euc ι)) : ((u : Euc ι) i) ^ 4 = 1 := by
      have hsq : ((u : Euc ι) i) ^ 2 = 1 := by
        simpa [Fintype.sum_unique, Unique.eq_default i] using sphere_sum_sq u
      rw [show ((u : Euc ι) i) ^ 4 = (((u : Euc ι) i) ^ 2) ^ 2 by ring, hsq, one_pow]
    rw [integral_congr_ae (Filter.Eventually.of_forall hu4), integral_const, Fintype.card_unique]
    simp; norm_num
  · have hd : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
    have hm : AEMeasurable (fun u : Sphere (Euc ι) ↦ ((u : Euc ι) i) ^ 2)
        (uniformSphereMeasure (Euc ι)) := ((continuous_pow 2).comp (cont_coord i)).aemeasurable
    rw [show (∫ u : Sphere (Euc ι), ((u : Euc ι) i) ^ 4 ∂uniformSphereMeasure (Euc ι)) =
          ∫ t : ℝ, t ^ 2 ∂(uniformSphereMeasure (Euc ι)).map
            (fun u : Sphere (Euc ι) ↦ ((u : Euc ι) i) ^ 2) by
        rw [integral_map hm (continuous_pow 2).aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by dsimp only; ring),
      TauCeti.Probability.map_sq_eval_uniformSphereMeasure i,
      TauCeti.Probability.integral_pow_betaMeasure_eq_prod (by norm_num) (by linarith) 2,
      Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, Nat.cast_one]; field_simp [show (Fintype.card ι : ℝ) ≠ 0 by
      linarith, show (Fintype.card ι : ℝ) + 2 ≠ 0 by linarith]; ring

/-- Off-diagonal coordinate fourth moment: `∫ u_i ^ 2 * u_j ^ 2 = 1 / (d * (d + 2))`. -/
theorem integral_coord_sq_mul_sq_uniformSphereMeasure {ι : Type*} [Fintype ι]
    {i j : ι} (hij : i ≠ j) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ((u : EuclideanSpace ℝ ι) i) ^ 2 * ((u : EuclideanSpace ℝ ι) j) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  classical
  have : Nontrivial ι := ⟨⟨i, j, hij⟩⟩
  have hd : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
  let g (s : ι) : Sphere (Euc ι) → ℝ := fun u ↦ ((u : Euc ι) i) ^ 2 * ((u : Euc ι) s) ^ 2
  have hg (s : ι) : Continuous (g s) := ((cont_coord i).pow 2).mul ((cont_coord s).pow 2)
  have hswap (r : ι) (hri : r ≠ i) :
      ∫ u, g r u ∂uniformSphereMeasure (Euc ι) = ∫ u, g j u ∂uniformSphereMeasure (Euc ι) := by
    let τ : Equiv.Perm ι := Equiv.swap j r
    rw [sphere_map_int (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ τ) (hg r)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hτi : τ.symm i = i := by
      rw [Equiv.symm_swap]; exact Equiv.swap_apply_of_ne_of_ne hij hri.symm
    have hτr : τ.symm r = j := by rw [Equiv.symm_swap]; exact Equiv.swap_apply_right j r
    simp [g, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, hτi, hτr]
  have hsum : ∑ r : ι, ∫ u, g r u ∂uniformSphereMeasure (Euc ι) = 1 / (Fintype.card ι : ℝ) := by
    rw [← integral_finsetSum _ fun r _ ↦ integrable_continuous_uniformSphereMeasure (hg r),
      show (∫ u : Sphere (Euc ι), ∑ r : ι, g r u ∂uniformSphereMeasure (Euc ι)) =
        ∫ u : Sphere (Euc ι), ((u : Euc ι) i) ^ 2 ∂uniformSphereMeasure (Euc ι) from
        integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [g]; rw [← Finset.mul_sum, sphere_sum_sq u, mul_one]),
      integral_coord_sq_uniformSphereMeasure]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    show (fun u : Sphere (Euc ι) ↦ g i u) = fun u : Sphere (Euc ι) ↦ ((u : Euc ι) i) ^ 4 from
      funext fun _ ↦ by dsimp [g]; ring,
    integral_coord_pow_four_uniformSphereMeasure,
    Finset.sum_congr rfl fun r hr ↦ hswap r (Finset.ne_of_mem_erase hr), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_of_lt (Fintype.one_lt_card (α := ι))), Nat.cast_one] at hsum
  apply mul_left_cancel₀ (show (Fintype.card ι : ℝ) - 1 ≠ 0 by linarith)
  rw [show ((Fintype.card ι : ℝ) - 1) * ∫ u, g j u ∂uniformSphereMeasure (Euc ι) =
      1 / (Fintype.card ι : ℝ) - 3 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) by
      linarith]
  field_simp [show (Fintype.card ι : ℝ) ≠ 0 by linarith,
    show (Fintype.card ι : ℝ) + 2 ≠ 0 by linarith]; ring

private lemma four_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k l : ι} (m : ι)
    (hodd : ∀ x : ι → ℝ, (if i = m then -x i else x i) * (if j = m then -x j else x j) *
      (if k = m then -x k else x k) * (if l = m then -x l else x l) = -(x i * x j * x k * x l)) :
    ∫ u : Sphere (Euc ι), (u : Euc ι) i * (u : Euc ι) j * (u : Euc ι) k * (u : Euc ι) l
        ∂uniformSphereMeasure (Euc ι) = 0 := by
  let f : Euc ι ≃ₗᵢ[ℝ] Euc ι := LinearIsometryEquiv.piLpCongrRight 2 fun r : ι ↦
    if r = m then LinearIsometryEquiv.neg ℝ (E := ℝ) else LinearIsometryEquiv.refl ℝ ℝ
  let g : Sphere (Euc ι) → ℝ :=
    fun u ↦ (u : Euc ι) i * (u : Euc ι) j * (u : Euc ι) k * (u : Euc ι) l
  have hg : Continuous g :=
    (((cont_coord i).mul (cont_coord j)).mul (cont_coord k)).mul (cont_coord l)
  have hneg :
      (∫ u, g u ∂uniformSphereMeasure (Euc ι)) = -(∫ u, g u ∂uniformSphereMeasure (Euc ι)) := by
    conv_lhs => rw [sphere_map_int f hg]
    rw [← integral_neg]; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hc (r : ι) : ((Subtype.map f (fun _ hx ↦ by simpa using hx) u : Sphere (Euc ι)) : Euc ι)
        r = if r = m then -((u : Euc ι) r) else (u : Euc ι) r := by
      by_cases hrm : r = m <;> simp [f, hrm, LinearIsometryEquiv.piLpCongrRight_apply]
    dsimp only [g]; rw [hc i, hc j, hc k, hc l]; exact hodd (u : Euc ι)
  linarith

private lemma four_pair {ι : Type*} [Fintype ι] {i j k l a b : ι}
    (hab : a ≠ b) (hpt : ∀ x : ι → ℝ, x i * x j * x k * x l = x a ^ 2 * x b ^ 2) :
    ∫ u : Sphere (Euc ι), (u : Euc ι) i * (u : Euc ι) j * (u : Euc ι) k * (u : Euc ι) l
        ∂uniformSphereMeasure (Euc ι) =
      1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun u : Sphere (Euc ι) ↦ hpt (u : Euc ι)),
    integral_coord_sq_mul_sq_uniformSphereMeasure hab]

/-- Isotropic fourth-moment tensor: `∫ u_i * u_j * u_k * u_l` equals
`(δ_{ij} δ_{kl} + δ_{ik} δ_{jl} + δ_{il} δ_{jk}) / (d * (d + 2))`. -/
theorem integral_four_coords_uniformSphereMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k l : ι) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (u : EuclideanSpace ℝ ι) i * (u : EuclideanSpace ℝ ι) j *
        (u : EuclideanSpace ℝ ι) k * (u : EuclideanSpace ℝ ι) l
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ((if i = j ∧ k = l then (1 : ℝ) else 0) + (if i = k ∧ j = l then (1 : ℝ) else 0) +
        (if i = l ∧ j = k then (1 : ℝ) else 0)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  by_cases hij : i = j <;> [subst hij; skip]
  · by_cases hkl : k = l <;> [subst hkl; skip]
    · by_cases hik : i = k <;> [subst hik; skip]
      · rw [show (fun u : Sphere (Euc ι) ↦ (u : Euc ι) i * (u : Euc ι) i * (u : Euc ι) i *
            (u : Euc ι) i) = fun u : Sphere (Euc ι) ↦ ((u : Euc ι) i) ^ 4 from funext fun _ ↦
            by ring, integral_coord_pow_four_uniformSphereMeasure]; norm_num
      · rw [four_pair hik fun _ ↦ by ring]; simp [hik]
    · by_cases hik : i = k <;> [subst hik; skip]
      · rw [four_zero l fun _ ↦ by simp only [hkl, ↓reduceIte]; ring]; simp [hkl]
      · rw [four_zero k fun _ ↦ by simp only [hik, Ne.symm hkl, ↓reduceIte]; ring]
        simp [hik, hkl]
  · by_cases hik : i = k <;> [subst hik; skip]
    · by_cases hjl : j = l <;> [subst hjl; skip]
      · rw [four_pair hij fun _ ↦ by ring]; simp [hij, Ne.symm hij]
      · rw [four_zero j fun _ ↦ by simp only [hij, Ne.symm hjl, ↓reduceIte]; ring]
        simp [hij, Ne.symm hij, hjl]
    · by_cases hil : i = l <;> [subst hil; skip]
      · by_cases hjk : j = k <;> [subst hjk; skip]
        · rw [four_pair hij fun _ ↦ by ring]; simp [hij]
        · rw [four_zero j fun _ ↦ by simp only [hij, Ne.symm hjk, ↓reduceIte]; ring]
          simp [hij, hik, hjk]
      · rw [four_zero i (fun _ ↦ by
            simp only [Ne.symm hij, Ne.symm hik, Ne.symm hil, ↓reduceIte]; ring)]
        simp [hij, hik, hil]

end CoordinateFourthMoments

/-! ### Quadratic–Outer Fourth-Moment Identities and Spherical Hessian Estimators -/
section QuadraticOuter

/-- Entrywise fourth-moment identity for `⟪u, M.toEuclideanLin u⟫ * (u a * u b)`. -/
theorem integral_quadratic_mul_coord_mul_coord_uniformSphereMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (a b : ι) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪(u : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M (u : EuclideanSpace ℝ ι)⟫ *
        ((u : EuclideanSpace ℝ ι) a * (u : EuclideanSpace ℝ ι) b)
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      (M a b + M b a + if a = b then M.trace else 0) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  let μ := uniformSphereMeasure (Euc ι)
  have hint (i j : ι) : Integrable (fun u : Sphere (Euc ι) ↦
      M i j * ((u : Euc ι) i * (u : Euc ι) j * (u : Euc ι) a * (u : Euc ι) b)) μ :=
    integrable_continuous_uniformSphereMeasure (continuous_const.mul
      ((((cont_coord i).mul (cont_coord j)).mul (cont_coord a)).mul (cont_coord b)))
  rw [show (∫ u, ⟪(u : Euc ι), Matrix.toEuclideanLin M (u : Euc ι)⟫ *
        ((u : Euc ι) a * (u : Euc ι) b) ∂μ) =
      ∫ u, ∑ i, ∑ j, M i j * ((u : Euc ι) i * (u : Euc ι) j * (u : Euc ι) a * (u : Euc ι) b) ∂μ
      from integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [quad_eq_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  have hrow (i : ι) : (∫ u, ∑ j, M i j * ((u : Euc ι) i * (u : Euc ι) j * (u : Euc ι) a *
      (u : Euc ι) b) ∂μ) = ∑ j, M i j * (((if i = j ∧ a = b then (1 : ℝ) else 0) +
      (if i = a ∧ j = b then (1 : ℝ) else 0) + (if i = b ∧ j = a then (1 : ℝ) else 0)) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) := by
    rw [integral_finsetSum _ fun j _ ↦ hint i j]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, integral_four_coords_uniformSphereMeasure]
  simp_rw [hrow, ← mul_div_assoc, ← Finset.sum_div]; congr 1
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : ι, ∑ j : ι, M i j * (if i = j ∧ a = b then (1 : ℝ) else 0)) =
      if a = b then M.trace else 0 := by by_cases hab : a = b <;> simp [hab, Matrix.trace]
  have hdelta (c d : ι) : (∑ i : ι, ∑ j : ι, M i j * (if i = c ∧ j = d then (1 : ℝ) else 0)) =
      M c d := by simp only [mul_ite, mul_one, mul_zero, ite_and]; simp
  rw [h1, hdelta a b, hdelta b a]; ring

/-- Centered entrywise fourth-moment identity: cancels the `M.trace` term. -/
theorem integral_quadratic_mul_centeredCoord_uniformSphereMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (a b : ι) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪(u : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M (u : EuclideanSpace ℝ ι)⟫ *
        ((u : EuclideanSpace ℝ ι) a * (u : EuclideanSpace ℝ ι) b -
          if a = b then 1 / ((Fintype.card ι : ℝ) + 2) else 0)
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      (M a b + M b a) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  have : Nonempty ι := ⟨a⟩
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let k : ℝ := if a = b then 1 / ((Fintype.card ι : ℝ) + 2) else 0
  let f : Sphere (Euc ι) → ℝ :=
    fun u ↦ ⟪(u : Euc ι), Matrix.toEuclideanLin M (u : Euc ι)⟫ * ((u : Euc ι) a * (u : Euc ι) b)
  let g : Sphere (Euc ι) → ℝ := fun u ↦ ⟪(u : Euc ι), Matrix.toEuclideanLin M (u : Euc ι)⟫ * k
  simp_rw [mul_sub]; rw [integral_sub (f := f) (g := g)
    (integrable_continuous_uniformSphereMeasure ((cont_quad M).mul ((cont_coord a).mul
      (cont_coord b))))
    (integrable_continuous_uniformSphereMeasure ((cont_quad M).mul continuous_const))]
  dsimp only [f, g]; rw [integral_quadratic_mul_coord_mul_coord_uniformSphereMeasure,
    integral_mul_const, integral_quadratic_uniformSphereMeasure]
  by_cases hab : a = b
  · simp only [k, hab, ↓reduceIte]
    field_simp [hpos.ne', show (Fintype.card ι : ℝ) + 2 ≠ 0 by linarith]; ring
  · simp [k, hab]

/-- Matrix-valued fourth-moment identity:
`∫ ⟪u, M u⟫ • (u uᵀ) ∂uniformSphereMeasure = (1 / (d * (d + 2))) • ((M + Mᵀ) + M.trace • 1)`. -/
theorem integral_quadratic_smul_outer_uniformSphereMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪(u : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M (u : EuclideanSpace ℝ ι)⟫ •
        Matrix.of (fun i j ↦ (u : EuclideanSpace ℝ ι) i * (u : EuclideanSpace ℝ ι) j)
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι)) =
      (1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) •
        ((M + Mᵀ) + M.trace • (1 : Matrix ι ι ℝ)) := by
  let F : Sphere (Euc ι) → Matrix ι ι ℝ := fun u ↦
    ⟪(u : Euc ι), Matrix.toEuclideanLin M (u : Euc ι)⟫ •
      Matrix.of fun i j ↦ (u : Euc ι) i * (u : Euc ι) j
  ext a b; rw [eval_int (F := F) (integrable_continuous_uniformSphereMeasure
    ((cont_quad M).smul cont_outer)) a b]
  simp only [F, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    integral_quadratic_mul_coord_mul_coord_uniformSphereMeasure,
    Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hab : a = b <;> simp [hab, div_eq_inv_mul]

/-- Centered spherical Hessian-estimator fourth-moment identity. -/
theorem integral_quadratic_smul_centeredOuter_uniformSphereMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪(u : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M (u : EuclideanSpace ℝ ι)⟫ •
        (Matrix.of (fun i j ↦ (u : EuclideanSpace ℝ ι) i * (u : EuclideanSpace ℝ ι) j) -
          (1 / ((Fintype.card ι : ℝ) + 2)) • (1 : Matrix ι ι ℝ))
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι)) =
      (1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) • (M + Mᵀ) := by
  let C : Matrix ι ι ℝ := (1 / ((Fintype.card ι : ℝ) + 2)) • (1 : Matrix ι ι ℝ)
  let F : Sphere (Euc ι) → Matrix ι ι ℝ := fun u ↦
    ⟪(u : Euc ι), Matrix.toEuclideanLin M (u : Euc ι)⟫ •
      ((Matrix.of fun i j ↦ (u : Euc ι) i * (u : Euc ι) j) - C)
  ext a b; rw [eval_int (F := F) (integrable_continuous_uniformSphereMeasure
    ((cont_quad M).smul (cont_outer.sub (continuous_const (y := C))))) a b]
  rw [show (fun u ↦ F u a b) = fun u : Sphere (Euc ι) ↦
      ⟪(u : Euc ι), Matrix.toEuclideanLin M (u : Euc ι)⟫ *
        ((u : Euc ι) a * (u : Euc ι) b - if a = b then 1 / ((Fintype.card ι : ℝ) + 2) else 0)
      from funext fun u ↦ by by_cases hab : a = b <;> simp [F, C, hab],
    integral_quadratic_mul_centeredCoord_uniformSphereMeasure]; simp [div_eq_inv_mul]

/-- `HasLaw` wrapper for `integral_quadratic_smul_outer_uniformSphereMeasure`. -/
theorem HasLaw.integral_quadratic_smul_outer_uniformSphereMeasure {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {U : Ω → Metric.sphere (0 : EuclideanSpace ℝ ι) 1}
    (hU : HasLaw U (uniformSphereMeasure (EuclideanSpace ℝ ι)) P) (M : Matrix ι ι ℝ) :
    (∫ ω, ⟪(U ω : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M (U ω : EuclideanSpace ℝ ι)⟫ •
      Matrix.of (fun i j ↦ (U ω : EuclideanSpace ℝ ι) i * (U ω : EuclideanSpace ℝ ι) j) ∂P) =
      (1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) •
        ((M + Mᵀ) + M.trace • (1 : Matrix ι ι ℝ)) :=
  (hU.integral_comp ((cont_quad M).smul cont_outer).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_quadratic_smul_outer_uniformSphereMeasure M)

/-- `HasLaw` wrapper for `integral_quadratic_smul_centeredOuter_uniformSphereMeasure`. -/
theorem HasLaw.integral_quadratic_smul_centeredOuter_uniformSphereMeasure {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {U : Ω → Metric.sphere (0 : EuclideanSpace ℝ ι) 1}
    (hU : HasLaw U (uniformSphereMeasure (EuclideanSpace ℝ ι)) P) (M : Matrix ι ι ℝ) :
    (∫ ω, ⟪(U ω : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M (U ω : EuclideanSpace ℝ ι)⟫ •
      (Matrix.of (fun i j ↦ (U ω : EuclideanSpace ℝ ι) i * (U ω : EuclideanSpace ℝ ι) j) -
        (1 / ((Fintype.card ι : ℝ) + 2)) • (1 : Matrix ι ι ℝ)) ∂P) =
      (1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) • (M + Mᵀ) :=
  (hU.integral_comp
    ((cont_quad M).smul (cont_outer.sub continuous_const)).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_quadratic_smul_centeredOuter_uniformSphereMeasure M)

end QuadraticOuter

/-! ### Subspace-Sphere Moments and Orthogonal-Complement Projections -/
section SubspaceSphere

private lemma euc_sum_apply {ι κ : Type*} [Fintype κ] (x : κ → Euc ι) (i : ι) :
    (∑ r : κ, x r) i = ∑ r : κ, x r i := map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) i) x Finset.univ

private def subMat {ι : Type*} [Fintype ι] (W : Submodule ℝ (Euc ι)) :
    Matrix ι (Fin (Module.finrank ℝ W)) ℝ :=
  Matrix.of fun i r ↦ (((stdOrthonormalBasis ℝ W) r : W) : Euc ι) i

private lemma subMat_mul_t {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Submodule ℝ (Euc ι)) :
    subMat W * (subMat W)ᵀ = Matrix.toEuclideanLin.symm W.starProjection.toLinearMap := by
  apply Matrix.toEuclideanLin.injective; rw [LinearEquiv.apply_symm_apply]; ext x i
  let b := stdOrthonormalBasis ℝ W
  have hsum : W.starProjection x =
      ∑ r : Fin (Module.finrank ℝ W), ⟪((b r : W) : Euc ι), x⟫ • ((b r : W) : Euc ι) := by
    rw [OrthonormalBasis.starProjection_eq_sum_rankOne b, sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [InnerProductSpace.rankOne_apply]
  rw [ContinuousLinearMap.coe_coe, hsum, euc_sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Matrix.ofLp_toLpLin, mulVec, Matrix.mul_apply, Matrix.transpose_apply, subMat,
    Matrix.of_apply, b]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma cont_subQuad {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Submodule ℝ (Euc ι))
    (M : Matrix ι ι ℝ) : Continuous fun u : Sphere W ↦
      ⟪((u : W) : Euc ι), Matrix.toEuclideanLin M ((u : W) : Euc ι)⟫ :=
  let h := W.subtypeL.continuous.comp continuous_subtypeVal
  h.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp h)

private lemma cont_subOuter {ι : Type*} [Fintype ι] (W : Submodule ℝ (Euc ι)) :
    Continuous fun u : Sphere W ↦ Matrix.of fun i j ↦ ((u : W) : Euc ι) i * ((u : W) : Euc ι) j :=
  let h := W.subtypeL.continuous.comp continuous_subtypeVal
  continuous_pi fun i ↦ continuous_pi fun j ↦ ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp
    h).mul ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).comp h)

private lemma subspace_pullback {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (W : Submodule ℝ (Euc ι)) {Φ : Euc ι → F}
    (hΦ : Continuous fun u : Sphere W ↦ Φ ((u : W) : Euc ι)) :
    ∫ u : Sphere W, Φ ((u : W) : Euc ι) ∂uniformSphereMeasure W =
      ∫ z : Sphere (Euc (Fin (Module.finrank ℝ W))),
        Φ ((subMat W).toEuclideanLin (z : Euc (Fin (Module.finrank ℝ W))))
          ∂uniformSphereMeasure (Euc (Fin (Module.finrank ℝ W))) := by
  let b := stdOrthonormalBasis ℝ W; let f := b.repr.symm
  rw [← f.map_uniformSphereMeasure,
    integral_map (f.continuous.measurable.subtype_map _).aemeasurable hΦ.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ congr_arg Φ ?_)
  have hrepr : ((b.repr.symm (z : Euc _) : W) : Euc ι) =
      ∑ r : Fin (Module.finrank ℝ W), (z : Euc _) r • ((b r : W) : Euc ι) := by
    have h1 := b.sum_repr (b.repr.symm (z : Euc _))
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    simpa only [W.coe_subtype, map_sum, map_smul] using congr_arg W.subtype h1.symm
  ext i; change ((b.repr.symm (z : Euc _) : W) : Euc ι) i = ((subMat W).toEuclideanLin _) i
  rw [hrepr, euc_sum_apply]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.ofLp_toLpLin, mulVec,
    dotProduct, subMat, Matrix.of_apply, b]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Expected quadratic form `u ↦ ⟪u, M.toEuclideanLin u⟫` over the unit sphere of `W`. -/
theorem integral_subspaceSphere_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) [Nontrivial W] (M : Matrix ι ι ℝ) :
    ∫ u : Metric.sphere (0 : W) 1,
      ⟪((u : W) : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M ((u : W) : EuclideanSpace ℝ ι)⟫
        ∂uniformSphereMeasure W =
      (M * Matrix.toEuclideanLin.symm W.starProjection.toLinearMap).trace /
        (Module.finrank ℝ W : ℝ) := by
  have : Nonempty (Fin (Module.finrank ℝ W)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let V := subMat W
  rw [subspace_pullback W (Φ := fun x ↦ ⟪x, Matrix.toEuclideanLin M x⟫) (cont_subQuad W M),
    show (fun z : Sphere (Euc (Fin (Module.finrank ℝ W))) ↦
      ⟪V.toEuclideanLin (z : Euc _), Matrix.toEuclideanLin M (V.toEuclideanLin (z : Euc _))⟫) =
      fun z : Sphere (Euc (Fin (Module.finrank ℝ W))) ↦
        ⟪(z : Euc _), Matrix.toEuclideanLin (Vᵀ * M * V) (z : Euc _)⟫ from funext fun z ↦ by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.inner_toEuclideanLin_toEuclideanLin V M _,
    integral_quadratic_uniformSphereMeasure, Fintype.card_fin]
  congr 1; rw [Matrix.mul_assoc, Matrix.trace_mul_comm Vᵀ (M * V), Matrix.mul_assoc, subMat_mul_t]

/-- Uncentered matrix-valued fourth-moment identity on the unit sphere of `W`. -/
theorem integral_subspaceSphere_quadratic_smul_outer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) [Nontrivial W] (M : Matrix ι ι ℝ) :
    (∫ u : Metric.sphere (0 : W) 1,
      ⟪((u : W) : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M ((u : W) : EuclideanSpace ℝ ι)⟫ •
        Matrix.of (fun i j ↦
          ((u : W) : EuclideanSpace ℝ ι) i * ((u : W) : EuclideanSpace ℝ ι) j)
          ∂uniformSphereMeasure W) =
      (1 / ((Module.finrank ℝ W : ℝ) * ((Module.finrank ℝ W : ℝ) + 2))) •
        (Matrix.toEuclideanLin.symm W.starProjection.toLinearMap * (M + Mᵀ) *
          Matrix.toEuclideanLin.symm W.starProjection.toLinearMap +
          (M * Matrix.toEuclideanLin.symm W.starProjection.toLinearMap).trace •
            Matrix.toEuclideanLin.symm W.starProjection.toLinearMap) := by
  have : Nonempty (Fin (Module.finrank ℝ W)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let V := subMat W; let P := Matrix.toEuclideanLin.symm W.starProjection.toLinearMap
  have hVV : V * Vᵀ = P := subMat_mul_t W
  let congCLM : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ →L[ℝ]
      Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ V * B * Vᵀ, map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul],
      map_smul' := fun c A ↦ by simp [Matrix.smul_mul] }
  rw [subspace_pullback W (Φ := fun x ↦ ⟪x, Matrix.toEuclideanLin M x⟫ •
    Matrix.of fun i j ↦ x i * x j) ((cont_subQuad W M).smul (cont_subOuter W))]
  have houter (z : Euc (Fin (Module.finrank ℝ W))) : Matrix.of (fun i j ↦
      (V.toEuclideanLin z) i * (V.toEuclideanLin z) j) =
      congCLM (Matrix.of fun r s ↦ z r * z s) := by
    ext i j; simp only [congCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.of_apply, Matrix.ofLp_toLpLin, mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let φ : Sphere (Euc (Fin (Module.finrank ℝ W))) →
      Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ := fun z ↦
    ⟪(z : Euc _), Matrix.toEuclideanLin (Vᵀ * M * V) (z : Euc _)⟫ •
      Matrix.of fun r s ↦ (z : Euc _) r * (z : Euc _) s
  rw [show (fun z : Sphere (Euc (Fin (Module.finrank ℝ W))) ↦
      ⟪V.toEuclideanLin (z : Euc _), Matrix.toEuclideanLin M (V.toEuclideanLin (z : Euc _))⟫ •
        Matrix.of fun i j ↦ (V.toEuclideanLin (z : Euc _)) i * (V.toEuclideanLin (z : Euc _)) j) =
      fun z ↦ congCLM (φ z) from funext fun z ↦ by
        rw [show ⟪V.toEuclideanLin (z : Euc _),
            Matrix.toEuclideanLin M (V.toEuclideanLin (z : Euc _))⟫ =
            ⟪(z : Euc _), Matrix.toEuclideanLin (Vᵀ * M * V) (z : Euc _)⟫ by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
              Matrix.inner_toEuclideanLin_toEuclideanLin V M _, houter, map_smul],
    congCLM.integral_comp_comm (φ := φ) (integrable_continuous_uniformSphereMeasure
      ((cont_quad (Vᵀ * M * V)).smul cont_outer)),
    integral_quadratic_smul_outer_uniformSphereMeasure, Fintype.card_fin, map_smul]; congr 1
  have htr : (Vᵀ * M * V).trace = (M * P).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Vᵀ (M * V), Matrix.mul_assoc, hVV]
  simp only [congCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [htr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  have h1 : V * (Vᵀ * M * V) * Vᵀ = P * M * P := by simp only [Matrix.mul_assoc, ← hVV]
  have h2 : V * (Vᵀ * Mᵀ * V) * Vᵀ = P * Mᵀ * P := by simp only [Matrix.mul_assoc, ← hVV]
  have h3 : V * ((M * P).trace • (1 : Matrix (Fin (Module.finrank ℝ W))
      (Fin (Module.finrank ℝ W)) ℝ)) * Vᵀ = (M * P).trace • P := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
  simp only [← Matrix.mul_assoc] at h1 h2 ⊢; rw [h1, h2, h3, ← Matrix.add_mul, ← Matrix.mul_add,
    Matrix.mul_assoc]

/-- Centered matrix-valued fourth-moment identity on the unit sphere of `W`. -/
theorem integral_subspaceSphere_quadratic_smul_centeredOuter {ι : Type*} [Fintype ι]
    [DecidableEq ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)) [Nontrivial W] (M : Matrix ι ι ℝ) :
    (∫ u : Metric.sphere (0 : W) 1,
      ⟪((u : W) : EuclideanSpace ℝ ι), Matrix.toEuclideanLin M ((u : W) : EuclideanSpace ℝ ι)⟫ •
        (Matrix.of (fun i j ↦
          ((u : W) : EuclideanSpace ℝ ι) i * ((u : W) : EuclideanSpace ℝ ι) j) -
          (1 / ((Module.finrank ℝ W : ℝ) + 2)) •
            Matrix.toEuclideanLin.symm W.starProjection.toLinearMap)
          ∂uniformSphereMeasure W) =
      (1 / ((Module.finrank ℝ W : ℝ) * ((Module.finrank ℝ W : ℝ) + 2))) •
        (Matrix.toEuclideanLin.symm W.starProjection.toLinearMap * (M + Mᵀ) *
          Matrix.toEuclideanLin.symm W.starProjection.toLinearMap) := by
  let P := Matrix.toEuclideanLin.symm W.starProjection.toLinearMap
  let f : Sphere W → Matrix ι ι ℝ := fun u ↦ ⟪((u : W) : Euc ι), Matrix.toEuclideanLin M
    ((u : W) : Euc ι)⟫ • Matrix.of fun i j ↦ ((u : W) : Euc ι) i * ((u : W) : Euc ι) j
  let g : Sphere W → Matrix ι ι ℝ := fun u ↦ ⟪((u : W) : Euc ι), Matrix.toEuclideanLin M
    ((u : W) : Euc ι)⟫ • ((1 / ((Module.finrank ℝ W : ℝ) + 2)) • P)
  simp_rw [smul_sub]; rw [integral_sub (f := f) (g := g)
      (integrable_continuous_uniformSphereMeasure ((cont_subQuad W M).smul (cont_subOuter W)))
      (integrable_continuous_uniformSphereMeasure ((cont_subQuad W M).smul continuous_const))]
  dsimp only [f, g]; rw [integral_subspaceSphere_quadratic_smul_outer, integral_smul_const,
    integral_subspaceSphere_quadratic, smul_add, smul_smul, smul_smul,
    show 1 / ((Module.finrank ℝ W : ℝ) * ((Module.finrank ℝ W : ℝ) + 2)) * (M * P).trace =
      (M * P).trace / (Module.finrank ℝ W : ℝ) * (1 / ((Module.finrank ℝ W : ℝ) + 2)) by
      field_simp [(Nat.cast_pos.mpr Module.finrank_pos).ne',
        show (Module.finrank ℝ W : ℝ) + 2 ≠ 0 by positivity], add_sub_cancel_right]

/-- Centered fourth-moment identity on the unit sphere of `(Submodule.span ℝ {v})ᗮ`. -/
theorem integral_orthogonalSphere_quadratic_smul_centeredOuter {ι : Type*} [Fintype ι]
    [DecidableEq ι] {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) (hd : 2 ≤ Fintype.card ι)
    (M : Matrix ι ι ℝ) :
    (∫ u : Metric.sphere (0 : (Submodule.span ℝ {v})ᗮ) 1,
      ⟪((u : (Submodule.span ℝ {v})ᗮ) : EuclideanSpace ℝ ι),
        Matrix.toEuclideanLin M ((u : (Submodule.span ℝ {v})ᗮ) : EuclideanSpace ℝ ι)⟫ •
        (Matrix.of (fun i j ↦
          ((u : (Submodule.span ℝ {v})ᗮ) : EuclideanSpace ℝ ι) i *
            ((u : (Submodule.span ℝ {v})ᗮ) : EuclideanSpace ℝ ι) j) -
          (1 / ((Fintype.card ι : ℝ) + 1)) • (1 - Matrix.of fun i j ↦ v i * v j))
          ∂uniformSphereMeasure (Submodule.span ℝ {v})ᗮ) =
      (1 / (((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) + 1))) •
        ((1 - Matrix.of fun i j ↦ v i * v j) * (M + Mᵀ) *
          (1 - Matrix.of fun i j ↦ v i * v j)) := by
  let W : Submodule ℝ (Euc ι) := (Submodule.span ℝ {v})ᗮ
  have hdim : Module.finrank ℝ W = Fintype.card ι - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
    rw [finrank_span_singleton (fun h ↦ by simp [h] at hv), finrank_euclideanSpace] at hsum
    change Module.finrank ℝ (Submodule.span ℝ {v})ᗮ = Fintype.card ι - 1; omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
  have hproj : Matrix.toEuclideanLin.symm W.starProjection.toLinearMap =
      1 - Matrix.of fun i j ↦ v i * v j := by
    apply Matrix.toEuclideanLin.injective; rw [LinearEquiv.apply_symm_apply]; ext x i
    rw [ContinuousLinearMap.coe_coe, Submodule.starProjection_orthogonal_val x,
      Submodule.starProjection_unit_singleton (𝕜 := ℝ) hv x, map_sub, LinearMap.sub_apply]
    simp only [PiLp.sub_apply, Matrix.ofLp_toLpLin, Matrix.one_apply, Matrix.of_apply, mulVec,
      dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h := integral_subspaceSphere_quadratic_smul_centeredOuter W M
  rwa [hproj, show (Module.finrank ℝ W : ℝ) = (Fintype.card ι : ℝ) - 1 by
      rw [hdim, Nat.cast_sub (by omega), Nat.cast_one],
    show ((Fintype.card ι : ℝ) - 1) + 2 = (Fintype.card ι : ℝ) + 1 by ring] at h

end SubspaceSphere

/-! ### Three-Dimensional Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin 3)` for `M = 1 + 3 E_{0, 1}`. -/
example :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 3 else if i = j then 1 else 0
    M.trace = 3 ∧
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(u : EuclideanSpace ℝ (Fin 3)),
          Matrix.toEuclideanLin M (u : EuclideanSpace ℝ (Fin 3))⟫
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1) ∧
      ((∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(u : EuclideanSpace ℝ (Fin 3)),
          Matrix.toEuclideanLin M (u : EuclideanSpace ℝ (Fin 3))⟫ •
          (Matrix.of (fun i j ↦
            (u : EuclideanSpace ℝ (Fin 3)) i * (u : EuclideanSpace ℝ (Fin 3)) j) -
            (1 / 5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) = (1 / 15 : ℝ) • (M + Mᵀ)) ∧
      ((∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(u : EuclideanSpace ℝ (Fin 3)),
          Matrix.toEuclideanLin M (u : EuclideanSpace ℝ (Fin 3))⟫ •
          (Matrix.of (fun i j ↦
            (u : EuclideanSpace ℝ (Fin 3)) i * (u : EuclideanSpace ℝ (Fin 3)) j) -
            (1 / 5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≠ (2 / 15 : ℝ) • M) ∧
      ((∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(u : EuclideanSpace ℝ (Fin 3)),
          Matrix.toEuclideanLin M (u : EuclideanSpace ℝ (Fin 3))⟫ •
          (Matrix.of (fun i j ↦
            (u : EuclideanSpace ℝ (Fin 3)) i * (u : EuclideanSpace ℝ (Fin 3)) j) -
            (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≠ (1 / 15 : ℝ) • (M + Mᵀ)) := by
  intro M; let μ := uniformSphereMeasure (Euc (Fin 3))
  have htr : M.trace = 3 := by
    simp only [M, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.of_apply]; norm_num
  have hquad : ∫ u, ⟪(u : Euc (Fin 3)), Matrix.toEuclideanLin M (u : Euc (Fin 3))⟫ ∂μ = 1 := by
    rw [integral_quadratic_uniformSphereMeasure, htr, Fintype.card_fin]; norm_num
  have hcent : (∫ u, ⟪(u : Euc (Fin 3)), Matrix.toEuclideanLin M (u : Euc (Fin 3))⟫ •
      (Matrix.of (fun i j ↦ (u : Euc (Fin 3)) i * (u : Euc (Fin 3)) j) -
        (1 / 5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∂μ) = (1 / 15 : ℝ) • (M + Mᵀ) := by
    have h := integral_quadratic_smul_centeredOuter_uniformSphereMeasure M
    rw [Fintype.card_fin] at h; simpa only [show (1 : ℝ) / ((↑(3 : ℕ) : ℝ) + 2) = 1 / 5 by
      norm_num, show (1 : ℝ) / ((↑(3 : ℕ) : ℝ) * ((↑(3 : ℕ) : ℝ) + 2)) = 1 / 15 by norm_num]
      using h
  refine ⟨htr, hquad, hcent, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [hcent] at heq; have h01 := congr_fun (congr_fun heq 0) 1
    simp only [M, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
      smul_eq_mul] at h01; norm_num at h01
  · have h3 : (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 / 5 : ℝ) • 1 + (2 / 15 : ℝ) • 1 :=
      by rw [← add_smul]; norm_num
    let f1 : Sphere (Euc (Fin 3)) → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦
      ⟪(u : Euc (Fin 3)), Matrix.toEuclideanLin M (u : Euc (Fin 3))⟫ •
        (Matrix.of (fun i j ↦ (u : Euc (Fin 3)) i * (u : Euc (Fin 3)) j) -
          (1 / 5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    let f2 : Sphere (Euc (Fin 3)) → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦
      ⟪(u : Euc (Fin 3)), Matrix.toEuclideanLin M (u : Euc (Fin 3))⟫ •
        ((2 / 15 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    have hfun : (fun u : Sphere (Euc (Fin 3)) ↦
        ⟪(u : Euc (Fin 3)), Matrix.toEuclideanLin M (u : Euc (Fin 3))⟫ •
          (Matrix.of (fun i j ↦ (u : Euc (Fin 3)) i * (u : Euc (Fin 3)) j) -
            (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) = fun u ↦ f1 u - f2 u :=
      funext fun _ ↦ by dsimp [f1, f2]; rw [h3, ← sub_sub, smul_sub]
    rw [hfun, integral_sub (f := f1) (g := f2)
      (integrable_continuous_uniformSphereMeasure ((cont_quad M).smul (cont_outer.sub
        continuous_const)))
      (integrable_continuous_uniformSphereMeasure ((cont_quad M).smul continuous_const))] at heq
    dsimp only [f1, f2] at heq; rw [hcent, integral_smul_const, hquad, one_smul] at heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one] at h00; linarith
end Witnesses
end ProbabilityTheory
