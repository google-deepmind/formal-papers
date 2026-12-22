module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.UrysohnsLemma

/-!
# Operator-Theoretic Infrastructure for Hammerstein Integral Collocation

Reusable operator-theoretic infrastructure on topological and compact topological measure spaces
$D$ with the continuous-function space $C(D, \mathbb{R})$:

1. **Continuous-kernel Fredholm integral operators**: integration functional
   `IntegralEquation.integralFunctionalCLM`, continuity of parameter-dependent integrals
   `IntegralEquation.continuous_fredholmIntegral` on arbitrary compact topological spaces, and the
   Fredholm integral operator `IntegralEquation.fredholmIntegralCLM` with operator norm bounds.
2. **Discrete nodal quadrature operators**: nodal quadrature functional
   `IntegralEquation.quadratureFunctionalCLM` and quadrature integral operator
   `IntegralEquation.quadratureIntegralCLM` into $C(D, \mathbb{R})$, with factorization, norm
   bounds, and subspace invariance when kernel slices lie in $X_n \le C(D, \mathbb{R})$.
3. **Nemytskii superposition maps**: `IntegralEquation.nemytskiiMap` on $C(D, \mathbb{R})$, with
   compact-open continuity, uniform Lipschitz continuity, and uniform supremum bounds.
4. **Cardinal Lagrange bases and Lagrange projectors**: `IntegralEquation.IsCardinalLagrangeBasis`,
   `IntegralEquation.lagrangeProjectorCLM`, linear independence, node injectivity, idempotence,
   range identification, Lebesgue-constant norm bounds, and explicit nodal coordinate equivalences.
5. **Interpolatory projectors and Atkinson's characterization**:
   `IntegralEquation.IsInterpolatoryProjector`, basis-given uniqueness and equivalence without
   Hausdorff assumptions, and Atkinson's compact-Hausdorff characterization via Urysohn's lemma.
6. **Non-vacuity and non-tautology witnesses on `[0, 1]`**: explicit positive and negative
   witnesses for `IsCardinalLagrangeBasis` and `IsInterpolatoryProjector` on `Set.Icc (0 : ℝ) 1`.

## Main declarations

* `IntegralEquation.integralFunctionalCLM`, `IntegralEquation.integralFunctionalCLM_def`,
  `IntegralEquation.integralFunctionalCLM_apply`,
  `IntegralEquation.opNorm_integralFunctionalCLM_le`,
  `IntegralEquation.norm_integralFunctionalCLM_apply_le`.
* `IntegralEquation.continuous_fredholmIntegral`, `IntegralEquation.fredholmIntegralCLM`,
  `IntegralEquation.fredholmIntegralCLM_def`, `IntegralEquation.fredholmIntegralCLM_apply`,
  `IntegralEquation.fredholmIntegralCLM_apply_eq_integralFunctionalCLM`,
  `IntegralEquation.opNorm_fredholmIntegralCLM_le`,
  `IntegralEquation.norm_fredholmIntegralCLM_apply_le`.
* `IntegralEquation.quadratureFunctionalCLM`, `IntegralEquation.quadratureFunctionalCLM_def`,
  `IntegralEquation.quadratureFunctionalCLM_apply`,
  `IntegralEquation.opNorm_quadratureFunctionalCLM_le`,
  `IntegralEquation.norm_quadratureFunctionalCLM_apply_le`.
* `IntegralEquation.quadratureIntegralCLM`, `IntegralEquation.quadratureIntegralCLM_def`,
  `IntegralEquation.quadratureIntegralCLM_apply`,
  `IntegralEquation.quadratureIntegralCLM_apply_eq_quadratureFunctionalCLM`,
  `IntegralEquation.opNorm_quadratureIntegralCLM_le`,
  `IntegralEquation.norm_quadratureIntegralCLM_apply_le`,
  `IntegralEquation.quadratureIntegralCLM_mem_of_slices_mem`.
* `IntegralEquation.nemytskiiMap`, `IntegralEquation.nemytskiiMap_def`,
  `IntegralEquation.nemytskiiMap_apply`, `IntegralEquation.continuous_nemytskiiMap`,
  `IntegralEquation.lipschitzWith_nemytskiiMap`, `IntegralEquation.norm_nemytskiiMap_sub_le`,
  `IntegralEquation.norm_nemytskiiMap_le`.
* `IntegralEquation.IsCardinalLagrangeBasis`, `IntegralEquation.isCardinalLagrangeBasis_def`,
  `IntegralEquation.isCardinalLagrangeBasis_iff`,
  `IntegralEquation.IsCardinalLagrangeBasis.apply_self`,
  `IntegralEquation.IsCardinalLagrangeBasis.apply_of_ne`,
  `IntegralEquation.IsCardinalLagrangeBasis.apply_eq_ite`,
  `IntegralEquation.isCardinalLagrangeBasis_congr_equiv`,
  `IntegralEquation.IsCardinalLagrangeBasis.linearIndependent`,
  `IntegralEquation.IsCardinalLagrangeBasis.injective_nodes`.
* `IntegralEquation.lagrangeProjectorCLM`, `IntegralEquation.lagrangeProjectorCLM_def`,
  `IntegralEquation.lagrangeProjectorCLM_apply`,
  `IntegralEquation.lagrangeProjectorCLM_apply_eval`,
  `IntegralEquation.opNorm_lagrangeProjectorCLM_le_of_lebesgue`,
  `IntegralEquation.opNorm_lagrangeProjectorCLM_le`,
  `IntegralEquation.IsCardinalLagrangeBasis.lagrangeProjectorCLM_node`,
  `IntegralEquation.IsCardinalLagrangeBasis.lagrangeProjectorCLM_of_mem_span`,
  `IntegralEquation.IsCardinalLagrangeBasis.lagrangeProjectorCLM_comp_self`,
  `IntegralEquation.IsCardinalLagrangeBasis.range_lagrangeProjectorCLM`,
  `IntegralEquation.IsCardinalLagrangeBasis.nodalCoordLinearEquiv`,
  `IntegralEquation.IsCardinalLagrangeBasis.nodalCoordCLE`.
* `IntegralEquation.IsInterpolatoryProjector`, `IntegralEquation.isInterpolatoryProjector_def`,
  `IntegralEquation.isInterpolatoryProjector_iff`,
  `IntegralEquation.IsInterpolatoryProjector.mem_subspace`,
  `IntegralEquation.IsInterpolatoryProjector.apply_node`,
  `IntegralEquation.isInterpolatoryProjector_congr_equiv`,
  `IntegralEquation.isInterpolatoryProjector_lagrangeProjectorCLM`,
  `IntegralEquation.IsInterpolatoryProjector.eq_lagrangeProjectorCLM_of_basis`,
  `IntegralEquation.IsInterpolatoryProjector.eq_lagrangeProjectorCLM`,
  `IntegralEquation.IsInterpolatoryProjector.tfae_map_eq_zero_of_basis`,
  `IntegralEquation.IsInterpolatoryProjector.existsUnique_cardinalLagrangeBasis`,
  `IntegralEquation.IsInterpolatoryProjector.finrank_eq_card`,
  `IntegralEquation.IsInterpolatoryProjector.eq_self_of_mem`,
  `IntegralEquation.IsInterpolatoryProjector.comp_self`,
  `IntegralEquation.IsInterpolatoryProjector.range_eq`,
  `IntegralEquation.IsInterpolatoryProjector.map_eq_zero_iff_forall_apply_node`,
  `IntegralEquation.IsInterpolatoryProjector.map_eq_zero_iff_forall_node`,
  `IntegralEquation.IsInterpolatoryProjector.tfae_map_eq_zero`.
* Witnesses on `[0, 1]`: `IntegralEquation.isCardinalLagrangeBasis_unitIcc`,
  `IntegralEquation.not_isCardinalLagrangeBasis_unitIcc`,
  `IntegralEquation.isInterpolatoryProjector_unitIcc`,
  `IntegralEquation.not_isInterpolatoryProjector_unitIcc`.
-/

@[expose] public section

open MeasureTheory

namespace IntegralEquation

/-! ### Continuous-kernel Fredholm integral operators -/

section FredholmIntegral

variable {D : Type*} [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D]
  [OpensMeasurableSpace D] (μ : Measure D) [IsFiniteMeasure μ]

/-- Continuity of the parameter-dependent Fredholm integral `x ↦ ∫ y, w (x, y) * v y ∂μ` on an
arbitrary compact topological measure space `D` with finite measure `μ`. -/
theorem continuous_fredholmIntegral (w : C(D × D, ℝ)) (v : C(D, ℝ)) :
    Continuous (fun x : D ↦ ∫ y, w (x, y) * v y ∂μ) := by
  have hint : ∀ f : C(D, ℝ), Integrable f μ := fun f ↦
    ⟨f.continuous.measurable.aestronglyMeasurable,
      .of_bounded (.of_forall (ContinuousMap.norm_coe_le_norm f))⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  set M : ℝ := ‖v‖ * μ.real Set.univ + 1
  have hM_pos : 0 < M := by positivity
  set δ : ℝ := ε / M
  have hδ_pos : 0 < δ := div_pos hε hM_pos
  obtain ⟨U, hU_nhds, hU⟩ :=
    isCompact_univ.mem_uniformity_of_prod (f := fun x y ↦ w (x, y))
      w.continuous.continuousOn (Set.mem_univ x₀) (Metric.dist_mem_uniformity hδ_pos)
  rw [nhdsWithin_univ] at hU_nhds
  filter_upwards [hU_nhds] with x hx
  have hslice : ∀ z : D, Integrable (fun y ↦ w (z, y) * v y) μ := fun z ↦
    hint (w.comp ((ContinuousMap.const D z).prodMk (ContinuousMap.id D)) * v)
  rw [Real.dist_eq, ← integral_sub (hslice x) (hslice x₀)]
  have hsub : (fun y ↦ w (x, y) * v y - w (x₀, y) * v y) =
      fun y ↦ (w (x, y) - w (x₀, y)) * v y := funext fun y ↦ (sub_mul _ _ _).symm
  rw [hsub]
  calc |∫ y, (w (x, y) - w (x₀, y)) * v y ∂μ|
      = ‖∫ y, (w (x, y) - w (x₀, y)) * v y ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖(w (x, y) - w (x₀, y)) * v y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : D, δ * ‖v‖ ∂μ := by
        refine integral_mono ?_ (integrable_const _) fun y ↦ ?_
        · exact ((hslice x).sub (hslice x₀)).norm.congr
            (Filter.Eventually.of_forall fun y ↦ by simp [Pi.sub_apply, sub_mul])
        · rw [norm_mul]
          have hxy : ‖w (x, y) - w (x₀, y)‖ ≤ δ := by
            rw [← dist_eq_norm]; exact (hU x hx y (Set.mem_univ y)).le
          exact mul_le_mul hxy (ContinuousMap.norm_coe_le_norm v y) (norm_nonneg _) hδ_pos.le
    _ = δ * (‖v‖ * μ.real Set.univ) := by rw [integral_const, smul_eq_mul]; ring
    _ < δ * M := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Integration against a finite Borel-compatible measure `μ` on a compact space `D`, viewed as a
continuous linear functional `C(D, ℝ) →L[ℝ] ℝ`. -/
noncomputable def integralFunctionalCLM : C(D, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ y, v y ∂μ
      map_add' := fun u v ↦ integral_add
        ⟨u.continuous.measurable.aestronglyMeasurable,
          .of_bounded (.of_forall (ContinuousMap.norm_coe_le_norm u))⟩
        ⟨v.continuous.measurable.aestronglyMeasurable,
          .of_bounded (.of_forall (ContinuousMap.norm_coe_le_norm v))⟩
      map_smul' := fun c v ↦ by
        simpa [smul_eq_mul] using integral_const_mul c (fun y ↦ v y) (μ := μ) }
    (μ.real Set.univ)
    (fun v ↦ by
      have hv : Integrable v μ :=
        ⟨v.continuous.measurable.aestronglyMeasurable,
          .of_bounded (.of_forall (ContinuousMap.norm_coe_le_norm v))⟩
      calc ‖∫ y, v y ∂μ‖
          ≤ ∫ y, ‖v y‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : D, ‖v‖ ∂μ :=
            integral_mono hv.norm (integrable_const ‖v‖) (ContinuousMap.norm_coe_le_norm v)
        _ = μ.real Set.univ * ‖v‖ := by rw [integral_const, smul_eq_mul])

/-- Definitional formula for `IntegralEquation.integralFunctionalCLM`. -/
theorem integralFunctionalCLM_def :
    (integralFunctionalCLM μ : C(D, ℝ) → ℝ) = fun v ↦ ∫ y, v y ∂μ := rfl

@[simp, grind =]
theorem integralFunctionalCLM_apply (v : C(D, ℝ)) :
    integralFunctionalCLM μ v = ∫ y, v y ∂μ := rfl

/-- Operator norm bound: `‖integralFunctionalCLM μ‖ ≤ μ.real Set.univ`. -/
theorem opNorm_integralFunctionalCLM_le : ‖integralFunctionalCLM μ‖ ≤ μ.real Set.univ :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

/-- Pointwise norm bound: `‖integralFunctionalCLM μ v‖ ≤ μ.real Set.univ * ‖v‖`. -/
theorem norm_integralFunctionalCLM_apply_le (v : C(D, ℝ)) :
    ‖integralFunctionalCLM μ v‖ ≤ μ.real Set.univ * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (opNorm_integralFunctionalCLM_le μ) (norm_nonneg v))

/-- Continuous-kernel Fredholm integral operator `v ↦ (x ↦ ∫ y, w (x, y) * v y ∂μ)` on `C(D, ℝ)`
for a compact topological measure space `D` with finite measure `μ` and kernel `w : C(D × D, ℝ)`. -/
noncomputable def fredholmIntegralCLM (w : C(D × D, ℝ)) : C(D, ℝ) →L[ℝ] C(D, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun x ↦ ∫ y, w (x, y) * v y ∂μ, continuous_fredholmIntegral μ w v⟩
      map_add' := fun u v ↦ by
        ext x
        have hint : ∀ f : C(D, ℝ), Integrable (fun y ↦ w (x, y) * f y) μ := fun f ↦
          let g : C(D, ℝ) := w.comp ((ContinuousMap.const D x).prodMk (ContinuousMap.id D)) * f
          ⟨g.continuous.measurable.aestronglyMeasurable,
            .of_bounded (.of_forall (ContinuousMap.norm_coe_le_norm g))⟩
        simp only [ContinuousMap.coe_mk, add_apply, mul_add]
        exact integral_add (hint u) (hint v)
      map_smul' := fun c v ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm (w (x, _)) c]
        exact integral_const_mul c (fun y ↦ w (x, y) * v y) }
    (‖w‖ * μ.real Set.univ)
    (fun v ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
      have hslice : Integrable (fun y ↦ w (x, y) * v y) μ :=
        let g : C(D, ℝ) := w.comp ((ContinuousMap.const D x).prodMk (ContinuousMap.id D)) * v
        ⟨g.continuous.measurable.aestronglyMeasurable,
          .of_bounded (.of_forall (ContinuousMap.norm_coe_le_norm g))⟩
      calc ‖∫ y, w (x, y) * v y ∂μ‖
          ≤ ∫ y, ‖w (x, y) * v y‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : D, ‖w‖ * ‖v‖ ∂μ :=
            integral_mono hslice.norm (integrable_const _) fun y ↦ by
              rw [norm_mul]
              exact mul_le_mul (ContinuousMap.norm_coe_le_norm w (x, y))
                (ContinuousMap.norm_coe_le_norm v y) (norm_nonneg _) (norm_nonneg w)
        _ = ‖w‖ * μ.real Set.univ * ‖v‖ := by rw [integral_const, smul_eq_mul]; ring)

/-- Definitional formula for `IntegralEquation.fredholmIntegralCLM`. -/
theorem fredholmIntegralCLM_def (w : C(D × D, ℝ)) (v : C(D, ℝ)) :
    (fredholmIntegralCLM μ w v : D → ℝ) = fun x ↦ ∫ y, w (x, y) * v y ∂μ := rfl

@[simp, grind =]
theorem fredholmIntegralCLM_apply (w : C(D × D, ℝ)) (v : C(D, ℝ)) (x : D) :
    fredholmIntegralCLM μ w v x = ∫ y, w (x, y) * v y ∂μ := rfl

/-- Factorization of `fredholmIntegralCLM` through `integralFunctionalCLM`:
`(fredholmIntegralCLM μ w v) x = integralFunctionalCLM μ (w(x, ·) * v)`. -/
theorem fredholmIntegralCLM_apply_eq_integralFunctionalCLM (w : C(D × D, ℝ)) (v : C(D, ℝ))
    (x : D) :
    fredholmIntegralCLM μ w v x =
      integralFunctionalCLM μ
        (w.comp ((ContinuousMap.const D x).prodMk (ContinuousMap.id D)) * v) := rfl

/-- Operator norm bound: `‖fredholmIntegralCLM μ w‖ ≤ ‖w‖ * μ.real Set.univ`. -/
theorem opNorm_fredholmIntegralCLM_le (w : C(D × D, ℝ)) :
    ‖fredholmIntegralCLM μ w‖ ≤ ‖w‖ * μ.real Set.univ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg w) measureReal_nonneg) _

/-- Pointwise norm bound: `‖fredholmIntegralCLM μ w v‖ ≤ ‖w‖ * μ.real Set.univ * ‖v‖`. -/
theorem norm_fredholmIntegralCLM_apply_le (w : C(D × D, ℝ)) (v : C(D, ℝ)) :
    ‖fredholmIntegralCLM μ w v‖ ≤ ‖w‖ * μ.real Set.univ * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (opNorm_fredholmIntegralCLM_le μ w) (norm_nonneg v))

end FredholmIntegral

/-! ### Discrete nodal quadrature functionals and integral operators -/

section QuadratureOperators

variable {D ι : Type*} [TopologicalSpace D] [Fintype ι]

/-- Discrete nodal quadrature functional `v ↦ ∑ j, α j * v (x j)` as a continuous linear
functional `C(D, ℝ) →L[ℝ] ℝ` on any topological space `D`. -/
def quadratureFunctionalCLM (x : ι → D) (α : ι → ℝ) : C(D, ℝ) →L[ℝ] ℝ :=
  ∑ j, α j • ContinuousMap.evalCLM ℝ (x j)

/-- Definitional expansion of `IntegralEquation.quadratureFunctionalCLM`. -/
theorem quadratureFunctionalCLM_def (x : ι → D) (α : ι → ℝ) :
    quadratureFunctionalCLM x α = ∑ j, α j • ContinuousMap.evalCLM ℝ (x j) := rfl

@[simp, grind =]
theorem quadratureFunctionalCLM_apply (x : ι → D) (α : ι → ℝ) (v : C(D, ℝ)) :
    quadratureFunctionalCLM x α v = ∑ j, α j * v (x j) := by
  simp [quadratureFunctionalCLM]

/-- Operator norm bound on a compact space `D`: `‖quadratureFunctionalCLM x α‖ ≤ ∑ j, |α j|`. -/
theorem opNorm_quadratureFunctionalCLM_le [CompactSpace D] (x : ι → D) (α : ι → ℝ) :
    ‖quadratureFunctionalCLM x α‖ ≤ ∑ j, |α j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) fun v ↦ ?_
  rw [quadratureFunctionalCLM_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm v (x j)) (abs_nonneg _)

/-- Pointwise norm bound on a compact space `D`:
`‖quadratureFunctionalCLM x α v‖ ≤ (∑ j, |α j|) * ‖v‖`. -/
theorem norm_quadratureFunctionalCLM_apply_le [CompactSpace D] (x : ι → D) (α : ι → ℝ)
    (v : C(D, ℝ)) :
    ‖quadratureFunctionalCLM x α v‖ ≤ (∑ j, |α j|) * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (opNorm_quadratureFunctionalCLM_le x α) (norm_nonneg v))

/-- Discrete quadrature integral operator `v ↦ (z ↦ ∑ j, w (z, x j) * v (x j) * α j)` as a
continuous linear operator `C(D, ℝ) →L[ℝ] C(D, ℝ)`. -/
def quadratureIntegralCLM (x : ι → D) (α : ι → ℝ) (w : C(D × D, ℝ)) :
    C(D, ℝ) →L[ℝ] C(D, ℝ) :=
  ∑ j, (α j • ContinuousMap.evalCLM ℝ (x j)).smulRight
    (w.comp ((ContinuousMap.id D).prodMk (ContinuousMap.const D (x j))))

/-- Definitional expansion of `IntegralEquation.quadratureIntegralCLM`. -/
theorem quadratureIntegralCLM_def (x : ι → D) (α : ι → ℝ) (w : C(D × D, ℝ)) :
    quadratureIntegralCLM x α w =
      ∑ j, (α j • ContinuousMap.evalCLM ℝ (x j)).smulRight
        (w.comp ((ContinuousMap.id D).prodMk (ContinuousMap.const D (x j)))) := rfl

@[simp, grind =]
theorem quadratureIntegralCLM_apply (x : ι → D) (α : ι → ℝ) (w : C(D × D, ℝ))
    (v : C(D, ℝ)) (z : D) :
    quadratureIntegralCLM x α w v z = ∑ j, w (z, x j) * v (x j) * α j := by
  simp only [quadratureIntegralCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousMap.evalCLM_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousMap.comp_apply,
    ContinuousMap.prod_eval, ContinuousMap.id_apply, ContinuousMap.const_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Factorization of `quadratureIntegralCLM` through `quadratureFunctionalCLM`:
`(quadratureIntegralCLM x α w v) z = quadratureFunctionalCLM x α (w(z, ·) * v)`. -/
theorem quadratureIntegralCLM_apply_eq_quadratureFunctionalCLM (x : ι → D) (α : ι → ℝ)
    (w : C(D × D, ℝ)) (v : C(D, ℝ)) (z : D) :
    quadratureIntegralCLM x α w v z =
      quadratureFunctionalCLM x α
        (w.comp ((ContinuousMap.const D z).prodMk (ContinuousMap.id D)) * v) := by
  rw [quadratureIntegralCLM_apply, quadratureFunctionalCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_apply, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
    ContinuousMap.const_apply, ContinuousMap.id_apply]
  ring

/-- Operator norm bound on a compact space `D`:
`‖quadratureIntegralCLM x α w‖ ≤ ‖w‖ * ∑ j, |α j|`. -/
theorem opNorm_quadratureIntegralCLM_le [CompactSpace D] (x : ι → D) (α : ι → ℝ)
    (w : C(D × D, ℝ)) :
    ‖quadratureIntegralCLM x α w‖ ≤ ‖w‖ * ∑ j, |α j| := by
  have hC : 0 ≤ ‖w‖ * ∑ j, |α j| :=
    mul_nonneg (norm_nonneg w) (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg v))).mpr fun z ↦ ?_
  rw [quadratureIntegralCLM_apply]
  calc ‖∑ j, w (z, x j) * v (x j) * α j‖
      ≤ ∑ j, ‖w (z, x j) * v (x j) * α j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖w‖ * ‖v‖ * |α j| := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (ContinuousMap.norm_coe_le_norm w (z, x j))
            (ContinuousMap.norm_coe_le_norm v (x j)) (norm_nonneg _) (norm_nonneg w))
          (abs_nonneg _)
    _ = ‖w‖ * (∑ j, |α j|) * ‖v‖ := by rw [← Finset.mul_sum]; ring

/-- Pointwise norm bound on a compact space `D`:
`‖quadratureIntegralCLM x α w v‖ ≤ ‖w‖ * (∑ j, |α j|) * ‖v‖`. -/
theorem norm_quadratureIntegralCLM_apply_le [CompactSpace D] (x : ι → D) (α : ι → ℝ)
    (w : C(D × D, ℝ)) (v : C(D, ℝ)) :
    ‖quadratureIntegralCLM x α w v‖ ≤ ‖w‖ * (∑ j, |α j|) * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (opNorm_quadratureIntegralCLM_le x α w) (norm_nonneg v))

/-- If every nodal kernel slice `z ↦ w (z, x j)` lies in a subspace `X_n ≤ C(D, ℝ)`, then the
image of `IntegralEquation.quadratureIntegralCLM` lies in `X_n`. -/
theorem quadratureIntegralCLM_mem_of_slices_mem {X_n : Submodule ℝ C(D, ℝ)} {x : ι → D}
    {α : ι → ℝ} {w : C(D × D, ℝ)}
    (hw : ∀ j, w.comp ((ContinuousMap.id D).prodMk (ContinuousMap.const D (x j))) ∈ X_n)
    (v : C(D, ℝ)) :
    quadratureIntegralCLM x α w v ∈ X_n := by
  rw [quadratureIntegralCLM_def, FunLike.coe_sum, Finset.sum_apply]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hw j)

end QuadratureOperators

/-! ### Nemytskii superposition map on `C(D, ℝ)` -/

section NemytskiiMap

variable {D : Type*} [TopologicalSpace D]

/-- Nemytskii superposition map on `C(D, ℝ)` induced by a continuous scalar function
`f : ℝ → ℝ`, sending `v` to `x ↦ f (v x)`. -/
def nemytskiiMap {f : ℝ → ℝ} (hf : Continuous f) (v : C(D, ℝ)) : C(D, ℝ) :=
  ⟨f ∘ v, hf.comp v.continuous⟩

/-- Definitional formula for `IntegralEquation.nemytskiiMap`. -/
theorem nemytskiiMap_def {f : ℝ → ℝ} (hf : Continuous f) (v : C(D, ℝ)) :
    nemytskiiMap hf v = ⟨f ∘ v, hf.comp v.continuous⟩ := rfl

@[simp, grind =]
theorem nemytskiiMap_apply {f : ℝ → ℝ} (hf : Continuous f) (v : C(D, ℝ)) (x : D) :
    nemytskiiMap hf v x = f (v x) := rfl

/-- Continuity of `IntegralEquation.nemytskiiMap` on `C(D, ℝ)` in the compact-open topology. -/
theorem continuous_nemytskiiMap {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (nemytskiiMap (D := D) hf) :=
  ContinuousMap.continuous_postcomp ⟨f, hf⟩

/-- On a compact space `D`, if `f : ℝ → ℝ` is `K`-Lipschitz, then `IntegralEquation.nemytskiiMap`
is `K`-Lipschitz on `C(D, ℝ)` with respect to the supremum metric. -/
theorem lipschitzWith_nemytskiiMap [CompactSpace D] {f : ℝ → ℝ} (hf : Continuous f)
    {K : NNReal} (hK : LipschitzWith K f) :
    LipschitzWith K (nemytskiiMap (D := D) hf) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [ContinuousMap.dist_le (mul_nonneg K.coe_nonneg dist_nonneg)]
  intro x
  exact (hK.dist_le_mul (u x) (v x)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist x) K.coe_nonneg)

/-- Norm-difference Lipschitz estimate for `IntegralEquation.nemytskiiMap` on compact `D`. -/
theorem norm_nemytskiiMap_sub_le [CompactSpace D] {f : ℝ → ℝ} (hf : Continuous f)
    {K : NNReal} (hK : LipschitzWith K f) (u v : C(D, ℝ)) :
    ‖nemytskiiMap hf u - nemytskiiMap hf v‖ ≤ (K : ℝ) * ‖u - v‖ := by
  simpa only [dist_eq_norm] using (lipschitzWith_nemytskiiMap (D := D) hf hK).dist_le_mul u v

/-- Uniform supremum bound on compact `D`: if `∀ s, |f s| ≤ B`, then `‖nemytskiiMap hf v‖ ≤ B`. -/
theorem norm_nemytskiiMap_le [CompactSpace D] {f : ℝ → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ s, |f s| ≤ B) (v : C(D, ℝ)) :
    ‖nemytskiiMap hf v‖ ≤ B := by
  have hB₀ : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
  refine (ContinuousMap.norm_le _ hB₀).mpr fun x ↦ ?_
  rw [nemytskiiMap_apply, Real.norm_eq_abs]; exact hB (v x)

end NemytskiiMap

/-! ### Cardinal Lagrange bases and Lagrange projectors -/

section CardinalLagrange

variable {D ι : Type*} [TopologicalSpace D]

/-- A family `L : ι → C(D, ℝ)` is a *cardinal Lagrange basis* for nodes `x : ι → D` if
`L i (x i) = 1` for all `i` and `L j (x i) = 0` whenever `i ≠ j`. -/
def IsCardinalLagrangeBasis (x : ι → D) (L : ι → C(D, ℝ)) : Prop :=
  (∀ i, L i (x i) = 1) ∧ ∀ i j, i ≠ j → L j (x i) = 0

/-- Definitional characterization of `IntegralEquation.IsCardinalLagrangeBasis`. -/
theorem isCardinalLagrangeBasis_def (x : ι → D) (L : ι → C(D, ℝ)) :
    IsCardinalLagrangeBasis x L = ((∀ i, L i (x i) = 1) ∧ ∀ i j, i ≠ j → L j (x i) = 0) := rfl

@[simp, grind =]
theorem isCardinalLagrangeBasis_iff {x : ι → D} {L : ι → C(D, ℝ)} :
    IsCardinalLagrangeBasis x L ↔ (∀ i, L i (x i) = 1) ∧ ∀ i j, i ≠ j → L j (x i) = 0 :=
  Iff.rfl

/-- Diagonal normalization of a cardinal Lagrange basis: `L i (x i) = 1`. -/
theorem IsCardinalLagrangeBasis.apply_self {x : ι → D} {L : ι → C(D, ℝ)}
    (hL : IsCardinalLagrangeBasis x L) (i : ι) : L i (x i) = 1 := hL.1 i

/-- Off-diagonal vanishing of a cardinal Lagrange basis: `L j (x i) = 0` for `i ≠ j`. -/
theorem IsCardinalLagrangeBasis.apply_of_ne {x : ι → D} {L : ι → C(D, ℝ)}
    (hL : IsCardinalLagrangeBasis x L) {i j : ι} (hij : i ≠ j) : L j (x i) = 0 := hL.2 i j hij

/-- Kronecker-delta evaluation of a cardinal Lagrange basis when `DecidableEq ι` is available. -/
theorem IsCardinalLagrangeBasis.apply_eq_ite [DecidableEq ι] {x : ι → D} {L : ι → C(D, ℝ)}
    (hL : IsCardinalLagrangeBasis x L) (i j : ι) :
    L j (x i) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [hL.apply_self]
  · simp [hij, hL.apply_of_ne hij]

/-- Reindexing nodes and basis functions along `e : ι' ≃ ι` preserves
`IntegralEquation.IsCardinalLagrangeBasis`. -/
theorem isCardinalLagrangeBasis_congr_equiv {ι' : Type*} (e : ι' ≃ ι)
    {x : ι → D} {L : ι → C(D, ℝ)} :
    IsCardinalLagrangeBasis (x ∘ e) (L ∘ e) ↔ IsCardinalLagrangeBasis x L := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun h ↦ ⟨fun i ↦ h.1 (e i), fun i j hij ↦ ?_⟩⟩
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.1 (e.symm i)
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      h.2 (e.symm i) (e.symm j) (fun heq ↦ hij (e.symm.injective heq))
  · exact h.2 (e i) (e j) (fun heq ↦ hij (e.injective heq))

/-- Any cardinal Lagrange basis `L : ι → C(D, ℝ)` is linearly independent over `ℝ`. -/
theorem IsCardinalLagrangeBasis.linearIndependent {x : ι → D} {L : ι → C(D, ℝ)}
    (hL : IsCardinalLagrangeBasis x L) : LinearIndependent ℝ L := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hev := congrArg (fun f : C(D, ℝ) ↦ f (x i)) hsum
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, zero_apply] at hev
  rw [Finset.sum_eq_single i] at hev
  · simpa [hL.apply_self i] using hev
  · intro j _ hji; rw [hL.apply_of_ne hji.symm, mul_zero]
  · intro hni; exact absurd hi hni

/-- The nodes `x : ι → D` of a cardinal Lagrange basis are pairwise distinct. -/
theorem IsCardinalLagrangeBasis.injective_nodes {x : ι → D} {L : ι → C(D, ℝ)}
    (hL : IsCardinalLagrangeBasis x L) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have h1 := hL.apply_self j
  have h0 := hL.apply_of_ne hne
  rw [hij] at h0; linarith

end CardinalLagrange

section LagrangeProjector

variable {D ι : Type*} [TopologicalSpace D] [Fintype ι]

/-- Lagrange interpolation operator `v ↦ ∑ j, v (x j) • L j` as a continuous linear operator
`C(D, ℝ) →L[ℝ] C(D, ℝ)`. -/
def lagrangeProjectorCLM (x : ι → D) (L : ι → C(D, ℝ)) : C(D, ℝ) →L[ℝ] C(D, ℝ) :=
  ∑ j, (ContinuousMap.evalCLM ℝ (x j)).smulRight (L j)

/-- Definitional expansion of `IntegralEquation.lagrangeProjectorCLM`. -/
theorem lagrangeProjectorCLM_def (x : ι → D) (L : ι → C(D, ℝ)) :
    lagrangeProjectorCLM x L = ∑ j, (ContinuousMap.evalCLM ℝ (x j)).smulRight (L j) := rfl

@[simp, grind =]
theorem lagrangeProjectorCLM_apply (x : ι → D) (L : ι → C(D, ℝ)) (v : C(D, ℝ)) :
    lagrangeProjectorCLM x L v = ∑ j, v (x j) • L j := by
  simp [lagrangeProjectorCLM]

/-- Pointwise evaluation formula: `(lagrangeProjectorCLM x L v) z = ∑ j, v (x j) * L j z`. -/
@[grind =]
theorem lagrangeProjectorCLM_apply_eval (x : ι → D) (L : ι → C(D, ℝ)) (v : C(D, ℝ)) (z : D) :
    lagrangeProjectorCLM x L v z = ∑ j, v (x j) * L j z := by
  rw [lagrangeProjectorCLM_apply]
  have heval := map_sum (ContinuousMap.evalCLM ℝ z) (fun j ↦ v (x j) • L j) Finset.univ
  simpa only [ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul] using heval

/-- Lebesgue-constant operator norm bound on compact `D`: if `∀ z, ∑ j, |L j z| ≤ Λ` with
`0 ≤ Λ`, then `‖lagrangeProjectorCLM x L‖ ≤ Λ`. -/
theorem opNorm_lagrangeProjectorCLM_le_of_lebesgue [CompactSpace D] (x : ι → D)
    (L : ι → C(D, ℝ)) {Λ : ℝ} (hΛ₀ : 0 ≤ Λ) (hΛ : ∀ z, ∑ j, |L j z| ≤ Λ) :
    ‖lagrangeProjectorCLM x L‖ ≤ Λ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hΛ₀ fun v ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hΛ₀ (norm_nonneg v))).mpr fun z ↦ ?_
  rw [lagrangeProjectorCLM_apply_eval]
  calc ‖∑ j, v (x j) * L j z‖
      ≤ ∑ j, ‖v (x j) * L j z‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖v‖ * |L j z| := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, Real.norm_eq_abs (L j z)]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm v (x j)) (abs_nonneg _)
    _ = ‖v‖ * ∑ j, |L j z| := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖v‖ * Λ := mul_le_mul_of_nonneg_left (hΛ z) (norm_nonneg v)
    _ = Λ * ‖v‖ := mul_comm _ _

/-- Coarse operator norm bound on compact `D`: `‖lagrangeProjectorCLM x L‖ ≤ ∑ j, ‖L j‖`. -/
theorem opNorm_lagrangeProjectorCLM_le [CompactSpace D] (x : ι → D) (L : ι → C(D, ℝ)) :
    ‖lagrangeProjectorCLM x L‖ ≤ ∑ j, ‖L j‖ :=
  opNorm_lagrangeProjectorCLM_le_of_lebesgue x L
    (Finset.sum_nonneg fun j _ ↦ norm_nonneg (L j))
    (fun z ↦ Finset.sum_le_sum fun j _ ↦ by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (L j) z)

variable {x : ι → D} {L : ι → C(D, ℝ)}

/-- A Lagrange projector for a cardinal Lagrange basis interpolates `v` at every node `x i`. -/
theorem IsCardinalLagrangeBasis.lagrangeProjectorCLM_node (hL : IsCardinalLagrangeBasis x L)
    (v : C(D, ℝ)) (i : ι) :
    lagrangeProjectorCLM x L v (x i) = v (x i) := by
  classical
  rw [lagrangeProjectorCLM_apply_eval, Finset.sum_eq_single i]
  · rw [hL.apply_self i, mul_one]
  · intro j _ hji; rw [hL.apply_of_ne hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A Lagrange projector for a cardinal Lagrange basis acts as the identity on
`Submodule.span ℝ (Set.range L)`. -/
theorem IsCardinalLagrangeBasis.lagrangeProjectorCLM_of_mem_span
    (hL : IsCardinalLagrangeBasis x L) {v : C(D, ℝ)} (hv : v ∈ Submodule.span ℝ (Set.range L)) :
    lagrangeProjectorCLM x L v = v := by
  classical
  induction hv using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨i, rfl⟩
    rw [lagrangeProjectorCLM_apply, Finset.sum_eq_single i]
    · rw [hL.apply_self i, one_smul]
    · intro j _ hji; rw [hL.apply_of_ne hji, zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  | zero => simp
  | add u w _ _ ihu ihw => rw [map_add, ihu, ihw]
  | smul c u _ ihu => rw [map_smul, ihu]

/-- A Lagrange projector for a cardinal Lagrange basis is idempotent: `P ∘ P = P`. -/
theorem IsCardinalLagrangeBasis.lagrangeProjectorCLM_comp_self (hL : IsCardinalLagrangeBasis x L) :
    (lagrangeProjectorCLM x L).comp (lagrangeProjectorCLM x L) = lagrangeProjectorCLM x L := by
  ext v z
  rw [ContinuousLinearMap.comp_apply, lagrangeProjectorCLM_apply_eval,
    lagrangeProjectorCLM_apply_eval]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hL.lagrangeProjectorCLM_node]

/-- The range of `lagrangeProjectorCLM x L` for a cardinal Lagrange basis equals
`Submodule.span ℝ (Set.range L)`. -/
theorem IsCardinalLagrangeBasis.range_lagrangeProjectorCLM (hL : IsCardinalLagrangeBasis x L) :
    LinearMap.range (lagrangeProjectorCLM x L).toLinearMap = Submodule.span ℝ (Set.range L) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change lagrangeProjectorCLM x L v ∈ Submodule.span ℝ (Set.range L)
    rw [lagrangeProjectorCLM_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro v hv; exact ⟨v, hL.lagrangeProjectorCLM_of_mem_span hv⟩

/-- Explicit `ℝ`-linear equivalence `Submodule.span ℝ (Set.range L) ≃ₗ[ℝ] (ι → ℝ)` given by nodal
evaluation and Lagrange reconstruction `c ↦ ∑ j, c j • L j`. -/
def IsCardinalLagrangeBasis.nodalCoordLinearEquiv (hL : IsCardinalLagrangeBasis x L) :
    Submodule.span ℝ (Set.range L) ≃ₗ[ℝ] (ι → ℝ) where
  toFun v i := (v : C(D, ℝ)) (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ j, c j • L j,
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
  left_inv v := Subtype.ext (by
    change ∑ j, (v : C(D, ℝ)) (x j) • L j = (v : C(D, ℝ))
    rw [← lagrangeProjectorCLM_apply]
    exact hL.lagrangeProjectorCLM_of_mem_span v.property)
  right_inv c := by
    classical
    ext i
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [hL.apply_self i, mul_one]
    · intro j _ hji; rw [hL.apply_of_ne hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp, grind =]
theorem IsCardinalLagrangeBasis.nodalCoordLinearEquiv_apply (hL : IsCardinalLagrangeBasis x L)
    (v : Submodule.span ℝ (Set.range L)) (i : ι) :
    hL.nodalCoordLinearEquiv v i = (v : C(D, ℝ)) (x i) := rfl

@[simp, grind =]
theorem IsCardinalLagrangeBasis.nodalCoordLinearEquiv_symm_apply
    (hL : IsCardinalLagrangeBasis x L) (c : ι → ℝ) :
    (hL.nodalCoordLinearEquiv.symm c : C(D, ℝ)) = ∑ j, c j • L j := rfl

/-- Explicit continuous `ℝ`-linear equivalence `Submodule.span ℝ (Set.range L) ≃L[ℝ] (ι → ℝ)`
given by nodal evaluation and Lagrange reconstruction. -/
def IsCardinalLagrangeBasis.nodalCoordCLE (hL : IsCardinalLagrangeBasis x L) :
    Submodule.span ℝ (Set.range L) ≃L[ℝ] (ι → ℝ) where
  toLinearEquiv := hL.nodalCoordLinearEquiv
  continuous_toFun :=
    continuous_pi fun i ↦ (ContinuousMap.evalCLM ℝ (x i)).continuous.comp continuous_subtypeVal
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

@[simp, grind =]
theorem IsCardinalLagrangeBasis.nodalCoordCLE_apply (hL : IsCardinalLagrangeBasis x L)
    (v : Submodule.span ℝ (Set.range L)) (i : ι) :
    hL.nodalCoordCLE v i = (v : C(D, ℝ)) (x i) := rfl

@[simp, grind =]
theorem IsCardinalLagrangeBasis.nodalCoordCLE_symm_apply (hL : IsCardinalLagrangeBasis x L)
    (c : ι → ℝ) :
    (hL.nodalCoordCLE.symm c : C(D, ℝ)) = ∑ j, c j • L j := rfl

end LagrangeProjector

/-! ### Interpolatory projectors and Atkinson's characterization -/

section InterpolatoryProjectors

variable {D : Type*} [TopologicalSpace D]

/-- A continuous linear operator `P : C(D, ℝ) →L[ℝ] C(D, ℝ)` is an *interpolatory projector* onto
`X_n ≤ C(D, ℝ)` at nodes `x : ι → D` if `P v ∈ X_n` and `P v (x i) = v (x i)` for all `v` and
`i`. -/
def IsInterpolatoryProjector (X_n : Submodule ℝ C(D, ℝ)) {ι : Type*} (x : ι → D)
    (P : C(D, ℝ) →L[ℝ] C(D, ℝ)) : Prop :=
  (∀ v, P v ∈ X_n) ∧ ∀ v i, P v (x i) = v (x i)

/-- Definitional characterization of `IntegralEquation.IsInterpolatoryProjector`. -/
theorem isInterpolatoryProjector_def (X_n : Submodule ℝ C(D, ℝ)) {ι : Type*} (x : ι → D)
    (P : C(D, ℝ) →L[ℝ] C(D, ℝ)) :
    IsInterpolatoryProjector X_n x P = ((∀ v, P v ∈ X_n) ∧ ∀ v i, P v (x i) = v (x i)) := rfl

@[simp, grind =]
theorem isInterpolatoryProjector_iff {X_n : Submodule ℝ C(D, ℝ)} {ι : Type*} {x : ι → D}
    {P : C(D, ℝ) →L[ℝ] C(D, ℝ)} :
    IsInterpolatoryProjector X_n x P ↔ (∀ v, P v ∈ X_n) ∧ ∀ v i, P v (x i) = v (x i) :=
  Iff.rfl

/-- An interpolatory projector maps every `v : C(D, ℝ)` into `X_n`. -/
theorem IsInterpolatoryProjector.mem_subspace {X_n : Submodule ℝ C(D, ℝ)} {ι : Type*} {x : ι → D}
    {P : C(D, ℝ) →L[ℝ] C(D, ℝ)} (hP : IsInterpolatoryProjector X_n x P) (v : C(D, ℝ)) :
    P v ∈ X_n := hP.1 v

/-- An interpolatory projector agrees with `v` at every collocation node `x i`. -/
theorem IsInterpolatoryProjector.apply_node {X_n : Submodule ℝ C(D, ℝ)} {ι : Type*} {x : ι → D}
    {P : C(D, ℝ) →L[ℝ] C(D, ℝ)} (hP : IsInterpolatoryProjector X_n x P) (v : C(D, ℝ)) (i : ι) :
    P v (x i) = v (x i) := hP.2 v i

/-- Reindexing collocation nodes along `e : ι' ≃ ι` preserves
`IntegralEquation.IsInterpolatoryProjector`. -/
theorem isInterpolatoryProjector_congr_equiv {X_n : Submodule ℝ C(D, ℝ)} {ι ι' : Type*}
    (e : ι' ≃ ι) {x : ι → D} {P : C(D, ℝ) →L[ℝ] C(D, ℝ)} :
    IsInterpolatoryProjector X_n (x ∘ e) P ↔ IsInterpolatoryProjector X_n x P := by
  refine ⟨fun h ↦ ⟨h.1, fun v i ↦ ?_⟩, fun h ↦ ⟨h.1, fun v i ↦ h.2 v (e i)⟩⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.2 v (e.symm i)

/-- Any cardinal Lagrange basis `L` at finite nodes `x : ι → D` induces an interpolatory
projector `lagrangeProjectorCLM x L` onto `Submodule.span ℝ (Set.range L)`. -/
theorem isInterpolatoryProjector_lagrangeProjectorCLM {ι : Type*} [Fintype ι]
    {x : ι → D} {L : ι → C(D, ℝ)} (hL : IsCardinalLagrangeBasis x L) :
    IsInterpolatoryProjector (Submodule.span ℝ (Set.range L)) x (lagrangeProjectorCLM x L) := by
  refine ⟨fun v ↦ ?_, hL.lagrangeProjectorCLM_node⟩
  rw [← hL.range_lagrangeProjectorCLM]
  exact ⟨v, rfl⟩

/-- **Basis-given uniqueness**: without compactness or Hausdorff assumptions on `D`, if `L` is a
cardinal Lagrange basis at finite nodes `x : ι → D` and `P` is an interpolatory projector onto
`Submodule.span ℝ (Set.range L)`, then `P = lagrangeProjectorCLM x L`. -/
theorem IsInterpolatoryProjector.eq_lagrangeProjectorCLM_of_basis {ι : Type*} [Fintype ι]
    {x : ι → D} {L : ι → C(D, ℝ)} (hL : IsCardinalLagrangeBasis x L)
    {P : C(D, ℝ) →L[ℝ] C(D, ℝ)}
    (hP : IsInterpolatoryProjector (Submodule.span ℝ (Set.range L)) x P) :
    P = lagrangeProjectorCLM x L := by
  ext v z
  have hfix : lagrangeProjectorCLM x L (P v) = P v :=
    hL.lagrangeProjectorCLM_of_mem_span (hP.mem_subspace v)
  rw [← hfix, lagrangeProjectorCLM_apply_eval, lagrangeProjectorCLM_apply_eval]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hP.apply_node v j]

/-- **Lagrange representation from a subspace basis**: on any topological space `D`, if
`X_n ≤ C(D, ℝ)` is finite-dimensional with `Module.finrank ℝ X_n ≤ Fintype.card ι` and contains a
cardinal Lagrange basis `L` at `x : ι → D`, then any interpolatory projector `P` onto `X_n` equals
`lagrangeProjectorCLM x L`. -/
theorem IsInterpolatoryProjector.eq_lagrangeProjectorCLM {ι : Type*} [Fintype ι]
    {X_n : Submodule ℝ C(D, ℝ)} [FiniteDimensional ℝ X_n] {x : ι → D}
    (hdim : Module.finrank ℝ X_n ≤ Fintype.card ι)
    {P : C(D, ℝ) →L[ℝ] C(D, ℝ)} (hP : IsInterpolatoryProjector X_n x P)
    {L : ι → C(D, ℝ)} (hLX : ∀ j, L j ∈ X_n) (hL : IsCardinalLagrangeBasis x L) :
    P = lagrangeProjectorCLM x L := by
  have hspan_le : Submodule.span ℝ (Set.range L) ≤ X_n := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hLX j
  have hspan_eq : Submodule.span ℝ (Set.range L) = X_n :=
    Submodule.eq_of_le_of_finrank_le hspan_le
      (hdim.trans_eq (finrank_span_eq_card hL.linearIndependent).symm)
  rw [← hspan_eq] at hP
  exact hP.eq_lagrangeProjectorCLM_of_basis hL

/-- **Basis-given three-way equivalence (Atkinson's TFAE without `T2Space`)**: if `L` is a
cardinal Lagrange basis at finite nodes `x : ι → D` and `P` is an interpolatory projector onto
`Submodule.span ℝ (Set.range L)`, then `P r = 0`, `∀ i, P r (x i) = 0`, and `∀ i, r (x i) = 0`
are equivalent for every `r : C(D, ℝ)`. -/
theorem IsInterpolatoryProjector.tfae_map_eq_zero_of_basis {ι : Type*} [Finite ι]
    {x : ι → D} {L : ι → C(D, ℝ)} (hL : IsCardinalLagrangeBasis x L)
    {P : C(D, ℝ) →L[ℝ] C(D, ℝ)}
    (hP : IsInterpolatoryProjector (Submodule.span ℝ (Set.range L)) x P) (r : C(D, ℝ)) :
    List.TFAE [P r = 0, ∀ i, P r (x i) = 0, ∀ i, r (x i) = 0] := by
  have : Fintype ι := Fintype.ofFinite ι
  tfae_have 1 → 2 := fun h i ↦ by rw [h]; rfl
  tfae_have 2 → 3 := fun h i ↦ by rw [← hP.apply_node r i]; exact h i
  tfae_have 3 → 1 := fun h ↦ by
    rw [hP.eq_lagrangeProjectorCLM_of_basis hL]; ext z; simp [h]
  tfae_finish

end InterpolatoryProjectors

section AtkinsonCharacterization

variable {D ι : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D] [Fintype ι]
  {X_n : Submodule ℝ C(D, ℝ)} [FiniteDimensional ℝ X_n] {x : ι → D} {P : C(D, ℝ) →L[ℝ] C(D, ℝ)}

private lemma exists_cardinalLagrangeBasis_span_eq
    (hx : Function.Injective x) (hdim : Module.finrank ℝ X_n ≤ Fintype.card ι)
    (hP : IsInterpolatoryProjector X_n x P) :
    ∃ L : ι → C(D, ℝ), IsCardinalLagrangeBasis x L ∧ Submodule.span ℝ (Set.range L) = X_n := by
  have hurysohn : ∀ j : ι, ∃ ψ : C(D, ℝ), ψ (x j) = 1 ∧ ∀ i, i ≠ j → ψ (x i) = 0 := by
    intro j
    have hs_closed : IsClosed (x '' ({j}ᶜ : Set ι)) := ((Set.toFinite _).image x).isClosed
    have hdisj : Disjoint (x '' ({j}ᶜ : Set ι)) ({x j} : Set D) := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨i, hi, heq⟩; exact hi (hx heq)
    obtain ⟨ψ, hψ0, hψ1, _⟩ :=
      exists_continuous_zero_one_of_isClosed hs_closed isClosed_singleton hdisj
    exact ⟨ψ, hψ1 rfl, fun i hij ↦ hψ0 ⟨i, hij, rfl⟩⟩
  choose ψ hψ_self hψ_ne using hurysohn
  let L : ι → C(D, ℝ) := fun j ↦ P (ψ j)
  have hL : IsCardinalLagrangeBasis x L :=
    ⟨fun i ↦ by simp only [L, hP.apply_node, hψ_self],
     fun i j hij ↦ by simp only [L, hP.apply_node, hψ_ne j i hij]⟩
  have hspan_le : Submodule.span ℝ (Set.range L) ≤ X_n := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hP.mem_subspace (ψ j)
  have hspan_eq : Submodule.span ℝ (Set.range L) = X_n :=
    Submodule.eq_of_le_of_finrank_le hspan_le
      (hdim.trans_eq (finrank_span_eq_card hL.linearIndependent).symm)
  exact ⟨L, hL, hspan_eq⟩

/-- **Atkinson's dimension identity**: on compact Hausdorff `D` with injective nodes `x : ι → D`
and `Module.finrank ℝ X_n ≤ Fintype.card ι`, an interpolatory projector onto `X_n` forces
`Module.finrank ℝ X_n = Fintype.card ι`. -/
theorem IsInterpolatoryProjector.finrank_eq_card
    (hx : Function.Injective x) (hdim : Module.finrank ℝ X_n ≤ Fintype.card ι)
    (hP : IsInterpolatoryProjector X_n x P) :
    Module.finrank ℝ X_n = Fintype.card ι := by
  obtain ⟨L, hL, hspan⟩ := exists_cardinalLagrangeBasis_span_eq hx hdim hP
  rw [← hspan]
  exact finrank_span_eq_card hL.linearIndependent

/-- **Atkinson's existence and uniqueness of the cardinal Lagrange basis**: on compact Hausdorff
`D` with injective nodes `x : ι → D` and `Module.finrank ℝ X_n ≤ Fintype.card ι`, any
interpolatory projector `P` onto `X_n` admits a unique cardinal Lagrange basis `L` in `X_n` with
`P = lagrangeProjectorCLM x L`. -/
theorem IsInterpolatoryProjector.existsUnique_cardinalLagrangeBasis
    (hx : Function.Injective x) (hdim : Module.finrank ℝ X_n ≤ Fintype.card ι)
    (hP : IsInterpolatoryProjector X_n x P) :
    ∃! L : ι → C(D, ℝ),
      (∀ j, L j ∈ X_n) ∧ IsCardinalLagrangeBasis x L ∧ P = lagrangeProjectorCLM x L := by
  obtain ⟨L, hL, hspan⟩ := exists_cardinalLagrangeBasis_span_eq hx hdim hP
  have hLX : ∀ j, L j ∈ X_n := fun j ↦ hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  refine ⟨L, ⟨hLX, hL, hP.eq_lagrangeProjectorCLM hdim hLX hL⟩, ?_⟩
  rintro L' ⟨hL'X, hL', _⟩
  funext j
  have hfix := hL.lagrangeProjectorCLM_of_mem_span (hspan.symm ▸ hL'X j)
  classical
  rw [← hfix, lagrangeProjectorCLM_apply, Finset.sum_eq_single j]
  · rw [hL'.apply_self j, one_smul]
  · intro k _ hkj; rw [hL'.apply_of_ne hkj, zero_smul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Under Atkinson's hypotheses, `P` acts as the identity on `X_n`. -/
theorem IsInterpolatoryProjector.eq_self_of_mem
    (hx : Function.Injective x) (hdim : Module.finrank ℝ X_n ≤ Fintype.card ι)
    (hP : IsInterpolatoryProjector X_n x P) {w : C(D, ℝ)} (hw : w ∈ X_n) :
    P w = w := by
  obtain ⟨L, hL, hspan⟩ := exists_cardinalLagrangeBasis_span_eq hx hdim hP
  rw [← hspan] at hP hw
  rw [hP.eq_lagrangeProjectorCLM_of_basis hL]
  exact hL.lagrangeProjectorCLM_of_mem_span hw

/-- Under Atkinson's hypotheses, `P` is idempotent (`P ∘ P = P`). -/
theorem IsInterpolatoryProjector.comp_self
    (hx : Function.Injective x) (hdim : Module.finrank ℝ X_n ≤ Fintype.card ι)
    (hP : IsInterpolatoryProjector X_n x P) :
    P.comp P = P := by
  ext v z
  rw [ContinuousLinearMap.comp_apply, hP.eq_self_of_mem hx hdim (hP.mem_subspace v)]

/-- Under Atkinson's hypotheses, the range of `P` equals `X_n`. -/
theorem IsInterpolatoryProjector.range_eq
    (hx : Function.Injective x) (hdim : Module.finrank ℝ X_n ≤ Fintype.card ι)
    (hP : IsInterpolatoryProjector X_n x P) :
    LinearMap.range P.toLinearMap = X_n := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; exact hP.mem_subspace v
  · intro w hw; exact ⟨w, hP.eq_self_of_mem hx hdim hw⟩

/-- **Atkinson's three-way equivalence (`List.TFAE`)**: on compact Hausdorff `D` with injective
nodes `x : ι → D` and `Module.finrank ℝ X_n ≤ Fintype.card ι`, an interpolatory projector `P` onto
`X_n` satisfies the equivalence of `P r = 0`, `∀ i, P r (x i) = 0`, and `∀ i, r (x i) = 0` for
every `r : C(D, ℝ)`. -/
theorem IsInterpolatoryProjector.tfae_map_eq_zero
    (hx : Function.Injective x) (hdim : Module.finrank ℝ X_n ≤ Fintype.card ι)
    (hP : IsInterpolatoryProjector X_n x P) (r : C(D, ℝ)) :
    List.TFAE [P r = 0, ∀ i, P r (x i) = 0, ∀ i, r (x i) = 0] := by
  obtain ⟨L, hL, hspan⟩ := exists_cardinalLagrangeBasis_span_eq hx hdim hP
  rw [← hspan] at hP
  exact hP.tfae_map_eq_zero_of_basis hL r

/-- Under Atkinson's hypotheses, `P r = 0` on `D` if and only if `P r (x i) = 0` for all `i`. -/
theorem IsInterpolatoryProjector.map_eq_zero_iff_forall_apply_node
    (hx : Function.Injective x) (hdim : Module.finrank ℝ X_n ≤ Fintype.card ι)
    (hP : IsInterpolatoryProjector X_n x P) (r : C(D, ℝ)) :
    P r = 0 ↔ ∀ i, P r (x i) = 0 :=
  (hP.tfae_map_eq_zero hx hdim r).out 1 2

/-- Under Atkinson's hypotheses, `P r = 0` on `D` if and only if `r (x i) = 0` for all `i`. -/
theorem IsInterpolatoryProjector.map_eq_zero_iff_forall_node
    (hx : Function.Injective x) (hdim : Module.finrank ℝ X_n ≤ Fintype.card ι)
    (hP : IsInterpolatoryProjector X_n x P) (r : C(D, ℝ)) :
    P r = 0 ↔ ∀ i, r (x i) = 0 :=
  (hP.tfae_map_eq_zero hx hdim r).out 1 3

end AtkinsonCharacterization

/-! ### Non-vacuity and non-tautology witnesses on `[0, 1]` -/

section Witnesses

/-- **Positive non-vacuity witness**: linear interpolation basis `L 0 t = 1 - t`, `L 1 t = t` at
endpoints `{0, 1}` of the nontrivial compact interval `Set.Icc (0 : ℝ) 1` satisfies
`IntegralEquation.IsCardinalLagrangeBasis`. -/
theorem isCardinalLagrangeBasis_unitIcc :
    IsCardinalLagrangeBasis
      (![(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), ⟨1, by norm_num⟩] : Fin 2 → Set.Icc (0 : ℝ) 1)
      (![⟨fun t ↦ 1 - (t : ℝ), continuous_const.sub continuous_subtypeVal⟩,
         ⟨fun t ↦ (t : ℝ), continuous_subtypeVal⟩] : Fin 2 → C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- **Negative non-tautology witness**: the constant family `(1, 1)` at endpoints `{0, 1}` of
`Set.Icc (0 : ℝ) 1` fails `IntegralEquation.IsCardinalLagrangeBasis`. -/
theorem not_isCardinalLagrangeBasis_unitIcc :
    ¬ IsCardinalLagrangeBasis
      (![(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), ⟨1, by norm_num⟩] : Fin 2 → Set.Icc (0 : ℝ) 1)
      (fun _ : Fin 2 ↦ (1 : C(Set.Icc (0 : ℝ) 1, ℝ))) := fun h ↦ by
  have h01 := h.apply_of_ne (by decide : (0 : Fin 2) ≠ 1)
  simp at h01

/-- **Positive non-vacuity witness**: the linear Lagrange projector at `{0, 1}` on the nontrivial
compact interval `Set.Icc (0 : ℝ) 1` satisfies `IntegralEquation.IsInterpolatoryProjector`. -/
theorem isInterpolatoryProjector_unitIcc :
    IsInterpolatoryProjector
      (Submodule.span ℝ (Set.range
        (![⟨fun t ↦ 1 - (t : ℝ), continuous_const.sub continuous_subtypeVal⟩,
           ⟨fun t ↦ (t : ℝ), continuous_subtypeVal⟩] : Fin 2 → C(Set.Icc (0 : ℝ) 1, ℝ))))
      (![(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), ⟨1, by norm_num⟩] : Fin 2 → Set.Icc (0 : ℝ) 1)
      (lagrangeProjectorCLM
        (![(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), ⟨1, by norm_num⟩] : Fin 2 → Set.Icc (0 : ℝ) 1)
        (![⟨fun t ↦ 1 - (t : ℝ), continuous_const.sub continuous_subtypeVal⟩,
           ⟨fun t ↦ (t : ℝ), continuous_subtypeVal⟩] : Fin 2 → C(Set.Icc (0 : ℝ) 1, ℝ))) :=
  isInterpolatoryProjector_lagrangeProjectorCLM isCardinalLagrangeBasis_unitIcc

/-- **Negative non-tautology witness**: the zero operator fails
`IntegralEquation.IsInterpolatoryProjector` at `{0, 1}` on `Set.Icc (0 : ℝ) 1`. -/
theorem not_isInterpolatoryProjector_unitIcc :
    ¬ IsInterpolatoryProjector
      (Submodule.span ℝ (Set.range
        (![⟨fun t ↦ 1 - (t : ℝ), continuous_const.sub continuous_subtypeVal⟩,
           ⟨fun t ↦ (t : ℝ), continuous_subtypeVal⟩] : Fin 2 → C(Set.Icc (0 : ℝ) 1, ℝ))))
      (![(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), ⟨1, by norm_num⟩] : Fin 2 → Set.Icc (0 : ℝ) 1)
      (0 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) := fun h ↦ by
  have h1 := h.apply_node 1 0
  simp at h1

end Witnesses

end IntegralEquation

end
