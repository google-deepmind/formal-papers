module

public import TauCeti.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform Cartesian Midpoint Quadrature on Unit Hypercubes

Constructs the product Lebesgue probability measure `Quadrature.unitCubeMeasure` and the
`m ^ d`-node uniform Cartesian midpoint grid `Quadrature.midpointGrid` on the `d`-dimensional unit
hypercube `[0, 1]^d = (Fin d → I)`, proves uniform midpoint Riemann-sum convergence
`Quadrature.tendstoUniformly_midpointGrid_integral` for continuous families indexed by any compact
pseudometric parameter space, establishes `Lᵖ` membership of continuous functions on single and
product unit hypercubes, and evaluates the exact second-order quadrature error on `[0, 1]^2` for
the coupled bivariate quadratic polynomial `y₀² + y₀ y₁ + y₁²`.

## Main declarations

- `Quadrature.unitCubeMeasure`, `Quadrature.unitCubeMeasure_def`,
  `Quadrature.unitCubeMeasure_eq_volume`, `Quadrature.instIsProbabilityMeasureUnitCubeMeasure`:
  product Lebesgue probability measure on `Fin d → I`.
- `Quadrature.gridEquiv`, `Quadrature.gridEquiv_def`, `Quadrature.midpointCoord`,
  `Quadrature.midpointCoord_def`, `Quadrature.midpointCoord_coe`, `Quadrature.midpointGrid`,
  `Quadrature.midpointGrid_def`, `Quadrature.midpointGrid_apply`: multi-index flattening bijection,
  one-dimensional cell midpoints, and `d`-dimensional Cartesian midpoint grid.
- `Quadrature.tendstoUniformly_midpointGrid_integral`, `Quadrature.tendsto_midpointGrid_integral`:
  uniform and non-parametric midpoint Riemann-sum convergence on `[0, 1]^d`.
- `Quadrature.memLp_continuousMap_unitCube`, `Quadrature.memLp_continuousMap_cube`: `MemLp`
  integrability for all `p : ℝ≥0∞` of continuous maps on `[0, 1]^d` and `[0, 1]^d₁ × [0, 1]^d₂`.
- `Quadrature.midpointGrid_bivariate_quadratic_eq`,
  `Quadrature.integral_unitCubeTwo_bivariate_quadratic_and_error`: exact `d = 2` midpoint sum,
  integral `11 / 12`, and `1 / (6 m²)` quadrature error for `y₀² + y₀ y₁ + y₁²`.

## References

* Rafid Umayer Murshed, Shahab Hamidi-Rad, Elahe Soltanaghai, Akshay Malhotra, *GCNO: Gramian
  Chebyshev Neural Operator for Physics-Based Compression of Wireless Channels*,
  arXiv:2608.18522 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Filter Topology
open scoped ENNReal unitInterval

namespace Quadrature

section CubeGrid

/-- Product Lebesgue probability measure on the `d`-dimensional unit hypercube `Fin d → I`. -/
def unitCubeMeasure (d : ℕ) : MeasureTheory.Measure (Fin d → I) :=
  MeasureTheory.Measure.pi fun _ : Fin d ↦ (MeasureTheory.volume : MeasureTheory.Measure I)

/-- Definitional expansion of `unitCubeMeasure` as the `Fin d`-indexed product measure of
`volume` on `I`. -/
theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d =
      MeasureTheory.Measure.pi fun _ : Fin d ↦
        (MeasureTheory.volume : MeasureTheory.Measure I) := by
  rfl

/-- `unitCubeMeasure d` agrees with the canonical Pi `volume` measure on `Fin d → I`. -/
theorem unitCubeMeasure_eq_volume (d : ℕ) :
    unitCubeMeasure d = MeasureTheory.volume := by
  rfl

/-- The product Lebesgue measure `unitCubeMeasure d` on `[0, 1]^d` is a probability measure. -/
instance instIsProbabilityMeasureUnitCubeMeasure (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (unitCubeMeasure d) := by
  rw [unitCubeMeasure_def]
  infer_instance

/-- Canonical bijection between multi-indices `Fin d → Fin m` and linear grid indices
`Fin (m ^ d)`. -/
def gridEquiv (d m : ℕ) : (Fin d → Fin m) ≃ Fin (m ^ d) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Definitional expansion of `gridEquiv`. -/
theorem gridEquiv_def (d m : ℕ) :
    gridEquiv d m = Fintype.equivFinOfCardEq (by simp) := by
  rfl

private theorem midpointCoord_mem (m : ℕ) (k : Fin m) :
    ((k : ℝ) + 1 / 2) / m ∈ I := by
  have hm : 0 < m := Nat.zero_lt_of_lt k.isLt
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by positivity, (div_le_one hmR).2 ?_⟩
  have hk : (k : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
  linarith

/-- One-dimensional uniform cell midpoint `((k : ℝ) + 1 / 2) / m` in the unit interval `I`. -/
def midpointCoord (m : ℕ) (k : Fin m) : I :=
  ⟨((k : ℝ) + 1 / 2) / m, midpointCoord_mem m k⟩

/-- Unapplied real-valued expansion of `midpointCoord`. -/
theorem midpointCoord_def (m : ℕ) :
    (fun k : Fin m ↦ (midpointCoord m k : ℝ)) = fun k : Fin m ↦ ((k : ℝ) + 1 / 2) / m := by
  rfl

@[simp, grind =]
theorem midpointCoord_coe (m : ℕ) (k : Fin m) :
    (midpointCoord m k : ℝ) = ((k : ℝ) + 1 / 2) / m := by
  rfl

/-- Uniform Cartesian midpoint grid on `[0, 1]^d = (Fin d → I)` of cardinality `m ^ d`. -/
def midpointGrid (d m : ℕ) : Fin (m ^ d) → (Fin d → I) :=
  fun i v ↦ midpointCoord m ((gridEquiv d m).symm i v)

/-- Unapplied definitional expansion of `midpointGrid`. -/
theorem midpointGrid_def (d m : ℕ) :
    midpointGrid d m = fun i v ↦ midpointCoord m ((gridEquiv d m).symm i v) := by
  rfl

@[simp, grind =]
theorem midpointGrid_apply (d m : ℕ) (i : Fin (m ^ d)) (v : Fin d) :
    midpointGrid d m i v = midpointCoord m ((gridEquiv d m).symm i v) := by
  rfl

private def cellMid (d m : ℕ) (hm : 0 < m) (y : Fin d → I) : Fin d → I :=
  have : NeZero m := ⟨hm.ne'⟩
  fun v ↦ midpointCoord m (TauCeti.unitInterval.cellFin m (y v))

private theorem dist_cellMid_le (d m : ℕ) (hm : 0 < m) (y : Fin d → I) :
    dist y (cellMid d m hm y) ≤ 1 / (m : ℝ) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [dist_pi_le_iff (by positivity)]
  intro v
  simp only [cellMid, Subtype.dist_eq, Real.dist_eq, midpointCoord_coe,
    TauCeti.unitInterval.coe_cellFin]
  have hlow := TauCeti.unitInterval.cellIdx_div_le m (y v)
  have hhigh := TauCeti.unitInterval.le_cellIdx_add_one_div hm (y v)
  rw [abs_le]
  constructor
  · have h1 : ((TauCeti.unitInterval.cellIdx m (y v) : ℝ) + 1 / 2) / m - 1 / m ≤
        (TauCeti.unitInterval.cellIdx m (y v) : ℝ) / m := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hmR.le
    linarith
  · have h2 : ((TauCeti.unitInterval.cellIdx m (y v) : ℝ) + 1) / m ≤
        ((TauCeti.unitInterval.cellIdx m (y v) : ℝ) + 1 / 2) / m + 1 / m := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hmR.le
    linarith

private theorem integral_comp_cellMid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (d m : ℕ) (hm : 0 < m) (g : (Fin d → I) → E) :
    ∫ y : Fin d → I, g (cellMid d m hm y) ∂(unitCubeMeasure d) =
      ((m : ℝ) ^ d)⁻¹ • ∑ j : Fin (m ^ d), g (midpointGrid d m j) := by
  have : NeZero m := ⟨hm.ne'⟩
  let f : (Fin d → Fin m) → E := fun ψ ↦ g fun v ↦ midpointCoord m (ψ v)
  have h1 : (fun y : Fin d → I ↦ g (cellMid d m hm y)) =
      fun y : Fin d → I ↦ f (fun v ↦ TauCeti.unitInterval.cellFin m (y v)) := rfl
  have h2 : ∑ ψ : Fin d → Fin m, f ψ =
      ∑ j : Fin (m ^ d), g (midpointGrid d m j) := by
    rw [← (gridEquiv d m).symm.sum_comp]
    rfl
  rw [h1, unitCubeMeasure_def,
    TauCeti.unitInterval.integral_pi_comp_cellFin_eq_inv_smul_sum f, Fintype.card_fin]
  convert congrArg (((m : ℝ) ^ d)⁻¹ • ·) h2

/-- Uniform midpoint Riemann-sum convergence on `[0, 1]^d`: for any compact pseudometric
parameter space `X`, real Banach space `E`, and continuous family `F : C(X × (Fin d → I), E)`,
the midpoint quadrature sums `((m : ℝ) ^ d)⁻¹ • ∑ j, F (x, midpointGrid d m j)` converge
uniformly in `x : X` to `∫ y, F (x, y) ∂(unitCubeMeasure d)` as `m → ∞`. -/
theorem tendstoUniformly_midpointGrid_integral {X E : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (d : ℕ) (F : C(X × (Fin d → I), E)) :
    TendstoUniformly
      (fun m : ℕ ↦ fun x : X ↦ ((m : ℝ) ^ d)⁻¹ • ∑ j : Fin (m ^ d), F (x, midpointGrid d m j))
      (fun x : X ↦ ∫ y : Fin d → I, F (x, y) ∂(unitCubeMeasure d)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  rw [eventually_atTop]
  refine ⟨M + 1, fun m hm x ↦ ?_⟩
  have hm_pos : 0 < m := Nat.succ_le_iff.1 (le_trans (Nat.le_add_left 1 M) hm)
  have hint_eq := integral_comp_cellMid d m hm_pos (fun y ↦ F (x, y))
  rw [← hint_eq, dist_eq_norm]
  have hint1 : MeasureTheory.Integrable (fun y : Fin d → I ↦ F (x, cellMid d m hm_pos y))
      (unitCubeMeasure d) := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
      F.continuous.continuousOn
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hmeas : Measurable (cellMid d m hm_pos) := by
      refine Measurable.of_eval fun v ↦ ?_
      dsimp only [cellMid]
      exact (measurable_of_countable (midpointCoord m)).comp
        (TauCeti.unitInterval.measurable_cellFin.comp (measurable_pi_apply v))
    have hFx_cont : Continuous (fun z : Fin d → I ↦ F (x, z)) :=
      F.continuous.comp (continuous_const.prodMk continuous_id)
    exact MeasureTheory.Integrable.of_bound
      (hFx_cont.comp_aestronglyMeasurable hmeas.aestronglyMeasurable)
      C (.of_forall fun y ↦ hC (x, cellMid d m hm_pos y) (Set.mem_univ _))
  have hint2 : MeasureTheory.Integrable (fun y : Fin d → I ↦ F (x, y)) (unitCubeMeasure d) :=
    (F.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_sub hint2 hint1]
  have hpt : ∀ y : Fin d → I, ‖F (x, y) - F (x, cellMid d m hm_pos y)‖ ≤ ε / 2 := fun y ↦ by
    have hdist : dist (x, y) (x, cellMid d m hm_pos y) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hδ, ?_⟩
      have h1m : (1 : ℝ) / m ≤ 1 / (M + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm)
      exact (dist_cellMid_le d m hm_pos y).trans_lt (h1m.trans_lt (by simpa using hM))
    rw [← dist_eq_norm]
    exact (huc hdist).le
  calc ‖∫ y : Fin d → I, F (x, y) - F (x, cellMid d m hm_pos y) ∂(unitCubeMeasure d)‖
      ≤ ∫ y : Fin d → I, ‖F (x, y) - F (x, cellMid d m hm_pos y)‖ ∂(unitCubeMeasure d) :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Fin d → I, ε / 2 ∂(unitCubeMeasure d) :=
        MeasureTheory.integral_mono (hint2.sub hint1).norm (MeasureTheory.integrable_const _) hpt
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

/-- For any continuous map `f : C(Fin d → I, E)` into a real Banach space `E`, the `m ^ d`-node
Cartesian midpoint quadrature sums converge to `∫ y, f y ∂(unitCubeMeasure d)` as `m → ∞`. -/
theorem tendsto_midpointGrid_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (d : ℕ) (f : C(Fin d → I, E)) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ d)⁻¹ • ∑ j : Fin (m ^ d), f (midpointGrid d m j))
      atTop (𝓝 (∫ y : Fin d → I, f y ∂(unitCubeMeasure d))) := by
  let F : C(Unit × (Fin d → I), E) := ⟨fun p ↦ f p.2, f.continuous.comp continuous_snd⟩
  exact (tendstoUniformly_midpointGrid_integral d F).tendsto_at ()

/-- Every continuous map on `[0, 1]^d` belongs to `MemLp ... p (unitCubeMeasure d)` for every
exponent `p : ℝ≥0∞`. -/
theorem memLp_continuousMap_unitCube {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (d : ℕ) (f : C(Fin d → I, E)) :
    MeasureTheory.MemLp f p (unitCubeMeasure d) :=
  f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Every continuous kernel `H : C((Fin d₁ → I) × (Fin d₂ → I), E)` on a product of unit
hypercubes belongs to `MemLp ... p ((unitCubeMeasure d₁).prod (unitCubeMeasure d₂))` for every
exponent `p : ℝ≥0∞`. -/
theorem memLp_continuousMap_cube {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (d₁ d₂ : ℕ) (H : C((Fin d₁ → I) × (Fin d₂ → I), E)) :
    MeasureTheory.MemLp (uncurry fun x y ↦ H (x, y)) p
      ((unitCubeMeasure d₁).prod (unitCubeMeasure d₂)) :=
  H.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end CubeGrid

section BivariateQuadratic

private theorem sum_midpoint_linear (m : ℕ) :
    ∑ k : Fin m, ((k : ℝ) + 1 / 2) = (m : ℝ) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private theorem sum_midpoint_sq (m : ℕ) :
    ∑ k : Fin m, ((k : ℝ) + 1 / 2) ^ 2 = (m : ℝ) ^ 3 / 3 - (m : ℝ) / 12 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private theorem sum_midpointCoord_val (m : ℕ) :
    ∑ k : Fin m, (midpointCoord m k : ℝ) = (m : ℝ) / 2 := by
  simp only [midpointCoord_coe, ← Finset.sum_div, sum_midpoint_linear]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
    field_simp

private theorem sum_midpointCoord_sq (m : ℕ) (hm : 1 ≤ m) :
    ∑ k : Fin m, (midpointCoord m k : ℝ) ^ 2 = (m : ℝ) / 3 - 1 / (12 * (m : ℝ)) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [midpointCoord_coe, div_pow, ← Finset.sum_div, sum_midpoint_sq]
  field_simp

/-- Exact `m ^ 2`-node Cartesian midpoint quadrature sum on `[0, 1]^2` for the coupled bivariate
quadratic polynomial `y₀² + y₀ y₁ + y₁²`: for every `m ≥ 1`, the midpoint rule evaluates to
`11 / 12 - 1 / (6 m²)`. -/
theorem midpointGrid_bivariate_quadratic_eq {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) ^ 2)⁻¹ •
        ∑ j : Fin (m ^ 2),
          ((midpointGrid 2 m j 0 : ℝ) ^ 2 +
            (midpointGrid 2 m j 0 : ℝ) * (midpointGrid 2 m j 1 : ℝ) +
            (midpointGrid 2 m j 1 : ℝ) ^ 2) =
      11 / 12 - 1 / (6 * (m : ℝ) ^ 2) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [smul_eq_mul, ← (gridEquiv 2 m).sum_comp]
  simp only [midpointGrid_apply, Equiv.symm_apply_apply]
  rw [← (finTwoArrowEquiv (Fin m)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_midpointCoord_val m, sum_midpointCoord_sq m hm]
  field_simp
  ring

/-- On `[0, 1]^2`, the bivariate quadratic polynomial `y₀² + y₀ y₁ + y₁²` has exact integral
`11 / 12` under `unitCubeMeasure 2`, and the `m ^ 2`-node Cartesian midpoint rule exhibits exact
second-order error `1 / (6 m²)` for all `m ≥ 1`. -/
theorem integral_unitCubeTwo_bivariate_quadratic_and_error :
    (∫ y : Fin 2 → I,
        ((y 0 : ℝ) ^ 2 + (y 0 : ℝ) * (y 1 : ℝ) + (y 1 : ℝ) ^ 2) ∂(unitCubeMeasure 2)) =
      11 / 12 ∧
      ∀ m : ℕ, 1 ≤ m →
        (∫ y : Fin 2 → I,
            ((y 0 : ℝ) ^ 2 + (y 0 : ℝ) * (y 1 : ℝ) + (y 1 : ℝ) ^ 2) ∂(unitCubeMeasure 2)) -
          ((m : ℝ) ^ 2)⁻¹ •
            ∑ j : Fin (m ^ 2),
              ((midpointGrid 2 m j 0 : ℝ) ^ 2 +
                (midpointGrid 2 m j 0 : ℝ) * (midpointGrid 2 m j 1 : ℝ) +
                (midpointGrid 2 m j 1 : ℝ) ^ 2) =
          1 / (6 * (m : ℝ) ^ 2) := by
  let P : C(Fin 2 → I, ℝ) :=
    ⟨fun y ↦ (y 0 : ℝ) ^ 2 + (y 0 : ℝ) * (y 1 : ℝ) + (y 1 : ℝ) ^ 2, by fun_prop⟩
  have hlim₁ : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹ • ∑ j : Fin (m ^ 2), P (midpointGrid 2 m j))
      atTop (𝓝 (∫ y : Fin 2 → I, P y ∂(unitCubeMeasure 2))) :=
    tendsto_midpointGrid_integral 2 P
  have hlim₂ : Tendsto (fun m : ℕ ↦ (11 / 12 : ℝ) - 1 / (6 * (m : ℝ) ^ 2))
      atTop (𝓝 (11 / 12 : ℝ)) := by
    simpa only [sub_zero, Function.comp_def] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 6)))
  have hev : (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹ • ∑ j : Fin (m ^ 2), P (midpointGrid 2 m j)) =ᶠ[atTop]
      fun m : ℕ ↦ (11 / 12 : ℝ) - 1 / (6 * (m : ℝ) ^ 2) := by
    rw [eventuallyEq_iff_exists_mem]
    exact ⟨Set.Ici 1, mem_atTop 1, fun m hm ↦ midpointGrid_bivariate_quadratic_eq hm⟩
  have hint : ∫ y : Fin 2 → I, P y ∂(unitCubeMeasure 2) = 11 / 12 :=
    tendsto_nhds_unique hlim₁ (hlim₂.congr' hev.symm)
  refine ⟨hint, fun m hm ↦ ?_⟩
  change (∫ y : Fin 2 → I, P y ∂(unitCubeMeasure 2)) - _ = _
  rw [hint, midpointGrid_bivariate_quadratic_eq hm]
  ring

end BivariateQuadratic

end Quadrature
