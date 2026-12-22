module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.Kernel.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Conductance Networks, Walk Kernels, and Simple-Graph Unit Conductances

Symmetric nonnegative edge-weight conductance networks `c : V → V → ℝ≥0` on finite vertex types,
their vertex and total conductances, the associated conductance random-walk Markov kernel
`conductanceKernel c`, the unnormalized vertex conductance measure `conductanceMeasure c`, and the
unit-conductance specialization to finite simple graphs (`SimpleGraph.unitConductance`,
`SimpleGraph.randomWalkKernel`, degree identity, and `2 * |E|` handshake formula).

## Main declarations

- `ProbabilityTheory.IsConductanceNetwork`, `ProbabilityTheory.vertexConductance`,
  `ProbabilityTheory.totalConductance`, `ProbabilityTheory.conductanceKernel`,
  `ProbabilityTheory.conductanceMeasure`: symmetric nonnegative conductance networks on finite
  vertex types, vertex and total conductances, conductance random-walk Markov kernel, and
  unnormalized vertex conductance measure.
- `ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure`:
  normalization of `conductanceMeasure c` to a probability measure when `0 < totalConductance c`.
- `SimpleGraph.unitConductance`, `SimpleGraph.randomWalkKernel`,
  `SimpleGraph.isConductanceNetwork_unitConductance`,
  `SimpleGraph.vertexConductance_unitConductance`,
  `SimpleGraph.totalConductance_unitConductance`: simple-graph unit conductance network, graph
  random-walk kernel, vertex degree identity, and `2 * |E|` handshake formula.

## References

* Tongseok Lim, *Axiomatic and Probabilistic Foundations for the Hodge-Theoretic Shapley Value*,
  arXiv:2106.15094 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Conductance networks, reversible walk kernels, and vertex measures -/

section ConductanceDefs

/-- A **conductance network** on a vertex type `V` is a symmetric nonnegative edge-weight kernel
`c : V → V → ℝ≥0` satisfying `c x y = c y x` for all `x, y : V`. -/
def IsConductanceNetwork {V : Type*} (c : V → V → ℝ≥0) : Prop :=
  ∀ x y, c x y = c y x

/-- Definitional expansion of `IsConductanceNetwork`. -/
theorem isConductanceNetwork_def {V : Type*} (c : V → V → ℝ≥0) :
    IsConductanceNetwork c ↔ ∀ x y, c x y = c y x := by rfl

/-- Characterization of `IsConductanceNetwork` as symmetry `c x y = c y x` for all `x, y : V`. -/
@[simp, grind =]
theorem isConductanceNetwork_iff {V : Type*} {c : V → V → ℝ≥0} :
    IsConductanceNetwork c ↔ ∀ x y, c x y = c y x := by rfl

/-- Symmetry of edge weights in a conductance network. -/
theorem IsConductanceNetwork.symm {V : Type*} {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c)
    (x y : V) : c x y = c y x :=
  hc x y

/-- Positive `[Nontrivial]` witness for `IsConductanceNetwork` on `Fin 2`. -/
example : ∃ (V : Type) (_ : Nontrivial V) (c : V → V → ℝ≥0),
    c ≠ 0 ∧ IsConductanceNetwork c := by
  refine ⟨Fin 2, inferInstance, fun x y ↦ if x ≠ y then 1 else 0, fun h0 ↦ ?_, fun x y ↦ ?_⟩
  · have h01 : (1 : ℝ≥0) = 0 := by simpa using congrFun (congrFun h0 0) 1
    exact one_ne_zero h01
  · by_cases hxy : x = y <;> simp [hxy, eq_comm]

/-- Negative `[Nontrivial]` witness for `IsConductanceNetwork` on `Fin 2`. -/
example : ∃ (V : Type) (_ : Nontrivial V) (c : V → V → ℝ≥0), ¬ IsConductanceNetwork c := by
  refine ⟨Fin 2, inferInstance, fun x y ↦ if x = 0 ∧ y = 1 then 1 else 0, fun hc ↦ ?_⟩
  have h01 : (1 : ℝ≥0) = 0 := by simpa using hc.symm 0 1
  exact one_ne_zero h01

variable {V : Type*} [Fintype V]

/-- The **vertex conductance** `π_c(x) = ∑ y, c(x, y)` of `c : V → V → ℝ≥0` at `x : V`. -/
noncomputable def vertexConductance (c : V → V → ℝ≥0) (x : V) : ℝ :=
  ∑ y : V, (c x y : ℝ)

/-- Definitional expansion of `vertexConductance`. -/
theorem vertexConductance_def (c : V → V → ℝ≥0) (x : V) :
    vertexConductance c x = ∑ y : V, (c x y : ℝ) := by rfl

/-- The **total network conductance** `C_tot(c) = ∑ x, π_c(x)` of `c : V → V → ℝ≥0`. -/
noncomputable def totalConductance (c : V → V → ℝ≥0) : ℝ :=
  ∑ x : V, vertexConductance c x

/-- Definitional expansion of `totalConductance`. -/
theorem totalConductance_def (c : V → V → ℝ≥0) :
    totalConductance c = ∑ x : V, vertexConductance c x := by rfl

/-- `totalConductance` expands as the double sum of all edge conductances `∑ x, ∑ y, c(x, y)`. -/
theorem totalConductance_eq_sum_sum (c : V → V → ℝ≥0) :
    totalConductance c = ∑ x : V, ∑ y : V, (c x y : ℝ) := by rfl

/-- Vertex conductance is nonnegative. -/
theorem vertexConductance_nonneg (c : V → V → ℝ≥0) (x : V) :
    0 ≤ vertexConductance c x :=
  Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

/-- Total network conductance is nonnegative. -/
theorem totalConductance_nonneg (c : V → V → ℝ≥0) :
    0 ≤ totalConductance c :=
  Finset.sum_nonneg fun x _ ↦ vertexConductance_nonneg c x

/-- Each incident conductance `(c x y : ℝ)` is bounded above by `vertexConductance c x`. -/
theorem le_vertexConductance (c : V → V → ℝ≥0) (x y : V) :
    (c x y : ℝ) ≤ vertexConductance c x :=
  Finset.single_le_sum (fun z _ ↦ NNReal.coe_nonneg (c x z)) (Finset.mem_univ y)

/-- Each vertex conductance `vertexConductance c x` is bounded above by `totalConductance c`. -/
theorem vertexConductance_le_totalConductance (c : V → V → ℝ≥0) (x : V) :
    vertexConductance c x ≤ totalConductance c :=
  Finset.single_le_sum (fun z _ ↦ vertexConductance_nonneg c z) (Finset.mem_univ x)

/-- A vertex has zero conductance iff every outgoing edge conductance from it vanishes. -/
@[simp, grind =]
theorem vertexConductance_eq_zero_iff (c : V → V → ℝ≥0) (x : V) :
    vertexConductance c x = 0 ↔ ∀ y, c x y = 0 := by
  simp only [vertexConductance]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ NNReal.coe_nonneg (c x y))]
  simp

end ConductanceDefs

section ConductanceKernel

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma sum_smul_dirac_singleton (w : V → ℝ≥0∞) (y : V) :
    (∑ z : V, w z • Measure.dirac z) {y} = w y := by
  classical
  have hterm : ∀ z : V, (w z • Measure.dirac z) {y} = if z = y then w z else 0 := fun z ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hzy : z = y
    · subst hzy; simp
    · simp [hzy]
  simp only [sum_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The **conductance random-walk Markov kernel** `𝓚_c` on a finite vertex set `V`: from `x : V`, it
transitions to `y` with probability `(c x y : ℝ) / vertexConductance c x` when
`vertexConductance c x > 0`, and stays at `x` via `Measure.dirac x` when
`vertexConductance c x = 0`. -/
noncomputable def conductanceKernel (c : V → V → ℝ≥0) : Kernel V V :=
  Kernel.ofFunOfCountable fun x ↦
    if vertexConductance c x = 0 then Measure.dirac x
    else ∑ y : V, ENNReal.ofReal ((c x y : ℝ) / vertexConductance c x) • Measure.dirac y

/-- Definitional expansion of `conductanceKernel`. -/
theorem conductanceKernel_def (c : V → V → ℝ≥0) :
    conductanceKernel c = Kernel.ofFunOfCountable fun x ↦
      if vertexConductance c x = 0 then Measure.dirac x
      else ∑ y : V, ENNReal.ofReal ((c x y : ℝ) / vertexConductance c x) • Measure.dirac y := by
  rfl

/-- Evaluation of `conductanceKernel c` at a vertex `x : V`. -/
theorem conductanceKernel_apply (c : V → V → ℝ≥0) (x : V) :
    conductanceKernel c x =
      if vertexConductance c x = 0 then Measure.dirac x
      else ∑ y : V, ENNReal.ofReal ((c x y : ℝ) / vertexConductance c x) • Measure.dirac y := by
  rfl

/-- `conductanceKernel c` is a Markov transition kernel on `V`. -/
instance instIsMarkovKernelConductanceKernel (c : V → V → ℝ≥0) :
    IsMarkovKernel (conductanceKernel c) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [conductanceKernel_apply]
  split_ifs with hx
  · simp
  · have hpos : 0 < vertexConductance c x :=
      lt_of_le_of_ne (vertexConductance_nonneg c x) (Ne.symm hx)
    simp only [sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ div_nonneg (NNReal.coe_nonneg _) hpos.le)]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← vertexConductance, mul_inv_cancel₀ hx, ENNReal.ofReal_one]

/-- At a vertex `x` with zero vertex conductance, `conductanceKernel c x` is `Measure.dirac x`. -/
@[simp, grind =]
theorem conductanceKernel_apply_of_eq_zero {c : V → V → ℝ≥0} {x : V}
    (hx : vertexConductance c x = 0) :
    conductanceKernel c x = Measure.dirac x := by
  rw [conductanceKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- At a vertex `x` with positive vertex conductance, the `ℝ≥0∞`-valued transition probability from
`x` to `y` is `ENNReal.ofReal ((c x y : ℝ) / vertexConductance c x)`. -/
@[simp, grind =]
theorem conductanceKernel_apply_singleton_of_pos {c : V → V → ℝ≥0} {x : V}
    (hx : 0 < vertexConductance c x) (y : V) :
    conductanceKernel c x {y} = ENNReal.ofReal ((c x y : ℝ) / vertexConductance c x) := by
  rw [conductanceKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne',
    sum_smul_dirac_singleton]

/-- At a vertex `x` with positive vertex conductance, the real-valued transition probability from
`x` to `y` is `(c x y : ℝ) / vertexConductance c x`. -/
@[simp, grind =]
theorem conductanceKernel_real_singleton_of_pos {c : V → V → ℝ≥0} {x : V}
    (hx : 0 < vertexConductance c x) (y : V) :
    (conductanceKernel c x).real {y} = (c x y : ℝ) / vertexConductance c x := by
  rw [Measure.real, conductanceKernel_apply_singleton_of_pos hx,
    ENNReal.toReal_ofReal (div_nonneg (NNReal.coe_nonneg _) hx.le)]

end ConductanceKernel

section ConductanceMeasure

variable {V : Type*} [Fintype V] [MeasurableSpace V]

/-- The **unnormalized vertex conductance measure** `μ_c = ∑ x, π_c(x) • δ_x` on `V`. -/
noncomputable def conductanceMeasure (c : V → V → ℝ≥0) : Measure V :=
  ∑ x : V, ENNReal.ofReal (vertexConductance c x) • Measure.dirac x

/-- Definitional expansion of `conductanceMeasure`. -/
theorem conductanceMeasure_def (c : V → V → ℝ≥0) :
    conductanceMeasure c =
      ∑ x : V, ENNReal.ofReal (vertexConductance c x) • Measure.dirac x := by rfl

/-- The conductance measure of a singleton `{x}` equals `ENNReal.ofReal (vertexConductance c x)`. -/
@[simp, grind =]
theorem conductanceMeasure_singleton [MeasurableSingletonClass V] (c : V → V → ℝ≥0) (x : V) :
    conductanceMeasure c {x} = ENNReal.ofReal (vertexConductance c x) :=
  sum_smul_dirac_singleton _ x

/-- The total mass of `conductanceMeasure c` equals `ENNReal.ofReal (totalConductance c)`. -/
@[simp, grind =]
theorem conductanceMeasure_univ (c : V → V → ℝ≥0) :
    conductanceMeasure c Set.univ = ENNReal.ofReal (totalConductance c) := by
  simp only [conductanceMeasure, sum_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, totalConductance]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ vertexConductance_nonneg c x)]

/-- `conductanceMeasure c` is a finite measure on `V`. -/
instance instIsFiniteMeasureConductanceMeasure (c : V → V → ℝ≥0) :
    IsFiniteMeasure (conductanceMeasure c) :=
  ⟨by rw [conductanceMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- When `0 < totalConductance c`, normalizing `conductanceMeasure c` by
`(ENNReal.ofReal (totalConductance c))⁻¹` yields a probability measure on `V`. -/
theorem isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure {c : V → V → ℝ≥0}
    (htot : 0 < totalConductance c) :
    IsProbabilityMeasure ((ENNReal.ofReal (totalConductance c))⁻¹ • conductanceMeasure c) :=
  ⟨by rw [smul_apply, smul_eq_mul, conductanceMeasure_univ,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr htot).ne' ENNReal.ofReal_ne_top]⟩

end ConductanceMeasure

end ProbabilityTheory

/-! ### Simple-graph unit conductance network and random-walk kernel -/

namespace SimpleGraph

section GraphConductance

/-- The **unit conductance network** `c_G` of a simple graph `G : SimpleGraph V`, assigning edge
conductance `1` when `G.Adj x y` and `0` otherwise. -/
noncomputable def unitConductance {V : Type*} (G : SimpleGraph V) (x y : V) : ℝ≥0 := by
  classical
  exact if G.Adj x y then 1 else 0

/-- Definitional expansion of `SimpleGraph.unitConductance`. -/
theorem unitConductance_def {V : Type*} (G : SimpleGraph V) (x y : V) :
    G.unitConductance x y =
      @ite ℝ≥0 (G.Adj x y) (Classical.propDecidable (G.Adj x y)) 1 0 := by rfl

/-- Adjacent vertices in `G` have unit conductance `1`. -/
@[simp, grind =]
theorem unitConductance_of_adj {V : Type*} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    G.unitConductance x y = 1 := by
  classical
  exact (unitConductance_def G x y).trans (ite_eq_left_iff.mpr fun hn ↦ absurd h hn)

/-- Non-adjacent vertices in `G` have unit conductance `0`. -/
@[simp, grind =]
theorem unitConductance_of_not_adj {V : Type*} {G : SimpleGraph V} {x y : V} (h : ¬ G.Adj x y) :
    G.unitConductance x y = 0 := by
  classical
  exact (unitConductance_def G x y).trans (ite_eq_right_iff.mpr fun hy ↦ absurd hy h)

/-- A simple graph has zero self-loop conductance `G.unitConductance x x = 0`. -/
theorem unitConductance_self {V : Type*} (G : SimpleGraph V) (x : V) :
    G.unitConductance x x = 0 :=
  unitConductance_of_not_adj (G.loopless.irrefl x)

/-- For every simple graph `G`, `G.unitConductance` is a symmetric conductance network. -/
theorem isConductanceNetwork_unitConductance {V : Type*} (G : SimpleGraph V) :
    IsConductanceNetwork G.unitConductance := fun x y ↦ by
  by_cases h : G.Adj x y
  · rw [unitConductance_of_adj h, unitConductance_of_adj h.symm]
  · rw [unitConductance_of_not_adj h, unitConductance_of_not_adj fun hyx ↦ h hyx.symm]

/-- The **simple-graph random-walk Markov kernel** `𝓚_G := conductanceKernel G.unitConductance` on a
finite simple graph `G`. -/
noncomputable def randomWalkKernel {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) : Kernel V V :=
  conductanceKernel G.unitConductance

/-- Definitional expansion of `SimpleGraph.randomWalkKernel`. -/
theorem randomWalkKernel_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) :
    G.randomWalkKernel = conductanceKernel G.unitConductance := by rfl

/-- `G.randomWalkKernel` is a Markov kernel. -/
instance instIsMarkovKernelRandomWalkKernel {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) :
    IsMarkovKernel G.randomWalkKernel := by
  rw [randomWalkKernel_def]; infer_instance

/-- In `G.unitConductance`, the vertex conductance at `x` equals `(G.neighborSet x).ncard`. -/
theorem vertexConductance_unitConductance {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    vertexConductance G.unitConductance x = ((G.neighborSet x).ncard : ℝ) := by
  classical
  rw [vertexConductance_def, G.ncard_neighborSet x]
  have hfin : G.neighborFinset x = Finset.univ.filter (fun y ↦ G.Adj x y) := by
    ext y; simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hfin, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : G.Adj x y <;> simp [h]

/-- **Handshake formula for `G.unitConductance`.** The total conductance of `G.unitConductance`
equals twice the number of undirected edges `2 * (G.edgeSet.ncard : ℝ)`. -/
theorem totalConductance_unitConductance {V : Type*} [Fintype V] (G : SimpleGraph V) :
    totalConductance G.unitConductance = 2 * (G.edgeSet.ncard : ℝ) := by
  classical
  rw [totalConductance_def]
  simp_rw [vertexConductance_unitConductance, G.ncard_neighborSet]
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges.trans (congrArg (2 * ·) hcard)

end GraphConductance

end SimpleGraph

end
