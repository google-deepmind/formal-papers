module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.Matrix

/-!
# Finite Dirichlet Problems and Discrete Edge Extremal Length

Develops the maximum principle, existence, uniqueness, and `C^∞` parameter dependence for the
finite discrete Dirichlet problem on locally finite conductance networks, followed by edge-metric
extremal length (variational edge conductance and resistance, extremal recurrence, single-finset
propagation, and the discrete Liouville property) together with concrete `[Nontrivial]` witnesses
on `Fin 3` and `ℕ`. Vertex extremal length and VEL-parabolicity live in the companion module
`PaperLib.Probability.RandomWalk.ElectricalNetwork.VertexExtremalLength`.

## Main declarations

- `ProbabilityTheory.IsDiscreteHarmonicOn`, `ProbabilityTheory.conductanceExtBoundary`,
  `ProbabilityTheory.discreteLaplacian_max_on_boundary`,
  `ProbabilityTheory.discreteLaplacian_min_on_boundary`,
  `ProbabilityTheory.discreteLaplacian_max_on_compl`,
  `ProbabilityTheory.discreteLaplacian_min_on_compl`,
  `ProbabilityTheory.abs_le_sup_boundary_of_isDiscreteHarmonicOn`: discrete harmonicity on subsets,
  finite exterior boundary, and sharp maximum, minimum, and `L^∞` modulus principles.
- `ProbabilityTheory.dirichletMatrix`, `ProbabilityTheory.posDef_dirichletMatrix`,
  `ProbabilityTheory.det_dirichletMatrix_pos`, `ProbabilityTheory.isUnit_det_dirichletMatrix`,
  `ProbabilityTheory.dirichletSolution`, `ProbabilityTheory.existsUnique_dirichletSolution`,
  `ProbabilityTheory.realDirichletMatrix`, `ProbabilityTheory.realDirichletSolution`,
  `ProbabilityTheory.isOpen_det_realDirichletMatrix_ne_zero`,
  `ProbabilityTheory.contDiffOn_dirichletSolution`: grounded Dirichlet matrix, positive
  definiteness, unique extension, and `C^∞` parameter smoothness.
- `ProbabilityTheory.IsEdgeMetricAdmissible`, `ProbabilityTheory.edgeMetricEnergy`,
  `ProbabilityTheory.edgeConductance`, `ProbabilityTheory.edgeResistance`,
  `ProbabilityTheory.edgeConductanceToInf`, `ProbabilityTheory.edgeResistanceToInf`,
  `ProbabilityTheory.IsExtremalRecurrent`,
  `ProbabilityTheory.isExtremalRecurrent_of_exists_finset`,
  `ProbabilityTheory.hasLiouvilleProperty_of_isExtremalRecurrent`: discrete edge extremal length,
  extremal recurrence, single-finset propagation, and the discrete Liouville property.
- `ProbabilityTheory.isDiscreteHarmonicOn_fin_three_path_linear`,
  `ProbabilityTheory.not_isDiscreteHarmonicOn_fin_three_path_bump`,
  `ProbabilityTheory.isExtremalRecurrent_singleEdge_nat`,
  `ProbabilityTheory.not_isExtremalRecurrent_expHalfLine_nat`: positive and negative `[Nontrivial]`
  witnesses on `Fin 3` and `ℕ`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### Maximum principle and well-posedness of the finite Dirichlet problem -/

section FiniteDirichlet

/-- A potential `u : V → ℝ` is **discrete harmonic on a subset `S`** for `c : V → V → ℝ≥0` if
`discreteLaplacian c u i = 0` for every vertex `i ∈ S`. -/
def IsDiscreteHarmonicOn {V : Type*} (c : V → V → ℝ≥0) (S : Set V) (u : V → ℝ) : Prop :=
  ∀ i ∈ S, discreteLaplacian c u i = 0

theorem isDiscreteHarmonicOn_def {V : Type*} (c : V → V → ℝ≥0) (S : Set V) (u : V → ℝ) :
    IsDiscreteHarmonicOn c S u ↔ ∀ i ∈ S, discreteLaplacian c u i = 0 := by rfl

@[simp, grind =]
theorem isDiscreteHarmonicOn_iff {V : Type*} {c : V → V → ℝ≥0} {S : Set V} {u : V → ℝ} :
    IsDiscreteHarmonicOn c S u ↔ ∀ i ∈ S, discreteLaplacian c u i = 0 := by rfl

theorem isDiscreteHarmonicOn_empty {V : Type*} (c : V → V → ℝ≥0) (u : V → ℝ) :
    IsDiscreteHarmonicOn c ∅ u := by simp

theorem isDiscreteHarmonicOn_univ_iff {V : Type*} {c : V → V → ℝ≥0} {u : V → ℝ} :
    IsDiscreteHarmonicOn c Set.univ u ↔ IsDiscreteHarmonic c u := by simp [isDiscreteHarmonic_iff]

/-- Negation preserves `IsDiscreteHarmonicOn`. -/
theorem IsDiscreteHarmonicOn.neg {V : Type*} {c : V → V → ℝ≥0} {S : Set V} {u : V → ℝ}
    (hu : IsDiscreteHarmonicOn c S u) : IsDiscreteHarmonicOn c S (-u) := fun i hi ↦ by
  have heq : (-u : V → ℝ) = (-1 : ℝ) • u := funext fun _ ↦ by simp
  rw [heq, discreteLaplacian_smul, hu i hi, mul_zero]

/-- On a locally finite conductance network, differences preserve `IsDiscreteHarmonicOn`. -/
theorem IsDiscreteHarmonicOn.sub {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {S : Set V} {u v : V → ℝ}
    (hu : IsDiscreteHarmonicOn c S u) (hv : IsDiscreteHarmonicOn c S v) :
    IsDiscreteHarmonicOn c S (u - v) :=
  fun i hi ↦ by rw [discreteLaplacian_sub (hc.finite_support i), hu i hi, hv i hi, sub_zero]

/-- If `(conductanceSupportGraph c).Connected` and `(V₀ : Set V) ≠ Set.univ`, every vertex of `V₀`
is reachable in `conductanceSupportGraph c` from some vertex outside `V₀`. -/
theorem reachable_compl_of_connected {V : Type*} {c : V → V → ℝ≥0}
    (hconn : (conductanceSupportGraph c).Connected) {V₀ : Finset V}
    (hne : (V₀ : Set V) ≠ Set.univ) :
    ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w := by
  have ⟨w, hw⟩ : ∃ w, w ∉ V₀ := by
    by_contra! hall; exact hne (Set.eq_univ_of_forall fun w ↦ Finset.mem_coe.mpr (hall w))
  exact fun v _ ↦ ⟨w, hw, hconn v w⟩

/-- The **finite exterior vertex boundary** of `V₀ : Finset V` in `conductanceSupportGraph c`,
consisting of all `b ∉ V₀` adjacent to `V₀` (defaulting to `∅` if infinite). -/
noncomputable def conductanceExtBoundary {V : Type*} (c : V → V → ℝ≥0) (V₀ : Finset V) :
    Finset V := by
  classical
  exact if h : {b | b ∉ V₀ ∧ ∃ a ∈ V₀, (conductanceSupportGraph c).Adj a b}.Finite then
    h.toFinset else ∅

theorem conductanceExtBoundary_def {V : Type*} (c : V → V → ℝ≥0) (V₀ : Finset V) :
    conductanceExtBoundary c V₀ =
      @dite (Finset V) ({b | b ∉ V₀ ∧ ∃ a ∈ V₀, (conductanceSupportGraph c).Adj a b}.Finite)
        (Classical.propDecidable _) (fun h ↦ h.toFinset) (fun _ ↦ ∅) := by
  classical
  change (if h : {b | b ∉ V₀ ∧ ∃ a ∈ V₀, (conductanceSupportGraph c).Adj a b}.Finite then
    h.toFinset else ∅) = _; congr

private lemma finite_extBoundarySet {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (V₀ : Finset V) :
    {b | b ∉ V₀ ∧ ∃ a ∈ V₀, (conductanceSupportGraph c).Adj a b}.Finite := by
  classical
  refine ((V₀.biUnion fun a ↦ (hc.finite_support a).toFinset).finite_toSet).subset fun b hb ↦ ?_
  rcases hb with ⟨-, a, ha, hadj⟩
  rw [conductanceSupportGraph_adj, hc.symm b a, or_self] at hadj
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
    ⟨a, ha, (hc.finite_support a).mem_toFinset.mpr (by simpa using hadj.2.ne')⟩)

@[grind =]
theorem mem_conductanceExtBoundary_iff {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {V₀ : Finset V} {b : V} :
    b ∈ conductanceExtBoundary c V₀ ↔
      b ∉ V₀ ∧ ∃ a ∈ V₀, (conductanceSupportGraph c).Adj a b := by
  rw [conductanceExtBoundary_def]
  split_ifs with h
  · exact h.mem_toFinset
  · exact absurd (finite_extBoundarySet hc V₀) h

/-- `V₀` and `conductanceExtBoundary c V₀` are disjoint when `c` is locally finite. -/
theorem disjoint_conductanceExtBoundary {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (V₀ : Finset V) :
    Disjoint V₀ (conductanceExtBoundary c V₀) :=
  Finset.disjoint_left.mpr fun _ hx hbx ↦ ((mem_conductanceExtBoundary_iff hc).mp hbx).1 hx

/-- Nonemptiness of `conductanceExtBoundary c V₀` when `V₀` is nonempty and reaches `V₀ᶜ`. -/
theorem conductanceExtBoundary_nonempty {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w)
    (hV₀ : V₀.Nonempty) : (conductanceExtBoundary c V₀).Nonempty := by
  obtain ⟨v, hv⟩ := hV₀
  obtain ⟨w, hw, ⟨p⟩⟩ := hreach v hv
  obtain ⟨d, -, hdfst, hdsnd⟩ := p.exists_boundary_dart (V₀ : Set V) hv hw
  exact ⟨d.snd, (mem_conductanceExtBoundary_iff hc).mpr ⟨hdsnd, d.fst, hdfst, d.adj⟩⟩

/-- **Sharp exterior-boundary maximum principle.** On a locally finite conductance network `c`, if
every vertex of `V₀ : Finset V` reaches `V₀ᶜ` in `conductanceSupportGraph c` and `u` is discrete
harmonic on `V₀`, then `∀ i ∈ V₀, ∃ b ∈ conductanceExtBoundary c V₀, u i ≤ u b`. -/
theorem discreteLaplacian_max_on_boundary {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w)
    {u : V → ℝ} (hu : IsDiscreteHarmonicOn c V₀ u) :
    ∀ i ∈ V₀, ∃ b ∈ conductanceExtBoundary c V₀, u i ≤ u b := by
  classical
  intro i hi
  by_contra! hlt
  obtain ⟨x₀, hx₀, hmax⟩ := V₀.exists_max_image u ⟨i, hi⟩
  obtain ⟨w, hw, ⟨p⟩⟩ := hreach x₀ hx₀
  obtain ⟨d, -, ⟨haV₀, hua⟩, hdsnd⟩ :=
    p.exists_boundary_dart {x | x ∈ V₀ ∧ u x = u x₀} ⟨hx₀, rfl⟩ (fun h ↦ hw h.1)
  have hcab_pos : 0 < (c d.fst d.snd : ℝ) := by
    have hadj := d.adj
    rw [conductanceSupportGraph_adj, hc.symm d.snd d.fst, or_self] at hadj
    exact NNReal.coe_pos.mpr hadj.2
  have hub_lt : u d.snd < u x₀ := by
    by_cases hbV₀ : d.snd ∈ V₀
    · exact lt_of_le_of_ne (hmax d.snd hbV₀) fun heq ↦ hdsnd ⟨hbV₀, heq⟩
    · exact (hlt d.snd ((mem_conductanceExtBoundary_iff hc).mpr
        ⟨hbV₀, d.fst, haV₀, d.adj⟩)).trans_le (hmax i hi)
  let N : Finset V := (hc.finite_support d.fst).toFinset
  have hlap : discreteLaplacian c u d.fst = ∑ y ∈ N, (c d.fst y : ℝ) * (u y - u d.fst) := by
    rw [discreteLaplacian_def]
    refine finsum_eq_sum_of_support_subset _ fun y hy ↦ ?_
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, NNReal.coe_eq_zero] at hy
    exact Finset.mem_coe.mpr ((hc.finite_support d.fst).mem_toFinset.mpr hy.1)
  have hnonpos : ∀ y ∈ N, (c d.fst y : ℝ) * (u y - u d.fst) ≤ 0 := fun y hy ↦ by
    have hcy : 0 < c d.fst y := pos_iff_ne_zero.mpr ((hc.finite_support d.fst).mem_toFinset.mp hy)
    by_cases hya : y = d.fst
    · subst hya; simp
    · have huy : u y ≤ u x₀ := by
        by_cases hyV₀ : y ∈ V₀
        · exact hmax y hyV₀
        · exact ((hlt y ((mem_conductanceExtBoundary_iff hc).mpr ⟨hyV₀, d.fst, haV₀,
            (conductanceSupportGraph_adj c _ _).mpr ⟨Ne.symm hya, Or.inl hcy⟩⟩)).trans_le
            (hmax i hi)).le
      exact mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (by linarith)
  have hbN : d.snd ∈ N := (hc.finite_support d.fst).mem_toFinset.mpr (by simpa using hcab_pos.ne')
  have hneg_b : (c d.fst d.snd : ℝ) * (u d.snd - u d.fst) < 0 :=
    mul_neg_of_pos_of_neg hcab_pos (by linarith)
  have hrest : ∑ y ∈ N.erase d.snd, (c d.fst y : ℝ) * (u y - u d.fst) ≤ 0 :=
    Finset.sum_nonpos fun y hy ↦ hnonpos y (Finset.mem_of_mem_erase hy)
  have hsplit := (Finset.add_sum_erase N (fun y ↦ (c d.fst y : ℝ) * (u y - u d.fst)) hbN).symm
  linarith [hu d.fst haV₀, hlap]

/-- **Sharp exterior-boundary minimum principle.** Under the hypotheses of
`discreteLaplacian_max_on_boundary`, `∀ i ∈ V₀, ∃ b ∈ conductanceExtBoundary c V₀, u b ≤ u i`. -/
theorem discreteLaplacian_min_on_boundary {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w)
    {u : V → ℝ} (hu : IsDiscreteHarmonicOn c V₀ u) :
    ∀ i ∈ V₀, ∃ b ∈ conductanceExtBoundary c V₀, u b ≤ u i := fun i hi ↦
  let ⟨b, hb, hle⟩ := discreteLaplacian_max_on_boundary hc hreach hu.neg i hi
  ⟨b, hb, neg_le_neg_iff.mp hle⟩

/-- **Complement maximum principle.** Under the hypotheses of `discreteLaplacian_max_on_boundary`,
`∀ i ∈ V₀, ∃ b ∈ V₀ᶜ, u i ≤ u b`. -/
theorem discreteLaplacian_max_on_compl {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w)
    {u : V → ℝ} (hu : IsDiscreteHarmonicOn c V₀ u) :
    ∀ i ∈ V₀, ∃ b ∈ (V₀ : Set V)ᶜ, u i ≤ u b := fun i hi ↦
  let ⟨b, hb, hle⟩ := discreteLaplacian_max_on_boundary hc hreach hu i hi
  ⟨b, ((mem_conductanceExtBoundary_iff hc).mp hb).1, hle⟩

/-- **Complement minimum principle.** Under the hypotheses of `discreteLaplacian_max_on_boundary`,
`∀ i ∈ V₀, ∃ b ∈ V₀ᶜ, u b ≤ u i`. -/
theorem discreteLaplacian_min_on_compl {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w)
    {u : V → ℝ} (hu : IsDiscreteHarmonicOn c V₀ u) :
    ∀ i ∈ V₀, ∃ b ∈ (V₀ : Set V)ᶜ, u b ≤ u i := fun i hi ↦
  let ⟨b, hb, hle⟩ := discreteLaplacian_min_on_boundary hc hreach hu i hi
  ⟨b, ((mem_conductanceExtBoundary_iff hc).mp hb).1, hle⟩

/-- **Exterior-boundary `L^∞` maximum modulus estimate.** For nonempty `V₀ : Finset V` reaching
`V₀ᶜ`, `|u i|` is bounded on `V₀` by `max_{b ∈ conductanceExtBoundary c V₀} |u b|`. -/
theorem abs_le_sup_boundary_of_isDiscreteHarmonicOn {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w)
    (hV₀ : V₀.Nonempty) {u : V → ℝ} (hu : IsDiscreteHarmonicOn c V₀ u) :
    ∀ i ∈ V₀,
      |u i| ≤ (conductanceExtBoundary c V₀).sup'
        (conductanceExtBoundary_nonempty hc hreach hV₀) (fun b ↦ |u b|) := by
  intro i hi
  obtain ⟨b₁, hb₁, hmax⟩ := discreteLaplacian_max_on_boundary hc hreach hu i hi
  obtain ⟨b₂, hb₂, hmin⟩ := discreteLaplacian_min_on_boundary hc hreach hu i hi
  by_cases hui : 0 ≤ u i
  · exact (abs_of_nonneg hui).trans_le
      (hmax.trans ((le_abs_self _).trans (Finset.le_sup' (fun b ↦ |u b|) hb₁)))
  · exact (abs_of_neg (lt_of_not_ge hui)).trans_le
      ((neg_le_neg hmin).trans ((neg_le_abs _).trans (Finset.le_sup' (fun b ↦ |u b|) hb₂)))

section DecidableDirichlet

variable {V : Type*} [DecidableEq V]

/-- The **grounded Dirichlet matrix** on `V₀ : Finset V` for `c : V → V → ℝ≥0`, with diagonal
`∑ᶠ k ≠ i, c(i, k)` (equal to `infVertexConductance c i` when `c i i = 0`) and off-diagonal
`-c(i, j)`. -/
noncomputable def dirichletMatrix (c : V → V → ℝ≥0) (V₀ : Finset V) : Matrix V₀ V₀ ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ᶠ k : V, (if k = (i : V) then 0 else (c i k : ℝ)) else -(c i j : ℝ)

theorem dirichletMatrix_def (c : V → V → ℝ≥0) (V₀ : Finset V) (i j : V₀) :
    dirichletMatrix c V₀ i j =
      if i = j then ∑ᶠ k : V, (if k = (i : V) then 0 else (c i k : ℝ)) else -(c i j : ℝ) := by rfl

@[simp, grind =]
theorem dirichletMatrix_apply_diag (c : V → V → ℝ≥0) (V₀ : Finset V) (i : V₀) :
    dirichletMatrix c V₀ i i = ∑ᶠ k : V, (if k = (i : V) then 0 else (c i k : ℝ)) := by
  simp [dirichletMatrix_def]

/-- When `c i i = 0`, `dirichletMatrix c V₀ i i` equals `infVertexConductance c i`. -/
theorem dirichletMatrix_apply_diag_of_loopless {c : V → V → ℝ≥0} (V₀ : Finset V) (i : V₀)
    (hii : c i i = 0) : dirichletMatrix c V₀ i i = infVertexConductance c i := by
  rw [dirichletMatrix_apply_diag, infVertexConductance_def]
  refine finsum_congr fun k ↦ ?_
  split_ifs with hk
  · subst hk; simp [hii]
  · rfl

@[simp, grind =]
theorem dirichletMatrix_apply_ne (c : V → V → ℝ≥0) (V₀ : Finset V) {i j : V₀} (hij : i ≠ j) :
    dirichletMatrix c V₀ i j = -(c i j : ℝ) := by simp [dirichletMatrix_def, hij]

/-- Symmetry of `dirichletMatrix c V₀` for any conductance network `c`. -/
theorem isSymm_dirichletMatrix {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (V₀ : Finset V) :
    (dirichletMatrix c V₀).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [dirichletMatrix_apply_ne c V₀ hij, dirichletMatrix_apply_ne c V₀ (Ne.symm hij), hc.symm j i]

/-- `dirichletMatrix c V₀` is Hermitian over `ℝ` for any conductance network `c`. -/
theorem isHermitian_dirichletMatrix {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c)
    (V₀ : Finset V) : (dirichletMatrix c V₀).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_dirichletMatrix hc V₀)

private lemma dirichletMatrix_diag_eq_sum {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (V₀ : Finset V) (i : V₀) :
    dirichletMatrix c V₀ i i =
      (∑ j : V₀, if j = i then (0 : ℝ) else (c i j : ℝ)) +
        ∑ b ∈ conductanceExtBoundary c V₀, (c i b : ℝ) := by
  rw [dirichletMatrix_apply_diag]
  let f : V → ℝ := fun k ↦ if k = (i : V) then 0 else (c i k : ℝ)
  have hsupp : Function.support f ⊆ ((V₀ ∪ conductanceExtBoundary c V₀ : Finset V) : Set V) := by
    intro k hk
    simp only [f, Function.mem_support, ne_eq, ite_eq_left_iff, not_forall,
      NNReal.coe_eq_zero] at hk
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe]
    exact (em (k ∈ V₀)).imp id fun hkV₀ ↦ (mem_conductanceExtBoundary_iff hc).mpr
      ⟨hkV₀, i, i.property, (conductanceSupportGraph_adj c _ _).mpr
        ⟨Ne.symm hk.1, Or.inl (pos_iff_ne_zero.mpr hk.2)⟩⟩
  change (∑ᶠ k : V, f k) = _
  rw [finsum_eq_sum_of_support_subset f hsupp,
    Finset.sum_union (disjoint_conductanceExtBoundary hc V₀), ← Finset.sum_attach V₀]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [f]
    · simp [f, hji, show (j : V) ≠ (i : V) from fun h ↦ hji (Subtype.ext h)]
  · exact Finset.sum_congr rfl fun b hb ↦ by
      simp [f, show b ≠ (i : V) from fun h ↦ ((mem_conductanceExtBoundary_iff hc).mp hb).1
        (h ▸ i.property)]

private lemma dirichletMatrix_mulVec_apply {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (V₀ : Finset V) (v : V₀ → ℝ) (i : V₀) :
    (dirichletMatrix c V₀ *ᵥ v) i =
      (∑ j : V₀, (c i j : ℝ) * (v i - v j)) +
        (∑ b ∈ conductanceExtBoundary c V₀, (c i b : ℝ)) * v i := by
  rw [Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ dirichletMatrix c V₀ i j * v j) (Finset.mem_univ i),
    dirichletMatrix_diag_eq_sum hc V₀ i, add_mul, add_right_comm]
  congr 1
  have herase : ∑ j ∈ Finset.univ.erase i, dirichletMatrix c V₀ i j * v j =
      ∑ j : V₀, if j = i then 0 else (-(c i j : ℝ)) * v j := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : V₀ ↦ if j = i then 0 else (-(c i j : ℝ)) * v j) (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne := Finset.ne_of_mem_erase hj
    simp [hne, dirichletMatrix_apply_ne c V₀ (Ne.symm hne)]
  rw [Finset.sum_mul, herase, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]; ring

/-- **Quadratic form identity for `dirichletMatrix`.** Expresses `v ⬝ᵥ (dirichletMatrix c V₀ *ᵥ v)`
as interior Dirichlet energy plus grounded boundary energy. -/
theorem dotProduct_dirichletMatrix_mulVec {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (V₀ : Finset V) (v : V₀ → ℝ) :
    v ⬝ᵥ (dirichletMatrix c V₀ *ᵥ v) =
      (1 / 2 : ℝ) * (∑ i : V₀, ∑ j : V₀, (c i j : ℝ) * (v i - v j) ^ 2) +
        ∑ i : V₀, ∑ b ∈ conductanceExtBoundary c V₀, (c i b : ℝ) * v i ^ 2 := by
  simp only [dotProduct]
  have hrow : ∀ i : V₀, v i * (dirichletMatrix c V₀ *ᵥ v) i =
      (∑ j : V₀, (c i j : ℝ) * (v i * (v i - v j))) +
        ∑ b ∈ conductanceExtBoundary c V₀, (c i b : ℝ) * v i ^ 2 := fun i ↦ by
    rw [dirichletMatrix_mulVec_apply hc V₀ v i, mul_add, Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hrow, Finset.sum_add_distrib]
  congr 1
  let S1 : ℝ := ∑ i : V₀, ∑ j : V₀, (c i j : ℝ) * (v i * (v i - v j))
  let S2 : ℝ := ∑ i : V₀, ∑ j : V₀, (c i j : ℝ) * (v j * (v j - v i))
  have hswap : S1 = S2 := by
    dsimp only [S1, S2]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hc.symm j i]
  have hsum : S1 + S2 = ∑ i : V₀, ∑ j : V₀, (c i j : ℝ) * (v i - v j) ^ 2 := by
    dsimp only [S1, S2]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  change S1 = _; linarith

/-- **Strict positive definiteness of `dirichletMatrix`.** When `c` is locally finite and every
vertex of `V₀` reaches `V₀ᶜ` in `conductanceSupportGraph c`, `(dirichletMatrix c V₀).PosDef`. -/
theorem posDef_dirichletMatrix {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c)
    {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w) :
    (dirichletMatrix c V₀).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_dirichletMatrix (isLocallyFiniteConductance_iff.mp hc).1 V₀) fun v hv ↦ ?_
  rw [star_trivial]
  have hsum1_nn : 0 ≤ ∑ i : V₀, ∑ j : V₀, (c i j : ℝ) * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum2_nn : 0 ≤ ∑ i : V₀, ∑ b ∈ conductanceExtBoundary c V₀, (c i b : ℝ) * v i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hquad : 0 ≤ v ⬝ᵥ (dirichletMatrix c V₀ *ᵥ v) := by
    rw [dotProduct_dirichletMatrix_mulVec hc V₀ v]; positivity
  refine lt_of_le_of_ne hquad fun hzero ↦ ?_
  have hzero' := hzero.symm
  rw [dotProduct_dirichletMatrix_mulVec hc V₀ v] at hzero'
  have hsum1_zero : ∑ i : V₀, ∑ j : V₀, (c i j : ℝ) * (v i - v j) ^ 2 = 0 := by linarith
  have hsum2_zero :
      ∑ i : V₀, ∑ b ∈ conductanceExtBoundary c V₀, (c i b : ℝ) * v i ^ 2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    at hsum1_zero hsum2_zero
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  obtain ⟨w, hw, ⟨p⟩⟩ := hreach i₀ i₀.property
  obtain ⟨d, -, ⟨ha, hva⟩, hdsnd⟩ := p.exists_boundary_dart
    {x | ∃ hx : x ∈ V₀, v ⟨x, hx⟩ ≠ 0} ⟨i₀.property, hi₀⟩ (fun ⟨hx, _⟩ ↦ hw hx)
  have hcab : 0 < (c d.fst d.snd : ℝ) := by
    have hadj := d.adj
    rw [conductanceSupportGraph_adj, hc.symm d.snd d.fst, or_self] at hadj
    exact NNReal.coe_pos.mpr hadj.2
  by_cases hb : d.snd ∈ V₀
  · have hvb : v ⟨d.snd, hb⟩ = 0 := not_not.mp fun hne ↦ hdsnd ⟨hb, hne⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
      (hsum1_zero ⟨d.fst, ha⟩ (Finset.mem_univ _)) ⟨d.snd, hb⟩ (Finset.mem_univ _)
    rw [hvb, sub_zero, mul_eq_zero, sq_eq_zero_iff] at h1
    exact h1.elim hcab.ne' hva
  · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
      (hsum2_zero ⟨d.fst, ha⟩ (Finset.mem_univ _)) d.snd
      ((mem_conductanceExtBoundary_iff hc).mpr ⟨hb, d.fst, ha, d.adj⟩)
    rw [mul_eq_zero, sq_eq_zero_iff] at h2
    exact h2.elim hcab.ne' hva

/-- Strict positivity of `(dirichletMatrix c V₀).det` when every vertex of `V₀` reaches `V₀ᶜ`. -/
theorem det_dirichletMatrix_pos {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c)
    {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w) :
    0 < (dirichletMatrix c V₀).det :=
  (posDef_dirichletMatrix hc hreach).det_pos

/-- Invertibility (`IsUnit det`) of `dirichletMatrix c V₀` when every vertex of `V₀` reaches
`V₀ᶜ`. -/
theorem isUnit_det_dirichletMatrix {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c)
    {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w) :
    IsUnit (dirichletMatrix c V₀).det :=
  isUnit_iff_ne_zero.mpr (det_dirichletMatrix_pos hc hreach).ne'

/-- The **finite Dirichlet solution** on `V₀ : Finset V` with boundary data `f : V → ℝ` outside
`V₀`, equal to `((dirichletMatrix c V₀)⁻¹ *ᵥ rhs) ⟨x, hx⟩` on `x ∈ V₀` and `f x` on `x ∉ V₀`. -/
noncomputable def dirichletSolution (c : V → V → ℝ≥0) (V₀ : Finset V) (f : V → ℝ) (x : V) : ℝ :=
  if hx : x ∈ V₀ then
    ((dirichletMatrix c V₀)⁻¹ *ᵥ fun i : V₀ ↦
      ∑ᶠ b : V, if b ∈ V₀ then 0 else (c i b : ℝ) * f b) ⟨x, hx⟩
  else f x

theorem dirichletSolution_def (c : V → V → ℝ≥0) (V₀ : Finset V) (f : V → ℝ) (x : V) :
    dirichletSolution c V₀ f x =
      if hx : x ∈ V₀ then
        ((dirichletMatrix c V₀)⁻¹ *ᵥ fun i : V₀ ↦
          ∑ᶠ b : V, if b ∈ V₀ then 0 else (c i b : ℝ) * f b) ⟨x, hx⟩
      else f x := by rfl

@[simp, grind =]
theorem dirichletSolution_of_mem (c : V → V → ℝ≥0) (V₀ : Finset V) (f : V → ℝ) {x : V}
    (hx : x ∈ V₀) :
    dirichletSolution c V₀ f x =
      ((dirichletMatrix c V₀)⁻¹ *ᵥ fun i : V₀ ↦
        ∑ᶠ b : V, if b ∈ V₀ then 0 else (c i b : ℝ) * f b) ⟨x, hx⟩ := by
  simp [dirichletSolution_def, hx]

@[simp, grind =]
theorem dirichletSolution_of_notMem (c : V → V → ℝ≥0) (V₀ : Finset V) (f : V → ℝ) {x : V}
    (hx : x ∉ V₀) : dirichletSolution c V₀ f x = f x := by simp [dirichletSolution_def, hx]

private lemma neg_discreteLaplacian_eq_dirichletMatrix_sub {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (V₀ : Finset V) {u f : V → ℝ}
    (huf : ∀ x ∉ V₀, u x = f x) (i : V₀) :
    -discreteLaplacian c u i =
      (dirichletMatrix c V₀ *ᵥ fun j : V₀ ↦ u j) i -
        ∑ b ∈ conductanceExtBoundary c V₀, (c i b : ℝ) * f b := by
  rw [dirichletMatrix_mulVec_apply hc V₀ (fun j : V₀ ↦ u j) i, discreteLaplacian_def]
  let g : V → ℝ := fun k ↦ (c i k : ℝ) * (u k - u i)
  have hsupp : Function.support g ⊆ ((V₀ ∪ conductanceExtBoundary c V₀ : Finset V) : Set V) := by
    intro k hk
    simp only [g, Function.mem_support, ne_eq, mul_eq_zero, not_or, NNReal.coe_eq_zero,
      sub_eq_zero] at hk
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe]
    exact (em (k ∈ V₀)).imp id fun hkV₀ ↦ (mem_conductanceExtBoundary_iff hc).mpr
      ⟨hkV₀, i, i.property, (conductanceSupportGraph_adj c _ _).mpr
        ⟨Ne.symm fun h ↦ hk.2 (congrArg u h), Or.inl (pos_iff_ne_zero.mpr hk.1)⟩⟩
  change -(∑ᶠ k : V, g k) = _
  rw [finsum_eq_sum_of_support_subset g hsupp,
    Finset.sum_union (disjoint_conductanceExtBoundary hc V₀)]
  have hV₀_sum : ∑ k ∈ V₀, g k = -∑ j : V₀, (c i j : ℝ) * (u i - u j) := by
    rw [← Finset.sum_attach V₀, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; ring
  have hbdry_sum : ∑ b ∈ conductanceExtBoundary c V₀, g b =
      (∑ b ∈ conductanceExtBoundary c V₀, (c i b : ℝ) * f b) -
        (∑ b ∈ conductanceExtBoundary c V₀, (c i b : ℝ)) * u i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b hb ↦ by
      dsimp only [g]; rw [huf b ((mem_conductanceExtBoundary_iff hc).mp hb).1]; ring
  rw [hV₀_sum, hbdry_sum]; ring

/-- `dirichletSolution c V₀ f` is discrete harmonic on `V₀` whenever every vertex of `V₀` reaches
`V₀ᶜ` in `conductanceSupportGraph c`. -/
theorem isDiscreteHarmonicOn_dirichletSolution {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w) (f : V → ℝ) :
    IsDiscreteHarmonicOn c V₀ (dirichletSolution c V₀ f) := by
  let A := dirichletMatrix c V₀
  have hdet : IsUnit A.det := isUnit_det_dirichletMatrix hc hreach
  let rhs : V₀ → ℝ := fun i ↦ ∑ᶠ b : V, if b ∈ V₀ then 0 else (c i b : ℝ) * f b
  have hrhs : ∀ i : V₀, rhs i = ∑ b ∈ conductanceExtBoundary c V₀, (c i b : ℝ) * f b := fun i ↦ by
    refine (finsum_eq_sum_of_support_subset _ fun b hb ↦ ?_).trans
      (Finset.sum_congr rfl fun b hb ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h ((mem_conductanceExtBoundary_iff hc).mp hb).1)
    simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall, mul_eq_zero,
      not_or, NNReal.coe_eq_zero] at hb
    exact Finset.mem_coe.mpr ((mem_conductanceExtBoundary_iff hc).mpr
      ⟨hb.1, i, i.property, (conductanceSupportGraph_adj c _ _).mpr
        ⟨fun h ↦ hb.1 (h ▸ i.property), Or.inl (pos_iff_ne_zero.mpr hb.2.1)⟩⟩)
  rw [isDiscreteHarmonicOn_iff]
  intro x hx
  have heq := neg_discreteLaplacian_eq_dirichletMatrix_sub hc V₀
    (fun z hz ↦ dirichletSolution_of_notMem c V₀ f hz) ⟨x, hx⟩
  have hmul : (A *ᵥ fun j : V₀ ↦ dirichletSolution c V₀ f j) ⟨x, hx⟩ = rhs ⟨x, hx⟩ := by
    simp_rw [show ∀ j : V₀, dirichletSolution c V₀ f j = (A⁻¹ *ᵥ rhs) j from
      fun j ↦ dirichletSolution_of_mem c V₀ f j.property]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  rw [hmul, hrhs ⟨x, hx⟩, sub_self] at heq; linarith

/-- The **real-weight Dirichlet matrix** on `V₀ : Finset V` supported in `W : Finset V` for a
real-valued weight matrix `μ : W → W → ℝ`. -/
noncomputable def realDirichletMatrix {W : Finset V} (μ : W → W → ℝ) (V₀ : Finset V) :
    Matrix V₀ V₀ ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if hi : (i : V) ∈ W then ∑ k : W, (if (k : V) = (i : V) then 0 else μ ⟨(i : V), hi⟩ k) else 0
    else if hi : (i : V) ∈ W then if hj : (j : V) ∈ W then -μ ⟨(i : V), hi⟩ ⟨(j : V), hj⟩ else 0
    else 0

theorem realDirichletMatrix_def {W : Finset V} (μ : W → W → ℝ) (V₀ : Finset V) (i j : V₀) :
    realDirichletMatrix μ V₀ i j =
      if i = j then
        if hi : (i : V) ∈ W then ∑ k : W, (if (k : V) = (i : V) then 0 else μ ⟨(i : V), hi⟩ k)
        else 0
      else if hi : (i : V) ∈ W then if hj : (j : V) ∈ W then -μ ⟨(i : V), hi⟩ ⟨(j : V), hj⟩ else 0
      else 0 := by rfl

/-- The **real-weight Dirichlet interior solution** on `V₀ : Finset V` for variable real weights
`μ : W → W → ℝ` and boundary values `f : W → ℝ`. -/
noncomputable def realDirichletSolution {W : Finset V} (μ : W → W → ℝ) (V₀ : Finset V)
    (f : W → ℝ) : V₀ → ℝ :=
  (realDirichletMatrix μ V₀)⁻¹ *ᵥ fun i : V₀ ↦
    if hi : (i : V) ∈ W then ∑ b : W, (if (b : V) ∈ V₀ then 0 else μ ⟨(i : V), hi⟩ b * f b) else 0

theorem realDirichletSolution_def {W : Finset V} (μ : W → W → ℝ) (V₀ : Finset V) (f : W → ℝ) :
    realDirichletSolution μ V₀ f =
      (realDirichletMatrix μ V₀)⁻¹ *ᵥ fun i : V₀ ↦
        if hi : (i : V) ∈ W then ∑ b : W, (if (b : V) ∈ V₀ then 0 else μ ⟨(i : V), hi⟩ b * f b)
        else 0 := by rfl

/-- Specialization of `realDirichletMatrix` to `(c x y : ℝ)` when `V₀ ⊆ W` contains all `V₀`
outgoing conductances. -/
theorem realDirichletMatrix_eq_dirichletMatrix {c : V → V → ℝ≥0} {V₀ W : Finset V} (hVW : V₀ ⊆ W)
    (hsupp : ∀ i ∈ V₀, Function.support (c i) ⊆ (W : Set V)) :
    realDirichletMatrix (fun x y : W ↦ (c x y : ℝ)) V₀ = dirichletMatrix c V₀ := by
  ext i j; rw [realDirichletMatrix_def, dirichletMatrix_def]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, hVW i.property, ↓reduceDIte]; symm
    refine (finsum_eq_sum_of_support_subset _ (s := W) fun k hk ↦ ?_).trans
      (Finset.sum_coe_sort W (fun k ↦ if k = (i : V) then 0 else (c i k : ℝ))).symm
    simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall, NNReal.coe_eq_zero] at hk
    exact hsupp i i.property hk.2
  · simp [hij, hVW i.property, hVW j.property]

/-- Specialization of `realDirichletSolution` to `(c x y : ℝ)` and `f|_W` on `V₀`. -/
theorem realDirichletSolution_eq_dirichletSolution {c : V → V → ℝ≥0} {V₀ W : Finset V}
    (hVW : V₀ ⊆ W) (hsupp : ∀ i ∈ V₀, Function.support (c i) ⊆ (W : Set V)) (f : V → ℝ)
    (i : V₀) :
    realDirichletSolution (fun x y : W ↦ (c x y : ℝ)) V₀ (fun x : W ↦ f x) i =
      dirichletSolution c V₀ f i := by
  rw [realDirichletSolution_def, dirichletSolution_of_mem c V₀ f i.property,
    realDirichletMatrix_eq_dirichletMatrix hVW hsupp]
  congr 2; ext j; simp only [hVW j.property, ↓reduceDIte]; symm
  refine (finsum_eq_sum_of_support_subset _ (s := W) fun b hb ↦ ?_).trans
    (Finset.sum_coe_sort W (fun b ↦ if b ∈ V₀ then 0 else (c j b : ℝ) * f b)).symm
  simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall, mul_eq_zero, not_or,
    NNReal.coe_eq_zero] at hb
  exact hsupp j j.property hb.2.1

end DecidableDirichlet

/-- **Existence and uniqueness of the finite Dirichlet solution.** On a locally finite conductance
network `c`, if every vertex of `V₀ : Finset V` reaches `V₀ᶜ` in `conductanceSupportGraph c`, there
exists a unique `u : V → ℝ` satisfying `IsDiscreteHarmonicOn c V₀ u` and `∀ x ∉ V₀, u x = f x`. -/
theorem existsUnique_dirichletSolution {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {V₀ : Finset V}
    (hreach : ∀ v ∈ V₀, ∃ w ∉ V₀, (conductanceSupportGraph c).Reachable v w) (f : V → ℝ) :
    ∃! u : V → ℝ, IsDiscreteHarmonicOn c V₀ u ∧ ∀ x ∉ V₀, u x = f x := by
  classical
  refine ⟨dirichletSolution c V₀ f,
    ⟨isDiscreteHarmonicOn_dirichletSolution hc hreach f,
      fun x hx ↦ dirichletSolution_of_notMem c V₀ f hx⟩, fun u ⟨hu_harm, hu_out⟩ ↦ ?_⟩
  have hdiff := hu_harm.sub hc (isDiscreteHarmonicOn_dirichletSolution hc hreach f)
  have hout : ∀ b ∉ V₀, (u - dirichletSolution c V₀ f) b = 0 := fun b hb ↦ by
    simp [hu_out b hb, dirichletSolution_of_notMem c V₀ f hb]
  ext x
  by_cases hx : x ∈ V₀
  · obtain ⟨b₁, hb₁, hmax⟩ := discreteLaplacian_max_on_compl hc hreach hdiff x hx
    obtain ⟨b₂, hb₂, hmin⟩ := discreteLaplacian_min_on_compl hc hreach hdiff x hx
    have h1 := hout b₁ hb₁; have h2 := hout b₂ hb₂
    simp only [Pi.sub_apply] at hmax hmin h1 h2; linarith
  · exact (hu_out x hx).trans (dirichletSolution_of_notMem c V₀ f hx).symm

private lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {g : ι → E → ℝ} (hg : ∀ i ∈ s, ContDiff ℝ ⊤ (g i)) :
    ContDiff ℝ ⊤ (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n] {A : E → Matrix n n ℝ}
    (hA : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ A x i j)) : ContDiff ℝ ⊤ (fun x ↦ (A x).det) := by
  simp_rw [Matrix.det_apply]
  refine ContDiff.sum fun σ _ ↦ ?_
  have hsmul : (fun x ↦ Equiv.Perm.sign σ • ∏ i : n, A x (σ i) i) =
      fun x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, A x (σ i) i := by
    ext x; rw [Units.smul_def, zsmul_eq_mul]
  rw [hsmul]; exact contDiff_const.mul (contDiff_finset_prod Finset.univ fun i _ ↦ hA (σ i) i)

private lemma contDiff_fst_entry {V : Type*} {W : Finset V} (a b : W) :
    ContDiff ℝ ⊤ (fun p : (W → W → ℝ) × (W → ℝ) ↦ p.1 a b) :=
  (((contDiff_apply ℝ (fun _ : W ↦ ℝ) b).comp
    (contDiff_apply ℝ (fun _ : W ↦ W → ℝ) a)).comp contDiff_fst : _)

private lemma contDiff_snd_entry {V : Type*} {W : Finset V} (b : W) :
    ContDiff ℝ ⊤ (fun p : (W → W → ℝ) × (W → ℝ) ↦ p.2 b) :=
  ((contDiff_apply ℝ (fun _ : W ↦ ℝ) b).comp contDiff_snd : _)

private lemma contDiff_realDirichletMatrix_entry {V : Type*} [DecidableEq V] {W : Finset V}
    (V₀ : Finset V) (i j : V₀) :
    ContDiff ℝ ⊤ (fun p : (W → W → ℝ) × (W → ℝ) ↦ realDirichletMatrix p.1 V₀ i j) := by
  simp_rw [realDirichletMatrix_def]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    by_cases hi : (i : V) ∈ W
    · simp only [hi, ↓reduceDIte]
      exact ContDiff.sum fun k _ ↦ by
        split_ifs
        · exact contDiff_const
        · exact contDiff_fst_entry ⟨(i : V), hi⟩ k
    · simp only [hi, ↓reduceDIte]; exact contDiff_const
  · simp only [hij, ↓reduceIte]
    by_cases hi : (i : V) ∈ W
    · by_cases hj : (j : V) ∈ W
      · simp only [hi, hj, ↓reduceDIte]; exact (contDiff_fst_entry ⟨(i : V), hi⟩ ⟨(j : V), hj⟩).neg
      · simp only [hi, hj, ↓reduceDIte]; exact contDiff_const
    · simp only [hi, ↓reduceDIte]; exact contDiff_const

/-- Openness of the nonvanishing-determinant locus `{p | (realDirichletMatrix p.1 V₀).det ≠ 0}`. -/
theorem isOpen_det_realDirichletMatrix_ne_zero {V : Type*} [DecidableEq V] (V₀ W : Finset V) :
    IsOpen {p : (W → W → ℝ) × (W → ℝ) | (realDirichletMatrix p.1 V₀).det ≠ 0} :=
  isOpen_compl_singleton.preimage
    (contDiff_matrix_det (contDiff_realDirichletMatrix_entry V₀)).continuous

/-- **Smooth parameter dependence (`C^∞`) of the finite Dirichlet solution.** For `V₀, W`,
`(μ, f) ↦ realDirichletSolution μ V₀ f` is `ContDiffOn ℝ ⊤` on
`{p : (W → W → ℝ) × (W → ℝ) | (realDirichletMatrix p.1 V₀).det ≠ 0}`. -/
theorem contDiffOn_dirichletSolution {V : Type*} [DecidableEq V] (V₀ W : Finset V) :
    ContDiffOn ℝ ⊤ (fun p : (W → W → ℝ) × (W → ℝ) ↦ realDirichletSolution p.1 V₀ p.2)
      {p | (realDirichletMatrix p.1 V₀).det ≠ 0} := by
  have hinv_det : ContDiffOn ℝ ⊤
      (fun p : (W → W → ℝ) × (W → ℝ) ↦ ((realDirichletMatrix p.1 V₀).det)⁻¹)
      {p | (realDirichletMatrix p.1 V₀).det ≠ 0} :=
    (contDiff_matrix_det (contDiff_realDirichletMatrix_entry V₀)).contDiffOn.inv fun _ hp ↦ hp
  have hadj : ∀ i j : V₀, ContDiff ℝ ⊤
      (fun p : (W → W → ℝ) × (W → ℝ) ↦ (realDirichletMatrix p.1 V₀).adjugate i j) := fun i j ↦ by
    simp_rw [Matrix.adjugate_apply]
    refine contDiff_matrix_det fun r s ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp_rw [Matrix.updateRow_self]; exact contDiff_const
    · simp_rw [Matrix.updateRow_ne hrj]; exact contDiff_realDirichletMatrix_entry V₀ r s
  have hrhs : ∀ j : V₀, ContDiff ℝ ⊤ (fun p : (W → W → ℝ) × (W → ℝ) ↦
      if hj : (j : V) ∈ W then ∑ b : W, (if (b : V) ∈ V₀ then 0 else p.1 ⟨(j : V), hj⟩ b * p.2 b)
      else 0) := fun j ↦ by
    by_cases hj : (j : V) ∈ W
    · simp only [hj, ↓reduceDIte]
      exact ContDiff.sum fun b _ ↦ by
        split_ifs
        · exact contDiff_const
        · exact (contDiff_fst_entry ⟨(j : V), hj⟩ b).mul (contDiff_snd_entry b)
    · simp only [hj, ↓reduceDIte]; exact contDiff_const
  refine contDiffOn_pi.mpr fun i ↦ (hinv_det.mul (ContDiffOn.sum (s := Finset.univ) fun j _ ↦
    (hadj i j).contDiffOn.mul (hrhs j).contDiffOn)).congr fun p _ ↦ ?_
  rw [realDirichletSolution_def, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]

end FiniteDirichlet

/-! ### Discrete edge extremal length, extremal recurrence, and the Liouville property -/

section EdgeExtremalLength

/-- An `ℝ≥0∞`-valued edge metric `m : V → V → ℝ≥0∞` is **admissible** between `V₁` and `V₂` in
`G : SimpleGraph V` if `m` is symmetric and every `G`-walk from `V₁` to `V₂` has `m`-length
at least `1`. -/
def IsEdgeMetricAdmissible {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V)
    (m : V → V → ℝ≥0∞) : Prop :=
  (∀ x y, m x y = m y x) ∧
    ∀ u ∈ V₁, ∀ v ∈ V₂, ∀ p : G.Walk u v, 1 ≤ (p.darts.map (fun d ↦ m d.fst d.snd)).sum

theorem isEdgeMetricAdmissible_def {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V)
    (m : V → V → ℝ≥0∞) :
    IsEdgeMetricAdmissible G V₁ V₂ m ↔ (∀ x y, m x y = m y x) ∧
      ∀ u ∈ V₁, ∀ v ∈ V₂, ∀ p : G.Walk u v, 1 ≤ (p.darts.map (fun d ↦ m d.fst d.snd)).sum := by rfl

@[simp, grind =]
theorem isEdgeMetricAdmissible_iff {V : Type*} {G : SimpleGraph V} {V₁ V₂ : Set V}
    {m : V → V → ℝ≥0∞} :
    IsEdgeMetricAdmissible G V₁ V₂ m ↔ (∀ x y, m x y = m y x) ∧
      ∀ u ∈ V₁, ∀ v ∈ V₂, ∀ p : G.Walk u v, 1 ≤ (p.darts.map (fun d ↦ m d.fst d.snd)).sum := by rfl

/-- Symmetry of `IsEdgeMetricAdmissible` upon swapping `V₁` and `V₂`. -/
theorem IsEdgeMetricAdmissible.symm {V : Type*} {G : SimpleGraph V} {V₁ V₂ : Set V}
    {m : V → V → ℝ≥0∞} (hm : IsEdgeMetricAdmissible G V₁ V₂ m) :
    IsEdgeMetricAdmissible G V₂ V₁ m := by
  refine ⟨hm.1, fun u hu v hv p ↦ ?_⟩
  have hrev := hm.2 v hv u hu p.reverse
  rwa [SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map,
    show ((fun d : G.Dart ↦ m d.fst d.snd) ∘ SimpleGraph.Dart.symm) =
      fun d : G.Dart ↦ m d.fst d.snd from funext fun d ↦ hm.1 d.snd d.fst] at hrev

/-- Antitone restriction of `IsEdgeMetricAdmissible` in `V₁` and `V₂`. -/
theorem IsEdgeMetricAdmissible.mono {V : Type*} {G : SimpleGraph V} {V₁ V₁' V₂ V₂' : Set V}
    {m : V → V → ℝ≥0∞} (hm : IsEdgeMetricAdmissible G V₁' V₂' m) (h₁ : V₁ ⊆ V₁')
    (h₂ : V₂ ⊆ V₂') : IsEdgeMetricAdmissible G V₁ V₂ m :=
  ⟨hm.1, fun u hu v hv p ↦ hm.2 u (h₁ hu) v (h₂ hv) p⟩

/-- The **weighted `L^2` energy** `(1 / 2) * ∑' x, ∑' y, c(x, y) * m(x, y) ^ 2` of an edge metric
`m : V → V → ℝ≥0∞` with respect to conductances `c : V → V → ℝ≥0`. -/
noncomputable def edgeMetricEnergy {V : Type*} (c : V → V → ℝ≥0) (m : V → V → ℝ≥0∞) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (m x y) ^ 2

theorem edgeMetricEnergy_def {V : Type*} (c : V → V → ℝ≥0) (m : V → V → ℝ≥0∞) :
    edgeMetricEnergy c m =
      (2 : ℝ≥0∞)⁻¹ * ∑' x : V, ∑' y : V, (c x y : ℝ≥0∞) * (m x y) ^ 2 := by rfl

@[simp, grind =]
theorem edgeMetricEnergy_zero {V : Type*} (c : V → V → ℝ≥0) :
    edgeMetricEnergy c 0 = 0 := by simp [edgeMetricEnergy_def]

private lemma edgeMetricEnergy_smul {V : Type*} (c : V → V → ℝ≥0) (r : ℝ≥0∞) (m : V → V → ℝ≥0∞) :
    edgeMetricEnergy c (fun x y ↦ r * m x y) = r ^ 2 * edgeMetricEnergy c m := by
  rw [edgeMetricEnergy_def, edgeMetricEnergy_def]
  have hterm : ∀ x y : V, (c x y : ℝ≥0∞) * (r * m x y) ^ 2 =
      r ^ 2 * ((c x y : ℝ≥0∞) * (m x y) ^ 2) := fun _ _ ↦ by rw [mul_pow]; ring
  simp_rw [hterm, ENNReal.tsum_mul_left]; ring

private lemma edgeMetricEnergy_max_le {V : Type*} (c : V → V → ℝ≥0) (m₁ m₂ : V → V → ℝ≥0∞) :
    edgeMetricEnergy c (fun x y ↦ max (m₁ x y) (m₂ x y)) ≤
      edgeMetricEnergy c m₁ + edgeMetricEnergy c m₂ := by
  rw [edgeMetricEnergy_def, edgeMetricEnergy_def, edgeMetricEnergy_def, ← mul_add, ← tsum_add]
  refine mul_le_mul_right (tsum_le_tsum fun x ↦ ?_) _
  rw [← tsum_add]
  refine tsum_le_tsum fun y ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  rcases le_total (m₁ x y) (m₂ x y) with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

/-- The **variational edge conductance** between `V₁` and `V₂` in `G` with conductances `c`, defined
as the infimum of `edgeMetricEnergy c m` over admissible edge metrics `m`. -/
noncomputable def edgeConductance {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0)
    (V₁ V₂ : Set V) : ℝ≥0∞ :=
  sInf (edgeMetricEnergy c '' {m | IsEdgeMetricAdmissible G V₁ V₂ m})

theorem edgeConductance_def {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0) (V₁ V₂ : Set V) :
    edgeConductance G c V₁ V₂ =
      sInf (edgeMetricEnergy c '' {m | IsEdgeMetricAdmissible G V₁ V₂ m}) := by rfl

theorem edgeConductance_eq_iInf {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0) (V₁ V₂ : Set V) :
    edgeConductance G c V₁ V₂ =
      ⨅ (m : V → V → ℝ≥0∞) (_ : IsEdgeMetricAdmissible G V₁ V₂ m), edgeMetricEnergy c m :=
  sInf_image

/-- Every admissible edge metric bounds `edgeConductance` above by its energy. -/
theorem edgeConductance_le_of_admissible {V : Type*} {G : SimpleGraph V} (c : V → V → ℝ≥0)
    {V₁ V₂ : Set V} {m : V → V → ℝ≥0∞} (hm : IsEdgeMetricAdmissible G V₁ V₂ m) :
    edgeConductance G c V₁ V₂ ≤ edgeMetricEnergy c m :=
  sInf_le ⟨m, hm, rfl⟩

/-- Symmetry of `edgeConductance` in `V₁` and `V₂`. -/
theorem edgeConductance_symm {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0) (V₁ V₂ : Set V) :
    edgeConductance G c V₁ V₂ = edgeConductance G c V₂ V₁ := by
  rw [edgeConductance_def, edgeConductance_def, show {m | IsEdgeMetricAdmissible G V₁ V₂ m} =
    {m | IsEdgeMetricAdmissible G V₂ V₁ m} from
    Set.ext fun _ ↦ ⟨IsEdgeMetricAdmissible.symm, IsEdgeMetricAdmissible.symm⟩]

/-- Monotonicity of `edgeConductance` in `V₁` and `V₂`. -/
theorem edgeConductance_mono {V : Type*} {G : SimpleGraph V} (c : V → V → ℝ≥0)
    {V₁ V₁' V₂ V₂' : Set V} (h₁ : V₁ ⊆ V₁') (h₂ : V₂ ⊆ V₂') :
    edgeConductance G c V₁ V₂ ≤ edgeConductance G c V₁' V₂' := by
  rw [edgeConductance_eq_iInf, edgeConductance_eq_iInf]
  exact le_iInf₂ fun m hm ↦ edgeConductance_eq_iInf G c V₁ V₂ ▸
    edgeConductance_le_of_admissible c (hm.mono h₁ h₂)

/-- The **edge extremal length (effective resistance)** `(edgeConductance G c V₁ V₂)⁻¹`. -/
noncomputable def edgeResistance {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0)
    (V₁ V₂ : Set V) : ℝ≥0∞ :=
  (edgeConductance G c V₁ V₂)⁻¹

theorem edgeResistance_def {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0) (V₁ V₂ : Set V) :
    edgeResistance G c V₁ V₂ = (edgeConductance G c V₁ V₂)⁻¹ := by rfl

/-- Symmetry of `edgeResistance` in `V₁` and `V₂`. -/
theorem edgeResistance_symm {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0) (V₁ V₂ : Set V) :
    edgeResistance G c V₁ V₂ = edgeResistance G c V₂ V₁ := by
  rw [edgeResistance_def, edgeResistance_def, edgeConductance_symm]

/-- The **edge conductance to infinity** from `V₀ : Finset V`, defined as the infimum of
`edgeConductance G c V₀ Wᶜ` over all finite supersets `W ⊇ V₀`. -/
noncomputable def edgeConductanceToInf {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0)
    (V₀ : Finset V) : ℝ≥0∞ :=
  ⨅ (W : Finset V) (_ : (V₀ : Set V) ⊆ (W : Set V)), edgeConductance G c (V₀ : Set V) (W : Set V)ᶜ

theorem edgeConductanceToInf_def {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0)
    (V₀ : Finset V) :
    edgeConductanceToInf G c V₀ =
      ⨅ (W : Finset V) (_ : (V₀ : Set V) ⊆ (W : Set V)),
        edgeConductance G c (V₀ : Set V) (W : Set V)ᶜ := by rfl

/-- The **edge resistance to infinity** `(edgeConductanceToInf G c V₀)⁻¹`. -/
noncomputable def edgeResistanceToInf {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0)
    (V₀ : Finset V) : ℝ≥0∞ :=
  (edgeConductanceToInf G c V₀)⁻¹

theorem edgeResistanceToInf_def {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0)
    (V₀ : Finset V) :
    edgeResistanceToInf G c V₀ = (edgeConductanceToInf G c V₀)⁻¹ := by rfl

/-- Supremum characterization of `edgeResistanceToInf`. -/
theorem edgeResistanceToInf_eq_iSup {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0)
    (V₀ : Finset V) :
    edgeResistanceToInf G c V₀ =
      ⨆ (W : Finset V) (_ : (V₀ : Set V) ⊆ (W : Set V)),
        edgeResistance G c (V₀ : Set V) (W : Set V)ᶜ := by
  simp only [edgeResistanceToInf_def, edgeConductanceToInf_def, edgeResistance_def,
    ENNReal.inv_iInf]

/-- A network `(G, c)` is **extremal recurrent** if every nonempty finite set `V₀ : Finset V` has
infinite edge resistance to infinity (`edgeResistanceToInf G c V₀ = ⊤`). -/
def IsExtremalRecurrent {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0) : Prop :=
  ∀ (V₀ : Finset V), V₀.Nonempty → edgeResistanceToInf G c V₀ = ⊤

theorem isExtremalRecurrent_def {V : Type*} (G : SimpleGraph V) (c : V → V → ℝ≥0) :
    IsExtremalRecurrent G c ↔ ∀ V₀ : Finset V, V₀.Nonempty → edgeResistanceToInf G c V₀ = ⊤ := by
  rfl

@[simp, grind =]
theorem isExtremalRecurrent_iff {V : Type*} {G : SimpleGraph V} {c : V → V → ℝ≥0} :
    IsExtremalRecurrent G c ↔ ∀ V₀ : Finset V, V₀.Nonempty → edgeResistanceToInf G c V₀ = ⊤ := by
  rfl

/-- Equivalence of `IsExtremalRecurrent G c` with vanishing `edgeConductanceToInf` on all nonempty
finite subsets. -/
theorem isExtremalRecurrent_iff_edgeConductanceToInf_eq_zero {V : Type*} {G : SimpleGraph V}
    {c : V → V → ℝ≥0} :
    IsExtremalRecurrent G c ↔ ∀ V₀ : Finset V, V₀.Nonempty → edgeConductanceToInf G c V₀ = 0 := by
  simp only [isExtremalRecurrent_iff, edgeResistanceToInf_def, ENNReal.inv_eq_top]

private lemma eq_zero_of_forall_pos_le {x : ℝ≥0∞} (h : ∀ ε : ℝ≥0∞, 0 < ε → x ≤ ε) : x = 0 := by
  by_contra hne
  rcases eq_or_ne x ⊤ with rfl | htop
  · exact absurd (h 1 zero_lt_one) (by simp)
  · exact not_le_of_gt (ENNReal.half_lt_self hne htop)
      (h (x / 2) (ENNReal.div_pos hne (by norm_num)))

private lemma single_term_le_edgeMetricEnergy {V : Type*} (c : V → V → ℝ≥0)
    (m : V → V → ℝ≥0∞) (x y : V) :
    (2 : ℝ≥0∞)⁻¹ * ((c x y : ℝ≥0∞) * (m x y) ^ 2) ≤ edgeMetricEnergy c m := by
  rw [edgeMetricEnergy_def]
  exact mul_le_mul_right ((le_tsum (fun b ↦ (c x b : ℝ≥0∞) * m x b ^ 2) y).trans
    (le_tsum (fun a ↦ ∑' b, (c a b : ℝ≥0∞) * m a b ^ 2) x)) _

private lemma list_sum_map_mono {α : Type*} {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) (l : List α) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => exact add_le_add (h a) ih

private lemma edgeConductanceToInf_singleton_step {V : Type*} {G : SimpleGraph V}
    {c : V → V → ℝ≥0} (hle : conductanceSupportGraph c ≤ G) {x y : V}
    (hadj : (conductanceSupportGraph c).Adj x y) (hx : edgeConductanceToInf G c {x} = 0) :
    edgeConductanceToInf G c {y} = 0 := by
  classical
  refine eq_zero_of_forall_pos_le fun ε hε ↦ ?_
  obtain ⟨a, b, hcpos, hm_eq⟩ :
      ∃ a b : V, 0 < c a b ∧ ∀ m : V → V → ℝ≥0∞, (∀ u v, m u v = m v u) → m x y = m a b := by
    rcases ((conductanceSupportGraph_adj c x y).mp hadj).2 with h | h
    · exact ⟨x, y, h, fun _ _ ↦ rfl⟩
    · exact ⟨y, x, h, fun m hm ↦ hm x y⟩
  let α : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ * (c a b : ℝ≥0∞)
  have hα_pos : 0 < α := ENNReal.mul_pos (by norm_num) (by simpa using hcpos.ne')
  let δ : ℝ≥0∞ := min (α * (4 : ℝ≥0∞)⁻¹) (ε * (4 : ℝ≥0∞)⁻¹)
  have hlt : edgeConductanceToInf G c {x} < δ := hx ▸ lt_min
    (ENNReal.mul_pos hα_pos.ne' (by norm_num)) (ENNReal.mul_pos hε.ne' (by norm_num))
  rw [edgeConductanceToInf_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨W, _, hltW⟩ := hlt
  rw [edgeConductance_eq_iInf] at hltW; simp only [iInf_lt_iff] at hltW
  obtain ⟨m, hm, hmE⟩ := hltW
  have hmxy_le : m x y ≤ (2 : ℝ≥0∞)⁻¹ := by
    by_contra! hgt
    have h4 : (4 : ℝ≥0∞)⁻¹ ≤ (m x y) ^ 2 := by
      calc (4 : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞)⁻¹) ^ 2 := by
            rw [sq, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
        _ ≤ (m x y) ^ 2 := pow_le_pow_left hgt.le 2
    have hleE : α * (4 : ℝ≥0∞)⁻¹ ≤ edgeMetricEnergy c m :=
      (mul_le_mul_right h4 α).trans (by
        dsimp only [α]; rw [hm_eq m hm.1, mul_assoc]; exact single_term_le_edgeMetricEnergy c m a b)
    exact not_lt_of_ge hleE (hmE.trans_le (min_le_left _ _))
  let W' : Finset V := insert y W
  have hm'_adm : IsEdgeMetricAdmissible G (({y} : Finset V) : Set V) (W' : Set V)ᶜ
      (fun u v ↦ 2 * m u v) := by
    refine ⟨fun u v ↦ by simp [hm.1 u v], fun u hu v hv q ↦ ?_⟩
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu; subst hu
    have hW_sub : (W' : Set V)ᶜ ⊆ (W : Set V)ᶜ :=
      Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.subset_insert u W))
    have hp := hm.2 x (by simp) v (hW_sub hv) (SimpleGraph.Walk.cons (hle hadj) q)
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons] at hp
    have hhalf_le : (2 : ℝ≥0∞)⁻¹ ≤ (q.darts.map (fun d ↦ m d.fst d.snd)).sum := by
      have hsub := tsub_le_iff_left.mpr (hp.trans (add_le_add_left hmxy_le _))
      rwa [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by norm_num)] at hsub
    have hmap : (q.darts.map (fun d ↦ 2 * m d.fst d.snd)).sum =
        2 * (q.darts.map (fun d ↦ m d.fst d.snd)).sum := by
      clear hp hhalf_le; induction q.darts with
      | nil => simp
      | cons d l ih => simp [mul_add, ih]
    rw [hmap, ← ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num)]
    exact mul_le_mul_right hhalf_le 2
  calc edgeConductanceToInf G c {y}
      ≤ edgeConductance G c (({y} : Finset V) : Set V) (W' : Set V)ᶜ :=
        iInf₂_le W' (by simp [W'])
    _ ≤ edgeMetricEnergy c (fun u v ↦ 2 * m u v) := edgeConductance_le_of_admissible c hm'_adm
    _ = 4 * edgeMetricEnergy c m := by rw [edgeMetricEnergy_smul]; norm_num
    _ ≤ 4 * (ε * (4 : ℝ≥0∞)⁻¹) := mul_le_mul_right (hmE.le.trans (min_le_right _ _)) 4
    _ = ε := by
        rw [mul_comm ε, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma edgeConductanceToInf_union_eq_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {c : V → V → ℝ≥0} {A B : Finset V}
    (hA : edgeConductanceToInf G c A = 0) (hB : edgeConductanceToInf G c B = 0) :
    edgeConductanceToInf G c (A ∪ B) = 0 := by
  refine eq_zero_of_forall_pos_le fun ε hε ↦ ?_
  let δ : ℝ≥0∞ := ε * (2 : ℝ≥0∞)⁻¹
  have hltA : edgeConductanceToInf G c A < δ := hA ▸ ENNReal.mul_pos hε.ne' (by norm_num)
  have hltB : edgeConductanceToInf G c B < δ := hB ▸ ENNReal.mul_pos hε.ne' (by norm_num)
  rw [edgeConductanceToInf_def] at hltA hltB; simp only [iInf_lt_iff] at hltA hltB
  obtain ⟨W₁, hW₁, hm₁_lt⟩ := hltA; obtain ⟨W₂, hW₂, hm₂_lt⟩ := hltB
  rw [edgeConductance_eq_iInf] at hm₁_lt hm₂_lt; simp only [iInf_lt_iff] at hm₁_lt hm₂_lt
  obtain ⟨m₁, hm₁, hE₁⟩ := hm₁_lt; obtain ⟨m₂, hm₂, hE₂⟩ := hm₂_lt
  let W : Finset V := W₁ ∪ W₂
  have hABW : ((A ∪ B : Finset V) : Set V) ⊆ (W : Set V) := by
    rw [Finset.coe_union, Finset.coe_union]; exact Set.union_subset_union hW₁ hW₂
  have hm_adm : IsEdgeMetricAdmissible G ((A ∪ B : Finset V) : Set V) (W : Set V)ᶜ
      (fun x y ↦ max (m₁ x y) (m₂ x y)) := by
    refine ⟨fun x y ↦ by simp [hm₁.1 x y, hm₂.1 x y], fun u hu v hv p ↦ ?_⟩
    rw [Finset.coe_union] at hu
    rcases hu with huA | huB
    · exact (hm₁.2 u huA v
        (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_left) hv) p).trans
        (list_sum_map_mono (fun _ ↦ le_max_left _ _) _)
    · exact (hm₂.2 u huB v
        (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_right) hv) p).trans
        (list_sum_map_mono (fun _ ↦ le_max_right _ _) _)
  calc edgeConductanceToInf G c (A ∪ B)
      ≤ edgeConductance G c ((A ∪ B : Finset V) : Set V) (W : Set V)ᶜ := iInf₂_le W hABW
    _ ≤ edgeMetricEnergy c (fun x y ↦ max (m₁ x y) (m₂ x y)) :=
        edgeConductance_le_of_admissible c hm_adm
    _ ≤ edgeMetricEnergy c m₁ + edgeMetricEnergy c m₂ := edgeMetricEnergy_max_le c m₁ m₂
    _ ≤ δ + δ := add_le_add hE₁.le hE₂.le
    _ = ε := by dsimp only [δ]; rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- **Single-finset criterion for extremal recurrence.** If `conductanceSupportGraph c` is connected
and contained in `G`, and `edgeConductanceToInf G c V₀ = 0` for one nonempty `V₀ : Finset V`, then
`IsExtremalRecurrent G c`. -/
theorem isExtremalRecurrent_of_exists_finset {V : Type*} {G : SimpleGraph V} {c : V → V → ℝ≥0}
    (hconn : (conductanceSupportGraph c).Connected) (hle : conductanceSupportGraph c ≤ G)
    {V₀ : Finset V} (hV₀ : V₀.Nonempty) (hzero : edgeConductanceToInf G c V₀ = 0) :
    IsExtremalRecurrent G c := by
  classical
  rw [isExtremalRecurrent_iff_edgeConductanceToInf_eq_zero]
  obtain ⟨x₀, hx₀⟩ := hV₀
  have hx₀_zero : edgeConductanceToInf G c {x₀} = 0 := le_antisymm (by
    rw [← hzero, edgeConductanceToInf_def, edgeConductanceToInf_def]
    exact le_iInf₂ fun W hW ↦ iInf₂_le_of_le W
      (Finset.coe_singleton x₀ ▸ Set.singleton_subset_iff.mpr (hW hx₀))
      (edgeConductance_mono c (Finset.coe_singleton x₀ ▸ Set.singleton_subset_iff.mpr hx₀)
        subset_rfl)) bot_le
  have hwalk_zero : ∀ {a b : V}, (conductanceSupportGraph c).Walk a b →
      edgeConductanceToInf G c {a} = 0 → edgeConductanceToInf G c {b} = 0 := by
    intro a b p; induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (edgeConductanceToInf_singleton_step hle hadj ha)
  have hall_single : ∀ y : V, edgeConductanceToInf G c {y} = 0 := fun y ↦
    let ⟨p⟩ := hconn x₀ y; hwalk_zero p hx₀_zero
  intro S hS
  induction S using Finset.cons_induction with
  | empty => exact absurd rfl hS.ne_empty
  | cons a T _ ih =>
    rw [Finset.cons_eq_insert]
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simpa using hall_single a
    · rw [← Finset.singleton_union]
      exact edgeConductanceToInf_union_eq_zero (hall_single a) (ih hTne)

/-- **Extremal recurrence implies the discrete Liouville property.** If `c` is locally finite,
`conductanceSupportGraph c` is connected and contained in `G`, and `IsExtremalRecurrent G c`, then
every bounded discrete harmonic function on `c` is constant (`HasLiouvilleProperty c`). -/
theorem hasLiouvilleProperty_of_isExtremalRecurrent {V : Type*} {G : SimpleGraph V}
    {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c)
    (hconn : (conductanceSupportGraph c).Connected) (hle : conductanceSupportGraph c ≤ G)
    (hrec : IsExtremalRecurrent G c) : HasLiouvilleProperty c := by
  classical
  rw [hasLiouvilleProperty_iff]
  intro u hu hbdd
  obtain ⟨M, hMpos, hM⟩ := hbdd.exists_pos_norm_le
  have huM : ∀ v : V, |u v| ≤ M := fun v ↦ by simpa [Real.norm_eq_abs] using hM (u v) ⟨v, rfl⟩
  have hadj_eq : ∀ {x y : V}, (conductanceSupportGraph c).Adj x y → u x = u y := by
    intro x y hadj
    have hcab_pos : 0 < c x y := by
      have h := (conductanceSupportGraph_adj c x y).mp hadj
      rw [hc.symm y x, or_self] at h; exact h.2
    let V₀ : Finset V := {x, y}
    have hV₀_zero : edgeConductanceToInf G c V₀ = 0 :=
      (isExtremalRecurrent_iff_edgeConductanceToInf_eq_zero.mp hrec) V₀ ⟨x, by simp [V₀]⟩
    have hbound : ∀ ε : ℝ, 0 < ε → (c x y : ℝ) * (u x - u y) ^ 2 ≤ 8 * M ^ 2 * ε := fun ε hε ↦ by
      have hlt : edgeConductanceToInf G c V₀ < ENNReal.ofReal ε :=
        hV₀_zero ▸ ENNReal.ofReal_pos.mpr hε
      rw [edgeConductanceToInf_def] at hlt; simp only [iInf_lt_iff] at hlt
      obtain ⟨W, hVW, hm_lt⟩ := hlt
      rw [edgeConductance_eq_iInf] at hm_lt; simp only [iInf_lt_iff] at hm_lt
      obtain ⟨m, hm, hmE⟩ := hm_lt
      let D : V → ℝ≥0∞ := fun v ↦
        ⨅ (u₀ : V) (_ : u₀ ∈ (V₀ : Set V)) (p : G.Walk u₀ v),
          (p.darts.map (fun d ↦ m d.fst d.snd)).sum
      let H : V → ℝ≥0∞ := fun v ↦ min 1 (D v)
      let φ : V → ℝ := fun v ↦ 1 - (H v).toReal
      have hH_top : ∀ v, H v ≠ ⊤ := fun _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
      have hφ_V₀ : ∀ v ∈ V₀, φ v = 1 := fun v hv ↦ by
        have hD0 : D v = 0 := le_antisymm
          (iInf₂_le_of_le v hv (iInf_le_of_le SimpleGraph.Walk.nil (by simp))) bot_le
        simp [φ, H, hD0]
      have hφ_compl : ∀ v, v ∉ W → φ v = 0 := fun v hv ↦ by
        have hH1 : H v = 1 := min_eq_left (le_iInf₂ fun u₀ hu₀ ↦ le_iInf fun p ↦ hm.2 u₀ hu₀ v hv p)
        simp [φ, hH1]
      have hlip_enn : ∀ {a b : V}, G.Adj a b → H b ≤ H a + m a b := fun {a b} hab ↦ by
        have hDb : D b ≤ D a + m a b := by
          dsimp only [D]; rw [ENNReal.iInf_add]
          refine le_iInf fun u₀ ↦ ?_
          by_cases hu₀ : u₀ ∈ (V₀ : Set V)
          · simp only [iInf_pos hu₀, ENNReal.iInf_add]
            exact le_iInf fun p ↦ (iInf₂_le u₀ hu₀).trans
              ((iInf_le _ (p.append hab.toWalk)).trans (by simp))
          · simp [hu₀]
        rcases le_total 1 (D a) with h1 | h1
        · exact (min_le_left 1 (D b)).trans
            (by rw [show H a = 1 from min_eq_left h1]; exact le_self_add)
        · exact (min_le_right 1 (D b)).trans
            (hDb.trans_eq (by rw [show H a = D a from min_eq_right h1]))
      have hterm_le : ∀ a b : V,
          ENNReal.ofReal ((c a b : ℝ) * (φ a - φ b) ^ 2) ≤ (c a b : ℝ≥0∞) * (m a b) ^ 2 := by
        intro a b
        by_cases hcab0 : c a b = 0
        · simp [hcab0]
        · by_cases hab_eq : a = b
          · subst hab_eq; simp
          · have hadj_ab : G.Adj a b := hle ((conductanceSupportGraph_adj c a b).mpr
              ⟨hab_eq, Or.inl (pos_iff_ne_zero.mpr hcab0)⟩)
            have hm_top : m a b ≠ ⊤ := fun htop ↦ by
              have hleE := single_term_le_edgeMetricEnergy c m a b
              rw [htop, sq, ENNReal.top_mul_top, ENNReal.mul_top (by simpa using hcab0),
                ENNReal.mul_top (by norm_num)] at hleE
              exact absurd (hleE.trans_lt hmE) (not_lt_of_ge le_top)
            have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hH_top a, hm_top⟩)
              (hlip_enn hadj_ab)
            have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hH_top b, hm_top⟩)
              (hm.1 b a ▸ hlip_enn hadj_ab.symm)
            rw [ENNReal.toReal_add (hH_top a) hm_top] at h1
            rw [ENNReal.toReal_add (hH_top b) hm_top] at h2
            have hsq : (φ a - φ b) ^ 2 ≤ ((m a b).toReal) ^ 2 := by
              refine sq_le_sq.mpr ?_
              rw [abs_of_nonneg ENNReal.toReal_nonneg]
              exact abs_le.mpr ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
            calc ENNReal.ofReal ((c a b : ℝ) * (φ a - φ b) ^ 2)
                ≤ ENNReal.ofReal ((c a b : ℝ) * ((m a b).toReal) ^ 2) :=
                  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq (NNReal.coe_nonneg _))
              _ = (c a b : ℝ≥0∞) * (m a b) ^ 2 := by
                  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
                    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm_top]
      let S : Finset V := W ∪ W.biUnion fun a ↦ (hc.finite_support a).toFinset
      have hsum_φ : ∑ a ∈ S, ∑ b ∈ S, (c a b : ℝ) * (φ a - φ b) ^ 2 ≤ 2 * ε := by
        refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
        rw [← Finset.sum_product', ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        calc ∑ p ∈ S ×ˢ S, ENNReal.ofReal ((c p.1 p.2 : ℝ) * (φ p.1 - φ p.2) ^ 2)
            ≤ ∑ p ∈ S ×ˢ S, (c p.1 p.2 : ℝ≥0∞) * (m p.1 p.2) ^ 2 :=
              Finset.sum_le_sum fun p _ ↦ hterm_le p.1 p.2
          _ ≤ ∑' p : V × V, (c p.1 p.2 : ℝ≥0∞) * (m p.1 p.2) ^ 2 :=
              Summable.sum_le_tsum (S ×ˢ S) (fun _ _ ↦ bot_le) CompleteLattice.summable
          _ = ∑' a : V, ∑' b : V, (c a b : ℝ≥0∞) * (m a b) ^ 2 := tsum_prod'
          _ ≤ ENNReal.ofReal (2 * ε) := by
              have hmul := mul_le_mul_right hmE.le 2
              rw [edgeMetricEnergy_def, ← mul_assoc,
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at hmul
              rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      let ψ : V → ℝ := fun a ↦ (φ a) ^ 2 * u a
      have hrow_zero : ∀ a ∈ S, ∑ b ∈ S, (c a b : ℝ) * (ψ a * (u b - u a)) = 0 := fun a _ ↦ by
        rw [Finset.sum_congr rfl fun b _ ↦ show (c a b : ℝ) * (ψ a * (u b - u a)) =
          ψ a * ((c a b : ℝ) * (u b - u a)) by ring, ← Finset.mul_sum]
        by_cases haW : a ∈ W
        · have hlap_a : ∑ b ∈ S, (c a b : ℝ) * (u b - u a) = discreteLaplacian c u a := by
            rw [discreteLaplacian_def]; symm
            refine finsum_eq_sum_of_support_subset _ fun b hb ↦ ?_
            simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, NNReal.coe_eq_zero] at hb
            exact Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨a, haW, (hc.finite_support a).mem_toFinset.mpr hb.1⟩))
          rw [hlap_a, isDiscreteHarmonic_iff.mp hu a, mul_zero]
        · simp [ψ, hφ_compl a haW]
      have hgreen : ∑ a ∈ S, ∑ b ∈ S, (c a b : ℝ) * ((ψ a - ψ b) * (u a - u b)) = 0 := by
        have h1 : ∑ a ∈ S, ∑ b ∈ S, (c a b : ℝ) * (ψ a * (u b - u a)) = 0 :=
          Finset.sum_eq_zero hrow_zero
        have h2 : ∑ a ∈ S, ∑ b ∈ S, (c a b : ℝ) * (ψ b * (u a - u b)) = 0 := by
          rw [Finset.sum_comm]
          exact (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
            by rw [hc.symm a b]).trans h1
        have hcomb : (∑ a ∈ S, ∑ b ∈ S, (c a b : ℝ) * ((ψ a - ψ b) * (u a - u b))) +
            (∑ a ∈ S, ∑ b ∈ S, (c a b : ℝ) * (ψ a * (u b - u a))) +
            (∑ a ∈ S, ∑ b ∈ S, (c a b : ℝ) * (ψ b * (u a - u b))) = 0 := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by ring
        linarith
      have hpt : ∀ a b : V, (1 / 4 : ℝ) * (φ a ^ 2 + φ b ^ 2) * (u a - u b) ^ 2 ≤
          (ψ a - ψ b) * (u a - u b) + 2 * M ^ 2 * (φ a - φ b) ^ 2 := fun a b ↦ by
        have hua := abs_le.mp (huM a); have hub := abs_le.mp (huM b)
        have hsq1 : 0 ≤ ((φ a - φ b) * (u a - u b)) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ ((φ a + φ b) * (u a - u b) + 2 * (u a + u b) * (φ a - φ b)) ^ 2 :=
          sq_nonneg _
        have hsq3 : 0 ≤ (2 * M - (u a + u b)) * (2 * M + (u a + u b)) * (φ a - φ b) ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
        dsimp only [ψ]; nlinarith
      have hsum_ineq := Finset.sum_le_sum (s := S) fun a _ ↦ Finset.sum_le_sum (s := S) fun b _ ↦
        mul_le_mul_of_nonneg_left (hpt a b) (NNReal.coe_nonneg (c a b))
      have hrhs_eq : ∑ a ∈ S, ∑ b ∈ S,
          (c a b : ℝ) * ((ψ a - ψ b) * (u a - u b) + 2 * M ^ 2 * (φ a - φ b) ^ 2) =
          2 * M ^ 2 * ∑ a ∈ S, ∑ b ∈ S, (c a b : ℝ) * (φ a - φ b) ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hgreen, zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hxS : x ∈ S := Finset.subset_union_left (hVW (by simp [V₀]))
      have hyS : y ∈ S := Finset.subset_union_left (hVW (by simp [V₀]))
      have hxy_le : (c x y : ℝ) * ((1 / 4 : ℝ) * (φ x ^ 2 + φ y ^ 2) * (u x - u y) ^ 2) ≤
          ∑ a ∈ S, ∑ b ∈ S, (c a b : ℝ) * ((1 / 4 : ℝ) * (φ a ^ 2 + φ b ^ 2) * (u a - u b) ^ 2) :=
        (Finset.single_le_sum (f := fun b ↦
          (c x b : ℝ) * ((1 / 4 : ℝ) * (φ x ^ 2 + φ b ^ 2) * (u x - u b) ^ 2))
          (fun _ _ ↦ by positivity) hyS).trans
          (Finset.single_le_sum (f := fun a ↦
            ∑ b ∈ S, (c a b : ℝ) * ((1 / 4 : ℝ) * (φ a ^ 2 + φ b ^ 2) * (u a - u b) ^ 2))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hxS)
      rw [hφ_V₀ x (by simp [V₀]), hφ_V₀ y (by simp [V₀])] at hxy_le
      rw [hrhs_eq] at hsum_ineq
      nlinarith [sq_nonneg M]
    have hsq_nonpos : (c x y : ℝ) * (u x - u y) ^ 2 ≤ 0 := by
      by_contra! hpos
      have hbad := hbound (((c x y : ℝ) * (u x - u y) ^ 2) / (16 * M ^ 2)) (by positivity)
      have heq : 8 * M ^ 2 * (((c x y : ℝ) * (u x - u y) ^ 2) / (16 * M ^ 2)) =
          ((c x y : ℝ) * (u x - u y) ^ 2) / 2 := by field_simp [hMpos.ne']; ring
      linarith
    have h0 : (c x y : ℝ) * (u x - u y) ^ 2 = 0 := le_antisymm hsq_nonpos (by positivity)
    have hsub0 : u x - u y = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (NNReal.coe_pos.mpr hcab_pos).ne')
    linarith
  intro x y; obtain ⟨p⟩ := hconn x y
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hadj_eq hadj).trans ih

end EdgeExtremalLength

/-! ### `[Nontrivial]` witnesses on `Fin 3` and `ℕ` -/

section ExtremalLengthWitnesses

/-- **Positive witness for `IsDiscreteHarmonicOn` on `Fin 3`.** On the unit-conductance 3-path
`0 — 1 — 2`, the linear potential `u(0) = 0, u(1) = 1/2, u(2) = 1` is discrete harmonic on `{1}`. -/
theorem isDiscreteHarmonicOn_fin_three_path_linear :
    IsDiscreteHarmonicOn
      (fun x y : Fin 3 ↦ if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
        then (1 : ℝ≥0) else 0)
      {1} (fun x : Fin 3 ↦ (x : ℝ) / 2) := by
  rw [isDiscreteHarmonicOn_iff]; rintro i rfl
  rw [discreteLaplacian_def, finsum_eq_sum_of_fintype, Fin.sum_univ_three]; norm_num

/-- **Negative witness for `IsDiscreteHarmonicOn` on `Fin 3`.** On the unit-conductance 3-path
`0 — 1 — 2`, the indicator bump `1_{1}` is not discrete harmonic on `{1}`. -/
theorem not_isDiscreteHarmonicOn_fin_three_path_bump :
    ¬ IsDiscreteHarmonicOn
      (fun x y : Fin 3 ↦ if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
        then (1 : ℝ≥0) else 0)
      {1} (fun x : Fin 3 ↦ if x = 1 then (1 : ℝ) else 0) := by
  intro h; have h1 := (isDiscreteHarmonicOn_iff.mp h) 1 rfl
  rw [discreteLaplacian_def, finsum_eq_sum_of_fintype, Fin.sum_univ_three] at h1; norm_num at h1

/-- **Positive witness for `IsExtremalRecurrent` on `ℕ`.** Every finite conductance network with
zero conductance outside a finite set, and in particular the single-edge network on `ℕ` joining `0`
and `1`, is extremal recurrent (`IsExtremalRecurrent`). -/
theorem isExtremalRecurrent_singleEdge_nat :
    let c : ℕ → ℕ → ℝ≥0 := fun x y ↦ if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 0
    IsExtremalRecurrent (conductanceSupportGraph c) c := by
  intro c; rw [isExtremalRecurrent_iff_edgeConductanceToInf_eq_zero]; intro V₀ _
  refine le_antisymm ?_ bot_le
  let W : Finset ℕ := V₀ ∪ {0, 1}
  refine (iInf₂_le W (Finset.coe_subset.mpr Finset.subset_union_left)).trans
    ((edgeConductance_le_of_admissible c (m := fun x y ↦ if x ∈ W ∧ y ∈ W then 0 else 1) ?_).trans
      ?_)
  · refine ⟨fun x y ↦ by dsimp only; split_ifs <;> tauto, fun u hu v hv p ↦ ?_⟩
    obtain ⟨d, hd, _, hdsnd⟩ := p.exists_boundary_dart (W : Set ℕ)
      (Finset.mem_coe.mpr (Finset.mem_union_left _ hu)) hv
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨d, hd, by simp [show d.snd ∉ W from hdsnd]⟩)
  · rw [edgeMetricEnergy_def]
    simp_rw [show ∀ x y : ℕ, (c x y : ℝ≥0∞) * (if x ∈ W ∧ y ∈ W then (0 : ℝ≥0∞) else 1) ^ 2 = 0 by
      intro x y; by_cases h : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [W]
      · simp [c, h]]
    simp

/-- **Negative witness for `IsExtremalRecurrent` on `ℕ`.** The exponential-conductance half-line
`c(n, n + 1) = 2 ^ n` is not extremal recurrent (`¬ IsExtremalRecurrent`), with conductance from
`{0}` to infinity bounded below by `1 / 2`. -/
theorem not_isExtremalRecurrent_expHalfLine_nat :
    let c : ℕ → ℕ → ℝ≥0 :=
      fun x y ↦ if y = x + 1 then (2 : ℝ≥0) ^ x else if x = y + 1 then (2 : ℝ≥0) ^ y else 0
    ¬ IsExtremalRecurrent (conductanceSupportGraph c) c := by
  intro c hrec
  have hlt : edgeConductanceToInf (conductanceSupportGraph c) c {0} < (2 : ℝ≥0∞)⁻¹ :=
    ((isExtremalRecurrent_iff_edgeConductanceToInf_eq_zero.mp hrec) {0} (by simp)) ▸ (by norm_num)
  rw [edgeConductanceToInf_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨W, _, hltW⟩ := hlt; rw [edgeConductance_eq_iInf] at hltW; simp only [iInf_lt_iff] at hltW
  obtain ⟨m, hm, hmE⟩ := hltW
  let N : ℕ := W.sup id + 1
  have hNW : N ∉ W := fun h ↦ by
    have := Finset.le_sup (f := id) h; simp only [id_eq, N] at this; omega
  let walkTo : ∀ k : ℕ, (conductanceSupportGraph c).Walk 0 k := fun k ↦
    Nat.rec SimpleGraph.Walk.nil (fun j ih ↦ ih.append
      ((conductanceSupportGraph_adj c j (j + 1)).mpr ⟨by omega, Or.inl (by simp [c])⟩).toWalk) k
  have hlen : ∀ k : ℕ, ((walkTo k).darts.map (fun d ↦ m d.fst d.snd)).sum =
      ∑ j ∈ Finset.range k, m j (j + 1) := fun k ↦ by
    induction k with | zero => simp [walkTo] | succ j ih => simp [walkTo, Finset.sum_range_succ, ih]
  have hm_ne_top : ∀ j ∈ Finset.range N, m j (j + 1) ≠ ⊤ := fun j _ htop ↦ by
    have hle := single_term_le_edgeMetricEnergy c m j (j + 1)
    rw [htop, sq, ENNReal.top_mul_top, ENNReal.mul_top (by simp [c]),
      ENNReal.mul_top (by norm_num)] at hle
    exact absurd (hle.trans_lt hmE) (not_lt_of_ge le_top)
  have hcs_real : (1 : ℝ) ≤ (∑ j ∈ Finset.range N, ((2 : ℝ) ^ j)⁻¹) *
      ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * (m j (j + 1)).toReal ^ 2 := by
    have hsum_real : (1 : ℝ) ≤ ∑ j ∈ Finset.range N, (m j (j + 1)).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hm_ne_top)
        (hlen N ▸ hm.2 0 (by simp) N hNW (walkTo N))
      rwa [ENNReal.toReal_one, ENNReal.toReal_sum hm_ne_top] at h1
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun j ↦ (Real.sqrt ((2 : ℝ) ^ j))⁻¹) (fun j ↦ Real.sqrt ((2 : ℝ) ^ j) * (m j (j + 1)).toReal)
    rw [Finset.sum_congr rfl fun j _ ↦ show (Real.sqrt ((2 : ℝ) ^ j))⁻¹ *
        (Real.sqrt ((2 : ℝ) ^ j) * (m j (j + 1)).toReal) = (m j (j + 1)).toReal from by
        field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)).ne'],
      Finset.sum_congr rfl fun j _ ↦ show ((Real.sqrt ((2 : ℝ) ^ j))⁻¹) ^ 2 = ((2 : ℝ) ^ j)⁻¹ from
        by rw [inv_pow, Real.sq_sqrt (by positivity)],
      Finset.sum_congr rfl fun j _ ↦ show (Real.sqrt ((2 : ℝ) ^ j) * (m j (j + 1)).toReal) ^ 2 =
        (2 : ℝ) ^ j * (m j (j + 1)).toReal ^ 2 from by rw [mul_pow, Real.sq_sqrt (by positivity)]]
      at hsq
    nlinarith
  have hgeom : ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j)⁻¹ < 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ (inv_pow (2 : ℝ) j).symm, geom_sum_eq (by norm_num)]
    linarith [show (0 : ℝ) < ((2 : ℝ)⁻¹) ^ N by positivity,
      show (((2 : ℝ)⁻¹) ^ N - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * ((2 : ℝ)⁻¹) ^ N by ring]
  have henergy_le : ENNReal.ofReal (∑ j ∈ Finset.range N,
      (2 : ℝ) ^ j * (m j (j + 1)).toReal ^ 2) ≤ edgeMetricEnergy c m := by
    rw [edgeMetricEnergy_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      Finset.sum_congr rfl fun j hj ↦ show ENNReal.ofReal ((2 : ℝ) ^ j * (m j (j + 1)).toReal ^ 2) =
        (c j (j + 1) : ℝ≥0∞) * m j (j + 1) ^ 2 from by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hm_ne_top j hj)]
        simp [c]]
    let S₁ := (Finset.range N).image fun j ↦ (j, j + 1)
    let S₂ := (Finset.range N).image fun j ↦ (j + 1, j)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
      have := Prod.mk.inj hk; omega
    calc ∑ j ∈ Finset.range N, (c j (j + 1) : ℝ≥0∞) * m j (j + 1) ^ 2
        = (2 : ℝ≥0∞)⁻¹ * ∑ p ∈ S₁ ∪ S₂, (c p.1 p.2 : ℝ≥0∞) * m p.1 p.2 ^ 2 := by
            rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
              Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
              Finset.sum_congr rfl fun j _ ↦ show (c (j + 1) j : ℝ≥0∞) * m (j + 1) j ^ 2 =
                (c j (j + 1) : ℝ≥0∞) * m j (j + 1) ^ 2 by
                rw [show c (j + 1) j = c j (j + 1) by simp [c, show j ≠ j + 1 + 1 by omega],
                  hm.1 (j + 1) j],
              ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ∑' x : ℕ, ∑' y : ℕ, (c x y : ℝ≥0∞) * m x y ^ 2 := by
            rw [← tsum_prod' (f := fun p : ℕ × ℕ ↦ (c p.1 p.2 : ℝ≥0∞) * m p.1 p.2 ^ 2)]
            exact mul_le_mul_right
              (Summable.sum_le_tsum (S₁ ∪ S₂) (fun _ _ ↦ bot_le) CompleteLattice.summable) _
  have hlt_real : ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * (m j (j + 1)).toReal ^ 2 < 1 / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp ((show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹
      by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]) ▸
      henergy_le.trans_lt hmE)
  nlinarith [Finset.sum_nonneg (s := Finset.range N)
    fun j _ ↦ show 0 ≤ (2 : ℝ) ^ j * (m j (j + 1)).toReal ^ 2 by positivity]

end ExtremalLengthWitnesses
end ProbabilityTheory
end
