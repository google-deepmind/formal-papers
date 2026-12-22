/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FiniteHeatKernel
public import PaperLib.Combinatorics.WeightedGraph.MinimalHeatKernel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Domain Dirichlet Heat Kernels and Stochastic Completeness

This module constructs the domain Dirichlet heat kernel $p_t^U(x, y)$ on an arbitrary subset
$U \subseteq X$ of a weighted graph $(X, b, m)$ as the monotone supremum of the canonical
finite-subset Dirichlet heat kernels `WeightedGraph.dirichletHeatKernel` over finite subsets
$S \subseteq U$, identifies $p_t^X = p_t$ with the canonical minimal heat kernel
`WeightedGraph.minimalHeatKernel` for $t \ge 0$, and defines stochastic completeness
`WeightedGraph.IsStochasticallyComplete` directly on `WeightedGraph.minimalHeatKernel`, under
standard Lean axioms.

## Main declarations

- **Domain Dirichlet heat kernel**: `WeightedGraph.domainHeatKernel`,
  `WeightedGraph.domainHeatKernel_def`, `WeightedGraph.domainHeatKernel_of_neg`,
  `WeightedGraph.dirichletHeatKernel_le_domainHeatKernel`, `WeightedGraph.domainHeatKernel_nonneg`,
  `WeightedGraph.domainHeatKernel_le_inv`, `WeightedGraph.domainHeatKernel_of_notMem_left`,
  `WeightedGraph.domainHeatKernel_of_notMem_right`, `WeightedGraph.domainHeatKernel_mono`,
  `WeightedGraph.domainHeatKernel_symm`, `WeightedGraph.domainHeatKernel_univ`,
  `WeightedGraph.summable_domainHeatKernel_mul`,
  `WeightedGraph.tsum_domainHeatKernel_mul_le_one`.
- **Exhaustion convergence, regularity, and heat equation**:
  `WeightedGraph.tendsto_dirichletHeatKernel_of_exhaustion`,
  `WeightedGraph.tendsto_dirichletHeatKernel_of_exhaustion_univ`,
  `WeightedGraph.abs_domainHeatKernel_sub_le`,
  `WeightedGraph.continuousOn_domainHeatKernel`,
  `WeightedGraph.measurable_domainHeatKernel`,
  `WeightedGraph.aemeasurable_minimalHeatKernel_Ioi`,
  `WeightedGraph.aestronglyMeasurable_minimalHeatKernel_Ioi`,
  `WeightedGraph.hasDerivAt_domainHeatKernel`.
- **Stochastic completeness**: `WeightedGraph.IsStochasticallyComplete`,
  `WeightedGraph.isStochasticallyComplete_def`, `WeightedGraph.isStochasticallyComplete_iff`,
  `WeightedGraph.isStochasticallyComplete_iff_pos`,
  `WeightedGraph.isStochasticallyComplete_of_finite`.

## References

- M. Keller and D. Lenz, *Dirichlet forms and stochastic completeness of graphs and subgraphs*,
  J. Reine Angew. Math. 666 (2012), 189–223.
- R. K. Wojciechowski, *Stochastic completeness of graphs*, Ph.D. thesis, CUNY, 2008.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
* Andrea Adriani, Alberto G. Setti, *The $ L^1 $-Liouville property on graphs*, arXiv:2305.01300
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace WeightedGraph

/-! ### 1. Domain Dirichlet Heat Kernel and Bridge to `minimalHeatKernel` -/

section DomainHeatKernel

variable {X : Type*} {b : X → X → ℝ}

/-- The domain Dirichlet heat kernel
$p_t^U(x, y) = \sup \{ p_t^S(x, y) : S \subseteq U\text{ finite}\}$
for $t \ge 0$, and $0$ for $t < 0$. -/
@[expose] noncomputable def domainHeatKernel (b : X → X → ℝ) (m : X → ℝ) (U : Set X) (t : ℝ)
    (x y : X) : ℝ :=
  if 0 ≤ t then
    sSup {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧ r = dirichletHeatKernel b m S t x y}
  else 0

lemma domainHeatKernel_def (b : X → X → ℝ) (m : X → ℝ) (U : Set X) (t : ℝ) (x y : X) :
    domainHeatKernel b m U t x y =
      if 0 ≤ t then
        sSup {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧ r = dirichletHeatKernel b m S t x y}
      else 0 :=
  rfl

lemma domainHeatKernel_of_neg (b : X → X → ℝ) (m : X → ℝ) (U : Set X) {t : ℝ} (ht : t < 0)
    (x y : X) :
    domainHeatKernel b m U t x y = 0 := by
  rw [domainHeatKernel_def, ite_eq_right_iff.mpr fun h ↦ False.elim (ht.not_ge h)]

/-- On the full vertex set $U = X$ and for $t \ge 0$, `domainHeatKernel` coincides with the
canonical minimal global heat kernel `minimalHeatKernel`. -/
theorem domainHeatKernel_univ (b : X → X → ℝ) (m : X → ℝ) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    domainHeatKernel b m Set.univ t x y = minimalHeatKernel b m t x y := by
  rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht), minimalHeatKernel_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_range, Set.subset_univ, true_and, eq_comm]

private lemma domainHeatKernel_set_nonempty (b : X → X → ℝ) (m : X → ℝ) (U : Set X) (t : ℝ)
    (x y : X) :
    {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧ r = dirichletHeatKernel b m S t x y}.Nonempty :=
  ⟨dirichletHeatKernel b m ∅ t x y, ∅, by simp, rfl⟩

private lemma domainHeatKernel_set_bddAbove (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Set X) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    BddAbove {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧ r = dirichletHeatKernel b m S t x y} :=
  ⟨(m y)⁻¹, by
    rintro _ ⟨S, _, rfl⟩
    exact dirichletHeatKernel_le_inv hb hm S ht x y⟩

lemma dirichletHeatKernel_le_domainHeatKernel (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U : Set X} {S : Finset X} (hSU : (S : Set X) ⊆ U) {t : ℝ} (ht : 0 ≤ t)
    (x y : X) :
    dirichletHeatKernel b m S t x y ≤ domainHeatKernel b m U t x y := by
  rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
  exact le_csSup (domainHeatKernel_set_bddAbove hb hm U ht x y) ⟨S, hSU, rfl⟩

lemma domainHeatKernel_nonneg (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (U : Set X) (t : ℝ) (x y : X) :
    0 ≤ domainHeatKernel b m U t x y := by
  by_cases ht : 0 ≤ t
  · exact (dirichletHeatKernel_nonneg hb hm ∅ ht x y).trans
      (dirichletHeatKernel_le_domainHeatKernel hb hm (by simp) ht x y)
  · rw [domainHeatKernel_of_neg b m U (lt_of_not_ge ht)]

lemma domainHeatKernel_le_inv (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (U : Set X) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    domainHeatKernel b m U t x y ≤ (m y)⁻¹ := by
  rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
  refine csSup_le (domainHeatKernel_set_nonempty b m U t x y) ?_
  rintro _ ⟨S, _, rfl⟩
  exact dirichletHeatKernel_le_inv hb hm S ht x y

@[simp]
lemma domainHeatKernel_of_notMem_left (b : X → X → ℝ) (m : X → ℝ) (U : Set X) (t : ℝ)
    {x : X} (hx : x ∉ U) (y : X) :
    domainHeatKernel b m U t x y = 0 := by
  by_cases ht : 0 ≤ t
  · rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
    have hset : {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧ r = dirichletHeatKernel b m S t x y} =
        {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨S, hSU, rfl⟩
        exact dirichletHeatKernel_of_notMem_left b m t (fun hxS ↦ hx (hSU hxS)) y
      · rintro rfl
        exact ⟨∅, by simp, (dirichletHeatKernel_empty b m t x y).symm⟩
    rw [hset, csSup_singleton]
  · exact domainHeatKernel_of_neg b m U (lt_of_not_ge ht) x y

@[simp]
lemma domainHeatKernel_of_notMem_right (b : X → X → ℝ) (m : X → ℝ) (U : Set X) (t : ℝ)
    (x : X) {y : X} (hy : y ∉ U) :
    domainHeatKernel b m U t x y = 0 := by
  by_cases ht : 0 ≤ t
  · rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
    have hset : {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧ r = dirichletHeatKernel b m S t x y} =
        {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨S, hSU, rfl⟩
        exact dirichletHeatKernel_of_notMem_right b m t x (fun hyS ↦ hy (hSU hyS))
      · rintro rfl
        exact ⟨∅, by simp, (dirichletHeatKernel_empty b m t x y).symm⟩
    rw [hset, csSup_singleton]
  · exact domainHeatKernel_of_neg b m U (lt_of_not_ge ht) x y

/-- Monotonicity of $p_t^U(x, y)$ in the domain $U \subseteq V$. -/
theorem domainHeatKernel_mono (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {U V : Set X} (hUV : U ⊆ V) (t : ℝ) (x y : X) :
    domainHeatKernel b m U t x y ≤ domainHeatKernel b m V t x y := by
  by_cases ht : 0 ≤ t
  · rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
    refine csSup_le (domainHeatKernel_set_nonempty b m U t x y) ?_
    rintro _ ⟨S, hSU, rfl⟩
    exact dirichletHeatKernel_le_domainHeatKernel hb hm (hSU.trans hUV) ht x y
  · push Not at ht
    rw [domainHeatKernel_of_neg b m U ht, domainHeatKernel_of_neg b m V ht]

/-- Symmetry of the domain Dirichlet heat kernel: $p_t^U(x, y) = p_t^U(y, x)$. -/
theorem domainHeatKernel_symm (hb : IsGraphWeight b) (m : X → ℝ) (U : Set X) (t : ℝ) (x y : X) :
    domainHeatKernel b m U t x y = domainHeatKernel b m U t y x := by
  by_cases ht : 0 ≤ t
  · rw [domainHeatKernel_def, domainHeatKernel_def,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ht),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨S, hSU, rfl⟩
    · exact ⟨S, hSU, dirichletHeatKernel_symm hb m S t x y⟩
    · exact ⟨S, hSU, dirichletHeatKernel_symm hb m S t y x⟩
  · push Not at ht
    rw [domainHeatKernel_of_neg b m U ht, domainHeatKernel_of_neg b m U ht]

private lemma sum_domainHeatKernel_mul_le_one (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Set X) {t : ℝ} (ht : 0 ≤ t) (x : X) (K : Finset X) :
    ∑ y ∈ K, domainHeatKernel b m U t x y * m y ≤ 1 := by
  classical
  have hsup : ∀ y ∈ K, ∀ ε > 0, ∃ S : Finset X, (S : Set X) ⊆ U ∧
      domainHeatKernel b m U t x y - ε ≤ dirichletHeatKernel b m S t x y := by
    intro y _ ε hε
    rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
    have hlt : sSup {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧
          r = dirichletHeatKernel b m S t x y} - ε <
        sSup {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧
          r = dirichletHeatKernel b m S t x y} := by linarith
    obtain ⟨r, ⟨S, hSU, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
      (domainHeatKernel_set_nonempty b m U t x y) hlt
    exact ⟨S, hSU, hr.le⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hK : K.Nonempty
  · choose S _ hS using fun (y : K) ε (hε : 0 < ε) ↦ hsup y.val y.property ε hε
    let M : ℝ := ∑ y ∈ K, m y
    have hM : 0 < M := Finset.sum_pos (fun y _ ↦ hm y) hK
    let ε : ℝ := δ / M
    have hε : 0 < ε := div_pos hδ hM
    let Sbig : Finset X := K.attach.biUnion fun y ↦ S y ε hε
    have hK_le : ∀ y ∈ K, domainHeatKernel b m U t x y - ε ≤
        dirichletHeatKernel b m Sbig t x y := fun y hy ↦
      (hS ⟨y, hy⟩ ε hε).trans (dirichletHeatKernel_mono hb hm
        (Finset.subset_biUnion_of_mem (fun y : K ↦ S y ε hε) (Finset.mem_attach K ⟨y, hy⟩))
        ht x y)
    calc ∑ y ∈ K, domainHeatKernel b m U t x y * m y
        ≤ ∑ y ∈ K, (dirichletHeatKernel b m Sbig t x y + ε) * m y :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right
            (by linarith [hK_le y hy]) (hm y).le
      _ = (∑ y ∈ K, dirichletHeatKernel b m Sbig t x y * m y) + ε * M := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, M]
      _ = (∑ y ∈ K, dirichletHeatKernel b m Sbig t x y * m y) + δ := by
          rw [div_mul_cancel₀ _ hM.ne']
      _ = (∑ y ∈ K ∩ Sbig, dirichletHeatKernel b m Sbig t x y * m y) + δ := by
          congr 1
          refine (Finset.sum_subset Finset.inter_subset_left fun y hyK hyI ↦ ?_).symm
          have hyS : y ∉ Sbig := fun h ↦ hyI (Finset.mem_inter.mpr ⟨hyK, h⟩)
          rw [dirichletHeatKernel_of_notMem_right b m t x hyS, zero_mul]
      _ ≤ (∑ y ∈ Sbig, dirichletHeatKernel b m Sbig t x y * m y) + δ := by
          refine add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
            (s := K ∩ Sbig) (t := Sbig) Finset.inter_subset_right fun y _ _ ↦ ?_) δ
          exact mul_nonneg (dirichletHeatKernel_nonneg hb hm Sbig ht x y) (hm y).le
      _ = (∑ y ∈ Sbig, m y * dirichletHeatKernel b m Sbig t x y) + δ := by
          congr 1; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      _ ≤ 1 + δ := by
          gcongr
          exact sum_dirichletHeatKernel_le_one hb hm Sbig ht x
  · rw [Finset.not_nonempty_iff_eq_empty.mp hK, Finset.sum_empty]
    linarith

/-- **Sub-Markovianity of the domain Dirichlet heat kernel**: for any $U \subseteq X$ and
$t \ge 0$, $y \mapsto p_t^U(x, y) m(y)$ is summable. -/
theorem summable_domainHeatKernel_mul (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (U : Set X) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Summable (fun y ↦ domainHeatKernel b m U t x y * m y) :=
  summable_of_sum_le
    (fun y ↦ mul_nonneg (domainHeatKernel_nonneg hb hm U t x y) (hm y).le)
    (sum_domainHeatKernel_mul_le_one hb hm U ht x)

/-- **Sub-Markovianity of the domain Dirichlet heat kernel**:
$\sum_{y \in X} p_t^U(x, y) m(y) \le 1$ for all $U \subseteq X$ and $t \ge 0$. -/
theorem tsum_domainHeatKernel_mul_le_one (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (U : Set X) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ∑' y, domainHeatKernel b m U t x y * m y ≤ 1 :=
  Real.tsum_le_of_sum_le
    (fun y ↦ mul_nonneg (domainHeatKernel_nonneg hb hm U t x y) (hm y).le)
    (sum_domainHeatKernel_mul_le_one hb hm U ht x)

/-- **Monotone exhaustion convergence**: if $(S_n)_{n \in \mathbb{N}}$ is a nondecreasing sequence
of finite subsets of $U$ with $\bigcup_n S_n = U$, then
$\lim_{n \to \infty} p_t^{S_n}(x, y) = p_t^U(x, y)$ for all $t \ge 0$ and $x, y \in X$. -/
theorem tendsto_dirichletHeatKernel_of_exhaustion (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U : Set X} {S : ℕ → Finset X} (hmono : Monotone S)
    (huniv : (⋃ n, (S n : Set X)) = U) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    Tendsto (fun n ↦ dirichletHeatKernel b m (S n) t x y) atTop
      (nhds (domainHeatKernel b m U t x y)) := by
  have hmono_val : Monotone (fun n ↦ dirichletHeatKernel b m (S n) t x y) :=
    fun _ _ hij ↦ dirichletHeatKernel_mono hb hm (hmono hij) ht x y
  have hSU : ∀ n, (S n : Set X) ⊆ U := fun n ↦ huniv ▸ Set.subset_iUnion (fun k ↦ (S k : Set X)) n
  have hbdd : BddAbove (Set.range (fun n ↦ dirichletHeatKernel b m (S n) t x y)) :=
    ⟨domainHeatKernel b m U t x y, by
      rintro _ ⟨n, rfl⟩
      exact dirichletHeatKernel_le_domainHeatKernel hb hm (hSU n) ht x y⟩
  have htend := tendsto_atTop_ciSup hmono_val hbdd
  have heq : (⨆ n, dirichletHeatKernel b m (S n) t x y) = domainHeatKernel b m U t x y := by
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun n ↦ dirichletHeatKernel_le_domainHeatKernel hb hm (hSU n) ht x y
    · rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
      refine csSup_le (domainHeatKernel_set_nonempty b m U t x y) ?_
      rintro _ ⟨T, hTU, rfl⟩
      have hT_ex : ∀ z ∈ T, ∃ n : ℕ, z ∈ S n := fun z hz ↦ by
        have hzU : z ∈ U := hTU hz
        rw [← huniv, Set.mem_iUnion] at hzU
        exact hzU
      choose idx hidx using fun z : T ↦ hT_ex z.val z.property
      let N : ℕ := Finset.univ.sup idx
      have hTN : T ⊆ S N := fun z hz ↦
        hmono (Finset.le_sup (Finset.mem_univ ⟨z, hz⟩)) (hidx ⟨z, hz⟩)
      exact (dirichletHeatKernel_mono hb hm hTN ht x y).trans (le_ciSup hbdd N)
  rwa [heq] at htend

/-- Monotone exhaustion convergence to the canonical minimal global heat kernel `minimalHeatKernel`
for $t \ge 0$. -/
theorem tendsto_dirichletHeatKernel_of_exhaustion_univ (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {S : ℕ → Finset X} (hmono : Monotone S)
    (huniv : (⋃ n, (S n : Set X)) = Set.univ) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    Tendsto (fun n ↦ dirichletHeatKernel b m (S n) t x y) atTop
      (nhds (minimalHeatKernel b m t x y)) := by
  rw [← domainHeatKernel_univ b m ht x y]
  exact tendsto_dirichletHeatKernel_of_exhaustion hb hm hmono huniv ht x y

/-! ### 2. Time Regularity, Measurability, and Interior Heat Equation -/

/-- Uniform Lipschitz continuity in time $t \ge 0$ of $p_t^U(x, y)$. -/
theorem abs_domainHeatKernel_sub_le (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (U : Set X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : X) :
    |domainHeatKernel b m U t x y - domainHeatKernel b m U s x y| ≤
      2 * normWeightedDegree b m y * (m x)⁻¹ * |t - s| := by
  let C : ℝ := 2 * normWeightedDegree b m y * (m x)⁻¹ * |t - s|
  have h1 : domainHeatKernel b m U t x y - domainHeatKernel b m U s x y ≤ C := by
    rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
    refine sub_le_iff_le_add.mpr (csSup_le (domainHeatKernel_set_nonempty b m U t x y) ?_)
    rintro _ ⟨S, hSU, rfl⟩
    have hS_lip := abs_dirichletHeatKernel_sub_le hb hfin hm S hs ht x y
    have hS_s := dirichletHeatKernel_le_domainHeatKernel hb hm hSU hs x y
    linarith [(abs_le.mp hS_lip).2]
  have h2 : domainHeatKernel b m U s x y - domainHeatKernel b m U t x y ≤ C := by
    rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)]
    refine sub_le_iff_le_add.mpr (csSup_le (domainHeatKernel_set_nonempty b m U s x y) ?_)
    rintro _ ⟨S, hSU, rfl⟩
    have hS_lip := abs_dirichletHeatKernel_sub_le hb hfin hm S hs ht x y
    have hS_t := dirichletHeatKernel_le_domainHeatKernel hb hm hSU ht x y
    linarith [(abs_le.mp hS_lip).1]
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Continuity of $t \mapsto p_t^U(x, y)$ on $[0, \infty)$. -/
theorem continuousOn_domainHeatKernel (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (U : Set X) (x y : X) :
    ContinuousOn (fun t ↦ domainHeatKernel b m U t x y) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  let K : ℝ := 2 * normWeightedDegree b m y * (m x)⁻¹ + 1
  have hK : 0 < K := by
    have h0 : 0 ≤ 2 * normWeightedDegree b m y * (m x)⁻¹ :=
      mul_nonneg (mul_nonneg (by norm_num) (normWeightedDegree_nonneg hb (fun z ↦ (hm z).le) y))
        (inv_nonneg.mpr (hm x).le)
    linarith
  refine ⟨ε / K, div_pos hε hK, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlip := abs_domainHeatKernel_sub_le hb hfin hm U ht hs x y
  calc |domainHeatKernel b m U s x y - domainHeatKernel b m U t x y|
      ≤ 2 * normWeightedDegree b m y * (m x)⁻¹ * |s - t| := hlip
    _ ≤ K * |s - t| := by gcongr; linarith
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Borel measurability of $t \mapsto p_t^U(x, y)$ on $\mathbb{R}$. -/
theorem measurable_domainHeatKernel (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (U : Set X) (x y : X) :
    Measurable (fun t ↦ domainHeatKernel b m U t x y) := by
  classical
  have hpiece : (fun t ↦ domainHeatKernel b m U t x y) =
      Set.piecewise (Set.Ici 0) (fun t ↦ domainHeatKernel b m U t x y) (fun _ ↦ 0) := by
    ext t
    by_cases ht : 0 ≤ t
    · simp [Set.piecewise, ht]
    · simp [Set.piecewise, ht, domainHeatKernel_of_neg b m U (lt_of_not_ge ht) x y]
  rw [hpiece]
  exact ContinuousOn.measurable_piecewise (continuousOn_domainHeatKernel hb hfin hm U x y)
    continuousOn_const measurableSet_Ici

/-- `AEMeasurable` on $(0, \infty)$ for the canonical minimal heat kernel `minimalHeatKernel`. -/
theorem aemeasurable_minimalHeatKernel_Ioi (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (x y : X) (μ : Measure ℝ) :
    AEMeasurable (fun t ↦ minimalHeatKernel b m t x y) (μ.restrict (Set.Ioi (0 : ℝ))) :=
  ((continuousOn_minimalHeatKernel hb hfin hm x y).mono Set.Ioi_subset_Ici_self).aemeasurable
    measurableSet_Ioi

/-- `AEStronglyMeasurable` on $(0, \infty)$ for the canonical minimal heat kernel
`minimalHeatKernel`. -/
theorem aestronglyMeasurable_minimalHeatKernel_Ioi (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) (x y : X) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun t ↦ minimalHeatKernel b m t x y)
      (μ.restrict (Set.Ioi (0 : ℝ))) :=
  ((continuousOn_minimalHeatKernel hb hfin hm x y).mono
    Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

/-- **Heat equation on interior vertices**: if $x, y \in U$ and every neighbor of $y$ in the
support graph lies in $U$, then for all $t > 0$,
$\partial_t p_t^U(x, y) = -(\mathcal{L}_{b, m, y} p_t^U(x, \cdot))(y)$. -/
theorem hasDerivAt_domainHeatKernel (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {U : Set X} {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (hneigh : ∀ z, b y z ≠ 0 → z ∈ U) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ domainHeatKernel b m U s x y)
      (-weightedFormalLaplacian b m (domainHeatKernel b m U t x) y) t := by
  classical
  let V₀ : Finset X := insert x (insert y ((hfin y).toFinset))
  have hV₀U : (V₀ : Set X) ⊆ U := by
    intro z hz
    simp only [V₀, Finset.mem_coe, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz'
    · exact hx
    · exact hy
    · exact hneigh z ((hfin y).mem_toFinset.mp hz')
  let T : ℝ := t + 1
  have hT : t < T := by dsimp [T]; linarith
  have happrox : ∀ z ∈ V₀, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T → ∀ n : ℕ, ∃ S : Finset X,
      (S : Set X) ⊆ U ∧
        domainHeatKernel b m U q x z - 1 / ((n : ℝ) + 1) ≤
          dirichletHeatKernel b m S q x z := by
    intro z _ q hq0 _ n
    rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hq0)]
    have hlt : sSup {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧
          r = dirichletHeatKernel b m S q x z} - 1 / ((n : ℝ) + 1) <
        sSup {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧
          r = dirichletHeatKernel b m S q x z} := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨S, hSU, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
      (domainHeatKernel_set_nonempty b m U q x z) hlt
    exact ⟨S, hSU, hr.le⟩
  have happrox' : ∀ (z : V₀) (q : ℚ) (n : ℕ), ∃ S : Finset X,
      (S : Set X) ⊆ U ∧
        (0 ≤ (q : ℝ) → (q : ℝ) ≤ T →
          domainHeatKernel b m U q x z.val - 1 / ((n : ℝ) + 1) ≤
            dirichletHeatKernel b m S q x z.val) := by
    intro z q n
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ T
    · obtain ⟨S, hSU, hle⟩ := happrox z.val z.property q hq.1 hq.2 n
      exact ⟨S, hSU, fun _ _ ↦ hle⟩
    · exact ⟨∅, by simp, fun hq0 hqT ↦ False.elim (hq ⟨hq0, hqT⟩)⟩
  choose S_pt hS_ptU hS_pt using happrox'
  let enumQ : ℕ → ℚ := fun n ↦ (Encodable.decode₂ ℚ n).getD 0
  have henumQ_surj : Function.Surjective enumQ := fun q ↦
    ⟨Encodable.encode q, by simp [enumQ]⟩
  let S_seq : ℕ → Finset X := fun n ↦
    V₀ ∪ (Finset.range (n + 1)).biUnion fun i ↦
      (Finset.range (n + 1)).biUnion fun k ↦
        V₀.attach.biUnion fun z ↦ S_pt z (enumQ i) k
  have hS_U : ∀ n, (S_seq n : Set X) ⊆ U := fun n w hw ↦ by
    simp only [S_seq, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hw
    rcases hw with hwV | ⟨i, _, k, _, z, _, hwS⟩
    · exact hV₀U hwV
    · exact (hS_ptU z (enumQ i) k) hwS
  have hyS : ∀ n, y ∈ S_seq n := fun n ↦
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
  have hconv_rat : ∀ z ∈ V₀, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T →
      Tendsto (fun n ↦ dirichletHeatKernel b m (S_seq n) q x z) atTop
        (nhds (domainHeatKernel b m U q x z)) := by
    intro z hzV q hq0 hqT
    obtain ⟨i₀, hi₀⟩ := henumQ_surj q
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ ↦
        domainHeatKernel b m U q x z - 1 / ((n : ℝ) + 1))
      (h := fun _ ↦ domainHeatKernel b m U q x z) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    · refine Filter.eventually_atTop.mpr ⟨max i₀ 0, fun n hn ↦ ?_⟩
      have hi : i₀ < n + 1 := by omega
      have hsub_pt : S_pt ⟨z, hzV⟩ q n ⊆ S_seq n := by
        intro w hw
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_range.mpr hi,
          Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n),
            Finset.mem_biUnion.mpr ⟨⟨z, hzV⟩, Finset.mem_attach _ _, hi₀ ▸ hw⟩⟩⟩)
      have happrox_n := hS_pt ⟨z, hzV⟩ q n hq0 hqT
      exact happrox_n.trans (dirichletHeatKernel_mono hb hm hsub_pt hq0 x z)
    · exact Filter.Eventually.of_forall fun n ↦
        dirichletHeatKernel_le_domainHeatKernel hb hm (hS_U n) hq0 x z
  have hconv_all : ∀ z ∈ V₀, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun n ↦ dirichletHeatKernel b m (S_seq n) s x z) atTop
        (nhds (domainHeatKernel b m U s x z)) := by
    intro z hzV s hs
    let L : ℝ := 2 * normWeightedDegree b m z * (m x)⁻¹
    have hL : 0 ≤ L := mul_nonneg (mul_nonneg (by norm_num)
      (normWeightedDegree_nonneg hb (fun w ↦ (hm w).le) z)) (inv_nonneg.mpr (hm x).le)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hT0 : (0 : ℝ) < T := by dsimp [T]; linarith
    obtain ⟨q, hq_lo, hq_hi⟩ :
        ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ T ∧ |s - (q : ℝ)| < ε / (3 * (L + 1)) := by
      let η : ℝ := ε / (4 * (L + 1))
      have hη : 0 < η := div_pos hε (by positivity)
      let a : ℝ := max 0 (s - η)
      let b' : ℝ := min T (s + η)
      have hab : a < b' := by
        dsimp [a, b']
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        refine ⟨⟨hT0, by linarith [hs.1, hη]⟩, ⟨by linarith [hs.2, hη], by linarith [hη]⟩⟩
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
      have hq0 : (0 : ℝ) ≤ q := (le_max_left 0 _).trans hqa.le
      have hqT : (q : ℝ) ≤ T := hqb.le.trans (min_le_left T _)
      have hsq : |s - (q : ℝ)| < ε / (3 * (L + 1)) := by
        have h1 : s - η < q := (le_max_right _ _).trans_lt hqa
        have h2 : (q : ℝ) < s + η := hqb.trans_le (min_le_right _ _)
        rw [abs_sub_lt_iff]
        have hη_lt : η < ε / (3 * (L + 1)) := by
          dsimp [η]
          exact div_lt_div_of_pos_left hε (by positivity) (by linarith)
        constructor <;> linarith
      exact ⟨q, hq0, hqT, hsq⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hconv_rat z hzV q hq_lo hq_hi.1))
      (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |dirichletHeatKernel b m (S_seq n) s x z -
        dirichletHeatKernel b m (S_seq n) q x z| ≤ L * |s - (q : ℝ)| :=
      abs_dirichletHeatKernel_sub_le hb hfin hm (S_seq n) hq_lo hs.1 x z
    have h2 : |dirichletHeatKernel b m (S_seq n) q x z -
        domainHeatKernel b m U q x z| < ε / 3 := by
      simpa [Real.dist_eq] using hN n hn
    have h3 : |domainHeatKernel b m U q x z - domainHeatKernel b m U s x z| ≤
        L * |s - (q : ℝ)| := by
      rw [abs_sub_comm (domainHeatKernel b m U q x z)]
      exact abs_domainHeatKernel_sub_le hb hfin hm U hq_lo hs.1 x z
    have hLs : L * |s - (q : ℝ)| < ε / 3 := by
      calc L * |s - (q : ℝ)| ≤ (L + 1) * |s - (q : ℝ)| := by gcongr; linarith
        _ < (L + 1) * (ε / (3 * (L + 1))) := mul_lt_mul_of_pos_left hq_hi.2 (by positivity)
        _ = ε / 3 := by field_simp [show L + 1 ≠ 0 by linarith]
    have htri : |dirichletHeatKernel b m (S_seq n) s x z - domainHeatKernel b m U s x z| ≤
        |dirichletHeatKernel b m (S_seq n) s x z - dirichletHeatKernel b m (S_seq n) q x z| +
          |dirichletHeatKernel b m (S_seq n) q x z - domainHeatKernel b m U q x z| +
          |domainHeatKernel b m U q x z - domainHeatKernel b m U s x z| := by
      have ht1 := abs_add_le
        (dirichletHeatKernel b m (S_seq n) s x z - dirichletHeatKernel b m (S_seq n) q x z)
        (dirichletHeatKernel b m (S_seq n) q x z - domainHeatKernel b m U s x z)
      have ht2 := abs_add_le
        (dirichletHeatKernel b m (S_seq n) q x z - domainHeatKernel b m U q x z)
        (domainHeatKernel b m U q x z - domainHeatKernel b m U s x z)
      have heq1 : dirichletHeatKernel b m (S_seq n) s x z - domainHeatKernel b m U s x z =
          (dirichletHeatKernel b m (S_seq n) s x z -
            dirichletHeatKernel b m (S_seq n) q x z) +
            (dirichletHeatKernel b m (S_seq n) q x z - domainHeatKernel b m U s x z) := by
        ring
      have heq2 : dirichletHeatKernel b m (S_seq n) q x z - domainHeatKernel b m U s x z =
          (dirichletHeatKernel b m (S_seq n) q x z - domainHeatKernel b m U q x z) +
            (domainHeatKernel b m U q x z - domainHeatKernel b m U s x z) := by
        ring
      linarith [heq1 ▸ ht1, heq2 ▸ ht2]
    linarith
  have hint_eq : ∀ t₁ : ℝ, 0 ≤ t₁ → t₁ ≤ T →
      domainHeatKernel b m U t₁ x y - domainHeatKernel b m U 0 x y =
        ∫ s in (0 : ℝ)..t₁, (-weightedFormalLaplacian b m (domainHeatKernel b m U s x) y) := by
    intro t₁ ht₁0 ht₁T
    have hS_int : ∀ n : ℕ,
        dirichletHeatKernel b m (S_seq n) t₁ x y - dirichletHeatKernel b m (S_seq n) 0 x y =
          ∫ s in (0 : ℝ)..t₁,
            (-weightedFormalLaplacian b m (dirichletHeatKernel b m (S_seq n) s x) y) := by
      intro n
      have hcont : ContinuousOn (fun s ↦ dirichletHeatKernel b m (S_seq n) s x y)
          (Set.Icc 0 t₁) :=
        (continuous_dirichletHeatKernel hb hm (S_seq n) x y).continuousOn
      have hderiv : ∀ s ∈ Set.Ioo 0 t₁,
          HasDerivAt (fun r ↦ dirichletHeatKernel b m (S_seq n) r x y)
            (-weightedFormalLaplacian b m (dirichletHeatKernel b m (S_seq n) s x) y) s :=
        fun s _ ↦ hasDerivAt_dirichletHeatKernel_weightedFormalLaplacian hb hm x (hyS n) s
      have hint_f : IntervalIntegrable
          (fun s ↦ -weightedFormalLaplacian b m (dirichletHeatKernel b m (S_seq n) s x) y)
          volume 0 t₁ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ht₁0]
        refine ContinuousOn.neg ?_
        simp_rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
        refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun z _ ↦
          ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_))
        · exact (continuous_dirichletHeatKernel hb hm (S_seq n) x y).continuousOn
        · exact (continuous_dirichletHeatKernel hb hm (S_seq n) x z).continuousOn
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁0 hcont hderiv hint_f).symm
    have hLHS : Tendsto (fun n ↦
        dirichletHeatKernel b m (S_seq n) t₁ x y - dirichletHeatKernel b m (S_seq n) 0 x y)
        atTop (nhds (domainHeatKernel b m U t₁ x y - domainHeatKernel b m U 0 x y)) := by
      have hyV : y ∈ V₀ := Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
      exact (hconv_all y hyV t₁ ⟨ht₁0, ht₁T⟩).sub
        (hconv_all y hyV 0 ⟨le_rfl, ht₁0.trans ht₁T⟩)
    have hRHS : Tendsto (fun n ↦
        ∫ s in (0 : ℝ)..t₁,
          (-weightedFormalLaplacian b m (dirichletHeatKernel b m (S_seq n) s x) y))
        atTop
        (nhds (∫ s in (0 : ℝ)..t₁,
          (-weightedFormalLaplacian b m (domainHeatKernel b m U s x) y))) := by
      let C : ℝ := 2 * normWeightedDegree b m y * (m x)⁻¹
      simp_rw [intervalIntegral.integral_of_le ht₁0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (F := fun n s ↦ -weightedFormalLaplacian b m (dirichletHeatKernel b m (S_seq n) s x) y)
        (f := fun s ↦ -weightedFormalLaplacian b m (domainHeatKernel b m U s x) y) ?_ ?_ ?_ ?_
      · intro n
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        refine ContinuousOn.neg ?_
        simp_rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
        refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun z _ ↦
          ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_))
        · exact (continuous_dirichletHeatKernel hb hm (S_seq n) x y).continuousOn
        · exact (continuous_dirichletHeatKernel hb hm (S_seq n) x z).continuousOn
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · intro n
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
        rw [Real.norm_eq_abs]
        exact abs_deriv_dirichletHeatKernel_le hb hfin hm (S_seq n) hs.1.le
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
        have hyV : y ∈ V₀ := Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
        have hs0 : 0 ≤ s := hs.1.le
        have hsT : s ≤ T := hs.2.trans ht₁T
        simp_rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
        refine Tendsto.neg (Tendsto.const_mul _ (tendsto_finsetSum _ fun z hz ↦
          Tendsto.const_mul _ ((hconv_all y hyV s ⟨hs0, hsT⟩).sub
            (hconv_all z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)) s
              ⟨hs0, hsT⟩))))
    have hRHS' := hRHS.congr (fun n ↦ (hS_int n).symm)
    exact tendsto_nhds_unique hLHS hRHS'
  let g : ℝ → ℝ := fun s ↦ -weightedFormalLaplacian b m (domainHeatKernel b m U s x) y
  have hg_cont : ContinuousAt g t := by
    dsimp [g]
    refine ContinuousAt.neg ?_
    simp_rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
    refine ContinuousAt.const_mul (tendsto_finsetSum _ fun z _ ↦
      Tendsto.const_mul _ (Tendsto.sub ?_ ?_)) _
    · exact (continuousOn_domainHeatKernel hb hfin hm U x y).continuousAt (Ici_mem_nhds ht)
    · exact (continuousOn_domainHeatKernel hb hfin hm U x z).continuousAt (Ici_mem_nhds ht)
  have hg_int : IntervalIntegrable g volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by dsimp [T]; linarith)]
    dsimp [g]
    refine ContinuousOn.neg ?_
    simp_rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
    refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun z _ ↦
      ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_))
    · exact (continuousOn_domainHeatKernel hb hfin hm U x y).mono (fun s hs ↦ hs.1)
    · exact (continuousOn_domainHeatKernel hb hfin hm U x z).mono (fun s hs ↦ hs.1)
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 t) volume := by
    have hg_on : ContinuousOn g (Set.Ici 0) := by
      dsimp [g]
      refine ContinuousOn.neg ?_
      simp_rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
      refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun z _ ↦
        ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_))
      · exact continuousOn_domainHeatKernel hb hfin hm U x y
      · exact continuousOn_domainHeatKernel hb hfin hm U x z
    have hioi : ContinuousOn g (Set.Ioi 0) := hg_on.mono Set.Ioi_subset_Ici_self
    exact hioi.stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (hg_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.le (by linarith))))
    hg_meas hg_cont
  have hconst_add := hFTC.const_add (domainHeatKernel b m U 0 x y)
  have hev_eq : (fun s ↦ domainHeatKernel b m U 0 x y + ∫ r in (0 : ℝ)..s, g r) =ᶠ[𝓝 t]
      fun s ↦ domainHeatKernel b m U s x y := by
    filter_upwards [Ioo_mem_nhds ht hT] with s hs
    have h := hint_eq s hs.1.le hs.2.le
    dsimp [g]
    linarith
  exact hconst_add.congr_of_eventuallyEq hev_eq.symm

/-! ### 3. Stochastic Completeness -/

/-- A weighted graph $(X, b, m)$ is **stochastically complete** if
$\sum_{y \in X} p_t(x, y) m(y) = 1$ for all $x \in X$ and all $t \ge 0$, where $p_t$ is the
canonical minimal global heat kernel `minimalHeatKernel`. -/
@[expose] def IsStochasticallyComplete (b : X → X → ℝ) (m : X → ℝ) : Prop :=
  ∀ x : X, ∀ t : ℝ, 0 ≤ t → (∑' y : X, minimalHeatKernel b m t x y * m y) = 1

lemma isStochasticallyComplete_def (b : X → X → ℝ) (m : X → ℝ) :
    IsStochasticallyComplete b m =
      ∀ x : X, ∀ t : ℝ, 0 ≤ t → (∑' y : X, minimalHeatKernel b m t x y * m y) = 1 :=
  rfl

@[simp, grind =]
lemma isStochasticallyComplete_iff (b : X → X → ℝ) (m : X → ℝ) :
    IsStochasticallyComplete b m ↔
      ∀ x : X, ∀ t : ℝ, 0 ≤ t → (∑' y : X, minimalHeatKernel b m t x y * m y) = 1 :=
  Iff.rfl

/-- Under a strictly positive vertex measure $m > 0$, stochastic completeness is equivalent to
$\sum_{y \in X} p_t(x, y) m(y) = 1$ for all $x \in X$ and strictly positive times $t > 0$. -/
theorem isStochasticallyComplete_iff_pos (b : X → X → ℝ) {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsStochasticallyComplete b m ↔
      ∀ x : X, ∀ t : ℝ, 0 < t → (∑' y : X, minimalHeatKernel b m t x y * m y) = 1 := by
  constructor
  · intro h x t ht; exact h x t ht.le
  · intro h x t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [tsum_eq_single x fun y hy ↦ by
        rw [minimalHeatKernel_zero_of_ne b m (Ne.symm hy), zero_mul],
        minimalHeatKernel_zero_self b hm x, inv_mul_cancel₀ (hm x).ne']
    · exact h x t ht_pos

/-- Every finite weighted graph $(X, b, m)$ is stochastically complete. -/
theorem isStochasticallyComplete_of_finite [Finite X] (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) :
    IsStochasticallyComplete b m := by
  let _ := Fintype.ofFinite X
  intro x t ht
  rw [tsum_fintype]
  have hterm : ∀ y : X, minimalHeatKernel b m t x y * m y =
      dirichletHeatKernel b m Finset.univ t x y * m y := fun y ↦ by
    rw [minimalHeatKernel_eq_dirichletHeatKernel_univ hb hm ht x y]
  simp_rw [hterm]
  exact sum_dirichletHeatKernel_mul_eq_one_of_closed hb hm (C := Finset.univ) (S := Finset.univ)
    Finset.Subset.rfl (fun _ _ z hz ↦ False.elim (hz (Finset.mem_univ z))) ht (Finset.mem_univ x)

end DomainHeatKernel

end WeightedGraph
