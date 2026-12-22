/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.HardyRellich
public import PaperLib.Combinatorics.WeightedGraph.Metric

/-!
# Normalized Graph Laplacians, Discrete Integration by Parts, and Ground-State Transforms

This module develops the $\mu$-normalized Laplacian $\Delta$ on locally finite weighted graphs
$(V, \omega, \mu)$, the extended nonnegative vertex-set measure $\mu(B) \in [0, \infty]$, discrete
integration by parts against finitely supported functions, the strong maximum and positivity
principle for $\mu$-superharmonic functions on connected graphs, and Doob's ground-state
$H$-transform $(V, \omega^H, \mu_H)$ with its associated $H$-Laplacian $\Delta_H$ and pointwise
quotient identity. All results are proved under standard Lean axioms.

## Main declarations

- **Weighted graph helpers and extended vertex-set measure**:
  `WeightedGraph.isGraphWeight_of_locallyFinite`, `WeightedGraph.locallyFiniteSupportGraph`,
  `WeightedGraph.weightedDegree_eq_sum_toFinset`,
  `WeightedGraph.weightedDegree_eq_sum_neighborFinset`, `WeightedGraph.vertexSetMeasure`,
  `WeightedGraph.vertexSetMeasure_coe_finset`,
  `WeightedGraph.vertexSetMeasure_eq_ofReal_sum_of_finite`, `WeightedGraph.vertexSetMeasure_mono`,
  `WeightedGraph.vertexSetMeasure_union_le`, `WeightedGraph.vertexSetMeasure_biUnion_finset_le`,
  `WeightedGraph.ofReal_le_vertexSetMeasure_of_mem`,
  `WeightedGraph.vertexSetMeasure_lt_top_of_finite`.
- **Edge difference operator, $\mu$-normalized Laplacian, integration by parts, and strong
  positivity principle**:
  `WeightedGraph.edgeDiff`, `WeightedGraph.muLaplacian`,
  `WeightedGraph.muLaplacian_eq_neg_formalLaplacian_div`,
  `WeightedGraph.muLaplacian_eq_sum_of_support_subset`,
  `WeightedGraph.muLaplacian_eq_sum_toFinset`, `WeightedGraph.muLaplacian_eq_sum_neighborFinset`,
  `WeightedGraph.finite_support_muLaplacian`, `WeightedGraph.summable_muLaplacian_mul`,
  `WeightedGraph.summable_mul_muLaplacian`, `WeightedGraph.summable_omega_mul_edgeDiff`,
  `WeightedGraph.tsum_muLaplacian_mul_eq_neg_half_tsum_edgeDiff`,
  `WeightedGraph.neg_half_tsum_edgeDiff_eq_tsum_mul_muLaplacian`,
  `WeightedGraph.tsum_muLaplacian_mul_eq_tsum_mul_muLaplacian`,
  `WeightedGraph.eq_zero_or_forall_pos_of_muLaplacian_nonpos`.
- **Ground-state transformed vertex measure and $H$-Laplacian**:
  `WeightedGraph.gstMeasure`, `WeightedGraph.isLocallyFiniteWeight_gstWeight`,
  `WeightedGraph.isGraphWeight_gstWeight_of_locallyFinite`, `WeightedGraph.muHLaplacian`,
  `WeightedGraph.finite_support_muHLaplacian`,
  `WeightedGraph.supportGraph_gstWeight_of_locallyFinite`,
  `WeightedGraph.connected_supportGraph_gstWeight`,
  `WeightedGraph.eq_zero_or_forall_pos_of_muHLaplacian_nonpos`, `WeightedGraph.muHLaplacian_div`.
- **Concrete half-line benchmarks**:
  `WeightedGraph.muLaplacian_natRayGraph_zero`, `WeightedGraph.muLaplacian_natRayGraph_succ`.

## References

- A. Grigor'yan, *Introduction to Analysis on Graphs*, AMS University Lecture Series 71, American
  Mathematical Society, Providence, RI, 2018.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*, Grundlehren
  der mathematischen Wissenschaften 358, Springer, Cham, 2021.
* Mohamed Jleli, Bessem Samet, *A Capacitary Approach to Semilinear Elliptic Inequalities with
  Potentials on Weighted Graphs*, arXiv:2606.19650 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

namespace WeightedGraph

/-! ### Weighted Graph Helpers and Extended Vertex-Set Measure -/

section WeightedGraphHelpers

variable {V : Type*}

/-- Every nonnegative, symmetric, loopless, locally finite edge weight is locally summable and
therefore satisfies `IsGraphWeight`. -/
theorem isGraphWeight_of_locallyFinite {ω : V → V → ℝ}
    (hnn : ∀ x y, 0 ≤ ω x y) (hsym : ∀ x y, ω x y = ω y x)
    (hdiag : ∀ x, ω x x = 0) (hfin : IsLocallyFiniteWeight ω) :
    IsGraphWeight ω := by
  rw [isGraphWeight_iff]
  refine ⟨hnn, hsym, hdiag, fun x ↦ summable_of_ne_finset_zero (s := (hfin.finite x).toFinset)
    fun y hy ↦ by by_contra hne; exact hy ((hfin.finite x).mem_toFinset.mpr hne)⟩

/-- A locally finite edge weight induces a `SimpleGraph.LocallyFinite` instance on its
combinatorial support graph. -/
@[expose, instance_reducible]
noncomputable def locallyFiniteSupportGraph {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω) :
    (supportGraph ω hω).LocallyFinite :=
  fun x ↦ ((hfin.finite x).subset fun _ hy ↦ ((supportGraph_adj ω hω x _).mp hy).ne').fintype

/-- For a locally finite edge weight $\omega$, the weighted degree at $x$ equals the finite sum
$\sum_{y \in \{y \mid \omega_{xy} \ne 0\}} \omega_{xy}$. -/
theorem weightedDegree_eq_sum_toFinset {ω : V → V → ℝ} (hfin : IsLocallyFiniteWeight ω) (x : V) :
    weightedDegree ω x = ∑ y ∈ (hfin.finite x).toFinset, ω x y := by
  rw [weightedDegree_def, tsum_eq_sum (s := (hfin.finite x).toFinset)]
  exact fun y hy ↦ by by_contra hne; exact hy ((hfin.finite x).mem_toFinset.mpr hne)

/-- For a graph weight $\omega$ with locally finite support graph, the weighted degree at $x$
equals the sum $\sum_{y \sim x} \omega_{xy}$ over the support-graph neighborhood of $x$. -/
theorem weightedDegree_eq_sum_neighborFinset {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    [(supportGraph ω hω).LocallyFinite] (x : V) :
    weightedDegree ω x = ∑ y ∈ (supportGraph ω hω).neighborFinset x, ω x y := by
  rw [weightedDegree_def, tsum_eq_sum (s := (supportGraph ω hω).neighborFinset x)]
  intro y hy; by_contra hne; apply hy
  rw [SimpleGraph.mem_neighborFinset, supportGraph_adj]
  exact lt_of_le_of_ne (hω.nonneg x y) (Ne.symm hne)

/-- The extended nonnegative vertex-set measure $\mu(B) = \sum_{x \in B} \mu(x)$ valued in
$\mathbb{R}_{\ge 0}^\infty$, so that divergent sums over infinite subsets evaluate to $\top$. -/
@[expose] noncomputable def vertexSetMeasure (μ : V → ℝ) (B : Set V) : ℝ≥0∞ :=
  ∑' x : B, ENNReal.ofReal (μ x)

lemma vertexSetMeasure_def (μ : V → ℝ) (B : Set V) :
    vertexSetMeasure μ B = ∑' x : B, ENNReal.ofReal (μ x) := rfl

@[simp, grind =] lemma vertexSetMeasure_empty (μ : V → ℝ) : vertexSetMeasure μ ∅ = 0 := by
  simp [vertexSetMeasure_def]

/-- For a nonnegative vertex measure $\mu \ge 0$ and a finite set $S$, `vertexSetMeasure`
coincides with `ENNReal.ofReal (∑ x ∈ S, μ x)`. -/
theorem vertexSetMeasure_coe_finset {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (S : Finset V) :
    vertexSetMeasure μ (S : Set V) = ENNReal.ofReal (∑ x ∈ S, μ x) := by
  rw [vertexSetMeasure_def, tsum_subtype (S : Set V) (fun x ↦ ENNReal.ofReal (μ x)),
    tsum_eq_sum (s := S)]
  · rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hμ x]
    exact Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem hx _
  · exact fun x hx ↦ Set.indicator_of_notMem hx _

/-- For a nonnegative vertex measure $\mu \ge 0$ and a finite subset $B \subseteq V$,
`vertexSetMeasure μ B` equals `ENNReal.ofReal` of the finite sum over `hB.toFinset`. -/
theorem vertexSetMeasure_eq_ofReal_sum_of_finite {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {B : Set V} (hB : B.Finite) :
    vertexSetMeasure μ B = ENNReal.ofReal (∑ x ∈ hB.toFinset, μ x) := by
  simpa [Set.Finite.coe_toFinset] using vertexSetMeasure_coe_finset hμ hB.toFinset

/-- Monotonicity of `vertexSetMeasure` with respect to set inclusion. -/
theorem vertexSetMeasure_mono {μ : V → ℝ} {A B : Set V} (hAB : A ⊆ B) :
    vertexSetMeasure μ A ≤ vertexSetMeasure μ B := by
  rw [vertexSetMeasure_def, vertexSetMeasure_def,
    tsum_subtype A (fun x ↦ ENNReal.ofReal (μ x)),
    tsum_subtype B (fun x ↦ ENNReal.ofReal (μ x))]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hxA : x ∈ A
  · simp [hxA, hAB hxA]
  · simp [hxA]

/-- Binary subadditivity of `vertexSetMeasure`: $\mu(A \cup B) \le \mu(A) + \mu(B)$. -/
theorem vertexSetMeasure_union_le (μ : V → ℝ) (A B : Set V) :
    vertexSetMeasure μ (A ∪ B) ≤ vertexSetMeasure μ A + vertexSetMeasure μ B := by
  rw [vertexSetMeasure_def, vertexSetMeasure_def, vertexSetMeasure_def,
    tsum_subtype (A ∪ B) (fun x ↦ ENNReal.ofReal (μ x)),
    tsum_subtype A (fun x ↦ ENNReal.ofReal (μ x)),
    tsum_subtype B (fun x ↦ ENNReal.ofReal (μ x)), ← tsum_add]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    simp [hxA, hxB, Set.indicator_of_mem, Set.indicator_of_notMem]

/-- Finite subadditivity of `vertexSetMeasure` over a `Finset`-indexed union. -/
theorem vertexSetMeasure_biUnion_finset_le {ι : Type*} (μ : V → ℝ) (I : Finset ι)
    (F : ι → Set V) :
    vertexSetMeasure μ (⋃ i ∈ I, F i) ≤ ∑ i ∈ I, vertexSetMeasure μ (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (vertexSetMeasure_union_le μ (F a) _).trans (add_le_add le_rfl ih)

/-- Single-vertex lower bound $\mu(x) \le \mu(B)$ for $x \in B$. -/
theorem ofReal_le_vertexSetMeasure_of_mem (μ : V → ℝ) {B : Set V} {x : V} (hx : x ∈ B) :
    ENNReal.ofReal (μ x) ≤ vertexSetMeasure μ B :=
  le_tsum (fun y : B ↦ ENNReal.ofReal (μ y)) ⟨x, hx⟩

/-- Every finite subset $B \subseteq V$ has finite vertex-set measure $\mu(B) < \top$. -/
theorem vertexSetMeasure_lt_top_of_finite (μ : V → ℝ) {B : Set V} (hB : B.Finite) :
    vertexSetMeasure μ B < ⊤ := by
  have : Fintype B := hB.fintype
  rw [vertexSetMeasure_def, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

end WeightedGraphHelpers

/-! ### Edge Difference Operator, Normalized Laplacian, and Integration by Parts -/

section DifferenceAndLaplacian

variable {V : Type*}

/-- The discrete edge difference operator $\nabla_{xy} f = f(y) - f(x)$. -/
@[expose] def edgeDiff (f : V → ℝ) (x y : V) : ℝ := f y - f x

lemma edgeDiff_def (f : V → ℝ) (x y : V) : edgeDiff f x y = f y - f x := rfl

@[simp, grind =] lemma edgeDiff_self (f : V → ℝ) (x : V) : edgeDiff f x x = 0 := sub_self (f x)

lemma edgeDiff_swap (f : V → ℝ) (x y : V) : edgeDiff f y x = -edgeDiff f x y :=
  (neg_sub (f y) (f x)).symm

@[simp, grind =] lemma edgeDiff_zero (x y : V) : edgeDiff (0 : V → ℝ) x y = 0 := sub_self 0

@[simp] lemma edgeDiff_const (c : ℝ) (x y : V) : edgeDiff (fun _ : V ↦ c) x y = 0 := sub_self c

lemma edgeDiff_add (f g : V → ℝ) (x y : V) :
    edgeDiff (f + g) x y = edgeDiff f x y + edgeDiff g x y := by
  simp only [edgeDiff_def, Pi.add_apply]; ring

lemma edgeDiff_sub (f g : V → ℝ) (x y : V) :
    edgeDiff (f - g) x y = edgeDiff f x y - edgeDiff g x y := by
  simp only [edgeDiff_def, Pi.sub_apply]; ring

lemma edgeDiff_smul (c : ℝ) (f : V → ℝ) (x y : V) :
    edgeDiff (c • f) x y = c * edgeDiff f x y := by
  simp only [edgeDiff_def, Pi.smul_apply, smul_eq_mul]; ring

lemma edgeDiff_neg (f : V → ℝ) (x y : V) :
    edgeDiff (-f) x y = -edgeDiff f x y := by
  simp only [edgeDiff_def, Pi.neg_apply]; ring

/-- The $\mu$-normalized graph Laplacian
$\Delta f(x) = \frac{1}{\mu(x)} \sum_{y \in V} \omega_{xy} (f(y) - f(x))$. -/
@[expose] noncomputable def muLaplacian (ω : V → V → ℝ) (μ : V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  (1 / μ x) * ∑' y, ω x y * (f y - f x)

lemma muLaplacian_def (ω : V → V → ℝ) (μ : V → ℝ) (f : V → ℝ) (x : V) :
    muLaplacian ω μ f x = (1 / μ x) * ∑' y, ω x y * (f y - f x) := rfl

lemma muLaplacian_eq_tsum_edgeDiff (ω : V → V → ℝ) (μ : V → ℝ) (f : V → ℝ) (x : V) :
    muLaplacian ω μ f x = (1 / μ x) * ∑' y, ω x y * edgeDiff f x y := rfl

/-- Relation between `muLaplacian` and `formalLaplacian`:
$\Delta f(x) = -(L_\omega f)(x) / \mu(x)$. -/
theorem muLaplacian_eq_neg_formalLaplacian_div (ω : V → V → ℝ) (μ : V → ℝ) (f : V → ℝ) (x : V) :
    muLaplacian ω μ f x = -formalLaplacian ω f x / μ x := by
  rw [muLaplacian_def, formalLaplacian_def,
    show (∑' y, ω x y * (f y - f x)) = -(∑' y, ω x y * (f x - f y)) from by
      rw [← tsum_neg]; exact tsum_congr fun _ ↦ by ring]
  ring

/-- Finite-sum representation of `muLaplacian` over any finite set $S$ containing all $y$ with
$\omega_{xy} \ne 0$. -/
theorem muLaplacian_eq_sum_of_support_subset (ω : V → V → ℝ) (μ : V → ℝ) (f : V → ℝ)
    (x : V) {S : Finset V} (hS : {y | ω x y ≠ 0} ⊆ (S : Set V)) :
    muLaplacian ω μ f x = (1 / μ x) * ∑ y ∈ S, ω x y * (f y - f x) := by
  rw [muLaplacian_def, tsum_eq_sum (s := S)]
  intro y hy
  have h0 : ω x y = 0 := by
    by_contra hne
    exact hy (hS hne)
  rw [h0, zero_mul]

/-- Edge-difference form of `muLaplacian_eq_sum_of_support_subset`. -/
theorem muLaplacian_eq_sum_edgeDiff_of_support_subset (ω : V → V → ℝ) (μ : V → ℝ) (f : V → ℝ)
    (x : V) {S : Finset V} (hS : {y | ω x y ≠ 0} ⊆ (S : Set V)) :
    muLaplacian ω μ f x = (1 / μ x) * ∑ y ∈ S, ω x y * edgeDiff f x y :=
  muLaplacian_eq_sum_of_support_subset ω μ f x hS

/-- Finite-sum representation of `muLaplacian` over `(hfin.finite x).toFinset` for a locally finite
weight. -/
theorem muLaplacian_eq_sum_toFinset {ω : V → V → ℝ} (hfin : IsLocallyFiniteWeight ω)
    (μ : V → ℝ) (f : V → ℝ) (x : V) :
    muLaplacian ω μ f x = (1 / μ x) * ∑ y ∈ (hfin.finite x).toFinset, ω x y * (f y - f x) :=
  muLaplacian_eq_sum_of_support_subset ω μ f x fun _ hy ↦ (hfin.finite x).mem_toFinset.mpr hy

/-- Edge-difference finite-sum representation of `muLaplacian` over `(hfin.finite x).toFinset`. -/
theorem muLaplacian_eq_sum_toFinset_edgeDiff {ω : V → V → ℝ} (hfin : IsLocallyFiniteWeight ω)
    (μ : V → ℝ) (f : V → ℝ) (x : V) :
    muLaplacian ω μ f x = (1 / μ x) * ∑ y ∈ (hfin.finite x).toFinset, ω x y * edgeDiff f x y :=
  muLaplacian_eq_sum_toFinset hfin μ f x

/-- Neighbor-finset representation $\Delta f(x) = \frac{1}{\mu(x)} \sum_{y \sim x} \omega_{xy}
(f(y) - f(x))$ on the support graph. -/
theorem muLaplacian_eq_sum_neighborFinset {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    [(supportGraph ω hω).LocallyFinite] (μ : V → ℝ) (f : V → ℝ) (x : V) :
    muLaplacian ω μ f x =
      (1 / μ x) * ∑ y ∈ (supportGraph ω hω).neighborFinset x, ω x y * (f y - f x) :=
  muLaplacian_eq_sum_of_support_subset ω μ f x fun y hy ↦ by
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, supportGraph_adj]
    exact lt_of_le_of_ne (hω.nonneg x y) (Ne.symm hy)

/-- Neighbor-finset edge-difference representation
$\Delta f(x) = \frac{1}{\mu(x)} \sum_{y \sim x} \omega_{xy} \nabla_{xy} f$. -/
theorem muLaplacian_eq_sum_neighborFinset_edgeDiff {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    [(supportGraph ω hω).LocallyFinite] (μ : V → ℝ) (f : V → ℝ) (x : V) :
    muLaplacian ω μ f x =
      (1 / μ x) * ∑ y ∈ (supportGraph ω hω).neighborFinset x, ω x y * edgeDiff f x y :=
  muLaplacian_eq_sum_neighborFinset hω μ f x

@[simp, grind =] lemma muLaplacian_zero (ω : V → V → ℝ) (μ : V → ℝ) (x : V) :
    muLaplacian ω μ 0 x = 0 := by
  simp [muLaplacian_def]

@[simp] lemma muLaplacian_const (ω : V → V → ℝ) (μ : V → ℝ) (c : ℝ) (x : V) :
    muLaplacian ω μ (fun _ ↦ c) x = 0 := by
  simp [muLaplacian_def]

lemma muLaplacian_add {ω : V → V → ℝ} (hfin : IsLocallyFiniteWeight ω)
    (μ : V → ℝ) (f g : V → ℝ) (x : V) :
    muLaplacian ω μ (f + g) x = muLaplacian ω μ f x + muLaplacian ω μ g x := by
  rw [muLaplacian_eq_sum_toFinset hfin, muLaplacian_eq_sum_toFinset hfin,
    muLaplacian_eq_sum_toFinset hfin, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

lemma muLaplacian_smul (ω : V → V → ℝ) (μ : V → ℝ) (c : ℝ) (f : V → ℝ) (x : V) :
    muLaplacian ω μ (c • f) x = c * muLaplacian ω μ f x := by
  rw [muLaplacian_eq_neg_formalLaplacian_div, muLaplacian_eq_neg_formalLaplacian_div,
    formalLaplacian_smul]
  ring

lemma muLaplacian_const_mul (ω : V → V → ℝ) (μ : V → ℝ) (c : ℝ) (f : V → ℝ) (x : V) :
    muLaplacian ω μ (fun y ↦ c * f y) x = c * muLaplacian ω μ f x :=
  muLaplacian_smul ω μ c f x

lemma muLaplacian_neg (ω : V → V → ℝ) (μ : V → ℝ) (f : V → ℝ) (x : V) :
    muLaplacian ω μ (-f) x = -muLaplacian ω μ f x := by
  rw [muLaplacian_eq_neg_formalLaplacian_div, muLaplacian_eq_neg_formalLaplacian_div,
    formalLaplacian_neg]
  ring

lemma muLaplacian_sub {ω : V → V → ℝ} (hfin : IsLocallyFiniteWeight ω)
    (μ : V → ℝ) (f g : V → ℝ) (x : V) :
    muLaplacian ω μ (f - g) x = muLaplacian ω μ f x - muLaplacian ω μ g x := by
  rw [sub_eq_add_neg, muLaplacian_add hfin, muLaplacian_neg, sub_eq_add_neg]

private lemma omega_mul_edgeDiff_eq_zero_outside [DecidableEq V] {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω) {f : V → ℝ}
    (hf : (Function.support f).Finite) {x y : V}
    (hx : x ∉ hf.toFinset ∪ hf.toFinset.biUnion fun z ↦ (hfin.finite z).toFinset) :
    ω x y * edgeDiff f x y = 0 := by
  have hfx : f x = 0 := by
    by_contra hne; exact hx (Finset.mem_union_left _ (hf.mem_toFinset.mpr hne))
  by_cases hfy : f y = 0
  · rw [edgeDiff_def, hfx, hfy, sub_self, mul_zero]
  · have h0 : ω y x = 0 := by
      by_contra hne
      exact hx (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨y, hf.mem_toFinset.mpr hfy, (hfin.finite y).mem_toFinset.mpr hne⟩))
    rw [hω.symm x y, h0, zero_mul]

/-- On a locally finite weighted graph, if $f$ has finite support then $\Delta f$ also has finite
support. -/
theorem finite_support_muLaplacian {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) (μ : V → ℝ) {f : V → ℝ}
    (hf : (Function.support f).Finite) :
    (Function.support (muLaplacian ω μ f)).Finite := by
  classical
  let S : Finset V := hf.toFinset ∪ hf.toFinset.biUnion fun y ↦ (hfin.finite y).toFinset
  refine S.finite_toSet.subset fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hxS
  have hz : ∀ y, ω x y * (f y - f x) = 0 := fun y ↦
    omega_mul_edgeDiff_eq_zero_outside hω hfin hf (Finset.mem_coe.not.mp hxS)
  exact hx (by simp [muLaplacian_def, hz])

/-- Summability of $x \mapsto \Delta f(x) g(x) \mu(x)$ whenever $f$ or $g$ has finite support on a
locally finite weighted graph. -/
theorem summable_muLaplacian_mul {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) (μ : V → ℝ) {f g : V → ℝ}
    (hsupp : (Function.support f).Finite ∨ (Function.support g).Finite) :
    Summable (fun x ↦ muLaplacian ω μ f x * g x * μ x) := by
  rcases hsupp with hf | hg
  · have hΔ := finite_support_muLaplacian hω hfin μ hf
    refine summable_of_ne_finset_zero (s := hΔ.toFinset) fun x hx ↦ ?_
    have h0 : muLaplacian ω μ f x = 0 := by by_contra hne; exact hx (hΔ.mem_toFinset.mpr hne)
    rw [h0, zero_mul, zero_mul]
  · refine summable_of_ne_finset_zero (s := hg.toFinset) fun x hx ↦ ?_
    have h0 : g x = 0 := by by_contra hne; exact hx (hg.mem_toFinset.mpr hne)
    rw [h0, mul_zero, zero_mul]

/-- Summability of $x \mapsto f(x) \Delta g(x) \mu(x)$ whenever $f$ or $g$ has finite support on a
locally finite weighted graph. -/
theorem summable_mul_muLaplacian {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) (μ : V → ℝ) {f g : V → ℝ}
    (hsupp : (Function.support f).Finite ∨ (Function.support g).Finite) :
    Summable (fun x ↦ f x * muLaplacian ω μ g x * μ x) :=
  (summable_muLaplacian_mul hω hfin μ hsupp.symm).congr fun _ ↦ by ring

private lemma omega_mul_edgeDiff_eq_zero_outside_prod [DecidableEq V] {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω) {f : V → ℝ}
    (hf : (Function.support f).Finite) {p : V × V}
    (hp : p ∉ (hf.toFinset ∪ hf.toFinset.biUnion fun z ↦ (hfin.finite z).toFinset) ×ˢ
        (hf.toFinset ∪ hf.toFinset.biUnion fun z ↦ (hfin.finite z).toFinset)) :
    ω p.1 p.2 * edgeDiff f p.1 p.2 = 0 := by
  let S := hf.toFinset ∪ hf.toFinset.biUnion fun z ↦ (hfin.finite z).toFinset
  by_cases hp1 : p.1 ∈ S
  · have hp2 : p.2 ∉ S := fun h2 ↦ hp (Finset.mem_product.mpr ⟨hp1, h2⟩)
    have hswap := omega_mul_edgeDiff_eq_zero_outside hω hfin hf (y := p.1) hp2
    rwa [hω.symm p.2 p.1, edgeDiff_swap, mul_neg, neg_eq_zero] at hswap
  · exact omega_mul_edgeDiff_eq_zero_outside hω hfin hf hp1

/-- Summability of $(x, y) \mapsto \omega_{xy} \nabla_{xy} f \, \nabla_{xy} g$ on $V \times V$
whenever $f$ or $g$ has finite support on a locally finite weighted graph. -/
theorem summable_omega_mul_edgeDiff {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) {f g : V → ℝ}
    (hsupp : (Function.support f).Finite ∨ (Function.support g).Finite) :
    Summable (fun p : V × V ↦ ω p.1 p.2 * edgeDiff f p.1 p.2 * edgeDiff g p.1 p.2) := by
  classical
  rcases hsupp with hf | hg
  · let S := hf.toFinset ∪ hf.toFinset.biUnion fun z ↦ (hfin.finite z).toFinset
    refine summable_of_ne_finset_zero (s := S ×ˢ S) fun p hp ↦ ?_
    rw [omega_mul_edgeDiff_eq_zero_outside_prod hω hfin hf hp, zero_mul]
  · let S := hg.toFinset ∪ hg.toFinset.biUnion fun z ↦ (hfin.finite z).toFinset
    refine summable_of_ne_finset_zero (s := S ×ˢ S) fun p hp ↦ ?_
    have hz := omega_mul_edgeDiff_eq_zero_outside_prod hω hfin hg hp
    calc ω p.1 p.2 * edgeDiff f p.1 p.2 * edgeDiff g p.1 p.2
        = ω p.1 p.2 * edgeDiff g p.1 p.2 * edgeDiff f p.1 p.2 := by ring
      _ = 0 := by rw [hz, zero_mul]

private lemma sum_omega_mul_edgeDiff_eq_neg_two_mul (S : Finset V) {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (u v : V → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff u x y * edgeDiff v x y) =
      -2 * ∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff u x y * v x := by
  have hswap : (∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff u x y * v y) =
      -(∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff u x y * v x) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hω.symm y x, edgeDiff_swap]; ring
  have hdiff : (∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff u x y * edgeDiff v x y) =
      (∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff u x y * v y) -
        ∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff u x y * v x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [edgeDiff_def v x y]; ring
  rw [hdiff, hswap]; ring

private lemma tsum_muLaplacian_mul_aux {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {f g : V → ℝ} (hf : (Function.support f).Finite) :
    (∑' x, muLaplacian ω μ f x * g x * μ x) =
      -(1 / 2 : ℝ) * ∑' p : V × V, ω p.1 p.2 * edgeDiff f p.1 p.2 * edgeDiff g p.1 p.2 ∧
    (∑' x, f x * muLaplacian ω μ g x * μ x) =
      -(1 / 2 : ℝ) * ∑' p : V × V, ω p.1 p.2 * edgeDiff f p.1 p.2 * edgeDiff g p.1 p.2 := by
  classical
  let S : Finset V := hf.toFinset ∪ hf.toFinset.biUnion fun z ↦ (hfin.finite z).toFinset
  have hprod : (∑' p : V × V, ω p.1 p.2 * edgeDiff f p.1 p.2 * edgeDiff g p.1 p.2) =
      ∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff f x y * edgeDiff g x y := by
    rw [tsum_eq_sum (s := S ×ˢ S) fun p hp ↦ by
        rw [omega_mul_edgeDiff_eq_zero_outside_prod hω hfin hf hp, zero_mul],
      Finset.sum_product]
  have h1 : (∑' x, muLaplacian ω μ f x * g x * μ x) =
      ∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff f x y * g x := by
    rw [tsum_eq_sum (s := S) fun x hx ↦ by
      have hz : ∀ y, ω x y * (f y - f x) = 0 := fun y ↦
        omega_mul_edgeDiff_eq_zero_outside hω hfin hf hx
      simp [muLaplacian_def, hz]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have htsum : (∑' y, ω x y * edgeDiff f x y) = ∑ y ∈ S, ω x y * edgeDiff f x y :=
      tsum_eq_sum fun y hy ↦ omega_mul_edgeDiff_eq_zero_outside_prod hω hfin hf (p := (x, y))
        fun hxy ↦ hy (Finset.mem_product.mp hxy).2
    have hμx : μ x ≠ 0 := (hμ x).ne'
    rw [muLaplacian_eq_tsum_edgeDiff, htsum]
    calc 1 / μ x * (∑ y ∈ S, ω x y * edgeDiff f x y) * g x * μ x
        = (∑ y ∈ S, ω x y * edgeDiff f x y) * g x := by field_simp [hμx]
      _ = ∑ y ∈ S, ω x y * edgeDiff f x y * g x := Finset.sum_mul S _ (g x)
  have h2 : (∑' x, f x * muLaplacian ω μ g x * μ x) =
      ∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff g x y * f x := by
    rw [tsum_eq_sum (s := S) fun x hx ↦ by
      have hfx : f x = 0 := by
        by_contra hne; exact hx (Finset.mem_union_left _ (hf.mem_toFinset.mpr hne))
      rw [hfx, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hfx : f x = 0
    · simp [hfx]
    · have hsub : {y | ω x y ≠ 0} ⊆ (S : Set V) := fun y hy ↦
        Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨x, hf.mem_toFinset.mpr hfx, (hfin.finite x).mem_toFinset.mpr hy⟩))
      have hμx : μ x ≠ 0 := (hμ x).ne'
      rw [muLaplacian_eq_sum_edgeDiff_of_support_subset ω μ g x hsub]
      calc f x * (1 / μ x * ∑ y ∈ S, ω x y * edgeDiff g x y) * μ x
          = (∑ y ∈ S, ω x y * edgeDiff g x y) * f x := by field_simp [hμx]
        _ = ∑ y ∈ S, ω x y * edgeDiff g x y * f x := Finset.sum_mul S _ (f x)
  have hcomm : (∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff f x y * edgeDiff g x y) =
      ∑ x ∈ S, ∑ y ∈ S, ω x y * edgeDiff g x y * edgeDiff f x y :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [h1, hprod, sum_omega_mul_edgeDiff_eq_neg_two_mul S hω f g]; ring
  · rw [h2, hprod, hcomm, sum_omega_mul_edgeDiff_eq_neg_two_mul S hω g f]; ring

/-- **Discrete integration by parts (first equality)**: on a locally finite weighted graph with
$\mu > 0$, if $f$ or $g$ has finite support then
$\sum_{x \in V} \Delta f(x) g(x) \mu(x) =
-\frac{1}{2} \sum_{x, y \in V} \omega_{xy} \nabla_{xy} f \, \nabla_{xy} g$. -/
theorem tsum_muLaplacian_mul_eq_neg_half_tsum_edgeDiff {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {f g : V → ℝ}
    (hsupp : (Function.support f).Finite ∨ (Function.support g).Finite) :
    (∑' x, muLaplacian ω μ f x * g x * μ x) =
      -(1 / 2 : ℝ) * ∑' p : V × V, ω p.1 p.2 * edgeDiff f p.1 p.2 * edgeDiff g p.1 p.2 := by
  rcases hsupp with hf | hg
  · exact (tsum_muLaplacian_mul_aux hω hfin hμ hf).1
  · have h := (tsum_muLaplacian_mul_aux hω hfin hμ (f := g) (g := f) hg).2
    calc (∑' x, muLaplacian ω μ f x * g x * μ x)
        = ∑' x, g x * muLaplacian ω μ f x * μ x := tsum_congr fun _ ↦ by ring
      _ = -(1 / 2 : ℝ) * ∑' p : V × V, ω p.1 p.2 * edgeDiff g p.1 p.2 * edgeDiff f p.1 p.2 := h
      _ = -(1 / 2 : ℝ) * ∑' p : V × V, ω p.1 p.2 * edgeDiff f p.1 p.2 * edgeDiff g p.1 p.2 := by
          congr 1; exact tsum_congr fun _ ↦ by ring

/-- **Discrete integration by parts (second equality)**: on a locally finite weighted graph with
$\mu > 0$, if $f$ or $g$ has finite support then
$-\frac{1}{2} \sum_{x, y \in V} \omega_{xy} \nabla_{xy} f \, \nabla_{xy} g =
\sum_{x \in V} f(x) \Delta g(x) \mu(x)$. -/
theorem neg_half_tsum_edgeDiff_eq_tsum_mul_muLaplacian {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {f g : V → ℝ}
    (hsupp : (Function.support f).Finite ∨ (Function.support g).Finite) :
    -(1 / 2 : ℝ) * (∑' p : V × V, ω p.1 p.2 * edgeDiff f p.1 p.2 * edgeDiff g p.1 p.2) =
      ∑' x, f x * muLaplacian ω μ g x * μ x := by
  calc -(1 / 2 : ℝ) * (∑' p : V × V, ω p.1 p.2 * edgeDiff f p.1 p.2 * edgeDiff g p.1 p.2)
      = -(1 / 2 : ℝ) * ∑' p : V × V, ω p.1 p.2 * edgeDiff g p.1 p.2 * edgeDiff f p.1 p.2 := by
          congr 1; exact tsum_congr fun _ ↦ by ring
    _ = ∑' x, muLaplacian ω μ g x * f x * μ x :=
        (tsum_muLaplacian_mul_eq_neg_half_tsum_edgeDiff hω hfin hμ hsupp.symm).symm
    _ = ∑' x, f x * muLaplacian ω μ g x * μ x := tsum_congr fun _ ↦ by ring

/-- **Discrete integration by parts (symmetry)**: on a locally finite weighted graph with
$\mu > 0$, if $f$ or $g$ has finite support then
$\sum_{x \in V} \Delta f(x) g(x) \mu(x) = \sum_{x \in V} f(x) \Delta g(x) \mu(x)$. -/
theorem tsum_muLaplacian_mul_eq_tsum_mul_muLaplacian {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {f g : V → ℝ}
    (hsupp : (Function.support f).Finite ∨ (Function.support g).Finite) :
    (∑' x, muLaplacian ω μ f x * g x * μ x) = ∑' x, f x * muLaplacian ω μ g x * μ x :=
  (tsum_muLaplacian_mul_eq_neg_half_tsum_edgeDiff hω hfin hμ hsupp).trans
    (neg_half_tsum_edgeDiff_eq_tsum_mul_muLaplacian hω hfin hμ hsupp)

/-- **Strong positivity principle for $\mu$-superharmonic functions**: on a connected, locally
finite weighted graph with $\mu > 0$, every nonnegative function $u \ge 0$ satisfying
$\Delta u \le 0$ everywhere is either identically zero or strictly positive everywhere. -/
theorem eq_zero_or_forall_pos_of_muLaplacian_nonpos {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    (hconn : (supportGraph ω hω).Connected) {μ u : V → ℝ}
    (hμ : ∀ x, 0 < μ x) (hu : ∀ x, 0 ≤ u x)
    (hΔu : ∀ x, muLaplacian ω μ u x ≤ 0) :
    (∀ x, u x = 0) ∨ (∀ x, 0 < u x) := by
  by_cases hall : ∀ x, u x = 0
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    refine Or.inr (pos_of_superharmonic_of_connected (q := 0) hω hconn (hfin.inFormalDomain u) hu
      ⟨x₀, lt_of_le_of_ne (hu x₀) hx₀.symm⟩ fun x ↦ ?_)
    rw [formalSchrodinger_zero_pot]
    have hle := hΔu x
    rw [muLaplacian_eq_neg_formalLaplacian_div] at hle
    have hmul := mul_nonpos_of_nonpos_of_nonneg hle (hμ x).le
    rw [div_mul_cancel₀ _ (hμ x).ne'] at hmul
    linarith

end DifferenceAndLaplacian

/-! ### Ground-State Transformed Vertex Measure and $H$-Laplacian -/

section TransformedLaplacian

variable {V : Type*}

/-- The ground-state transformed vertex measure $\mu_H(x) = H(x)^2 \mu(x)$. -/
@[expose] def gstMeasure (μ H : V → ℝ) (x : V) : ℝ := (H x) ^ 2 * μ x

lemma gstMeasure_def (μ H : V → ℝ) (x : V) : gstMeasure μ H x = (H x) ^ 2 * μ x := rfl

/-- If $\mu > 0$ and $H > 0$ on $V$, then the transformed vertex measure $\mu_H$ is strictly
positive on $V$. -/
theorem gstMeasure_pos {μ H : V → ℝ} (hμ : ∀ x, 0 < μ x) (hH : ∀ x, 0 < H x) (x : V) :
    0 < gstMeasure μ H x :=
  mul_pos (sq_pos_of_pos (hH x)) (hμ x)

@[simp, grind =] lemma gstMeasure_one (μ : V → ℝ) : gstMeasure μ (fun _ ↦ 1) = μ := by
  ext x; simp [gstMeasure_def]

@[simp, grind =] lemma gstMeasure_pi_one (μ : V → ℝ) : gstMeasure μ 1 = μ := by
  ext x; simp [gstMeasure_def]

@[simp, grind =] lemma gstWeight_one (ω : V → V → ℝ) : gstWeight ω (fun _ ↦ 1) = ω := by
  ext x y; simp [gstWeight_def]

@[simp, grind =] lemma gstWeight_pi_one (ω : V → V → ℝ) : gstWeight ω 1 = ω := by
  ext x y; simp [gstWeight_def]

/-- Local finiteness is preserved under the ground-state transform
$\omega^H_{xy} = \omega_{xy} H(x) H(y)$. -/
theorem isLocallyFiniteWeight_gstWeight {ω : V → V → ℝ} (hfin : IsLocallyFiniteWeight ω)
    (H : V → ℝ) : IsLocallyFiniteWeight (gstWeight ω H) := by
  rw [isLocallyFiniteWeight_iff]
  intro x
  refine (hfin.finite x).subset fun y hy h0 ↦ hy ?_
  rw [gstWeight_def, h0, zero_mul, zero_mul]

/-- On a locally finite weighted graph, for any $H \ge 0$, the transformed weight $\omega^H$
satisfies `IsGraphWeight`. -/
theorem isGraphWeight_gstWeight_of_locallyFinite {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) {H : V → ℝ} (hH : ∀ x, 0 ≤ H x) :
    IsGraphWeight (gstWeight ω H) :=
  isGraphWeight_gstWeight hω (hfin.inFormalDomain H) hH

/-- The ground-state $H$-Laplacian $\Delta_H f(x)$, defined as the normalized Laplacian of the
transformed weighted graph $(V, \omega^H, \mu_H)$. -/
@[expose] noncomputable def muHLaplacian (ω : V → V → ℝ) (μ H f : V → ℝ) (x : V) : ℝ :=
  muLaplacian (gstWeight ω H) (gstMeasure μ H) f x

lemma muHLaplacian_def (ω : V → V → ℝ) (μ H f : V → ℝ) (x : V) :
    muHLaplacian ω μ H f x = muLaplacian (gstWeight ω H) (gstMeasure μ H) f x := rfl

@[simp, grind =] lemma muHLaplacian_one (ω : V → V → ℝ) (μ f : V → ℝ) (x : V) :
    muHLaplacian ω μ (fun _ ↦ 1) f x = muLaplacian ω μ f x := by
  simp [muHLaplacian_def]

@[simp, grind =] lemma muHLaplacian_pi_one (ω : V → V → ℝ) (μ f : V → ℝ) (x : V) :
    muHLaplacian ω μ 1 f x = muLaplacian ω μ f x := by
  simp [muHLaplacian_def]

/-- Series expansion $\Delta_H f(x) = \frac{1}{H(x)^2 \mu(x)} \sum_{y \in V} \omega_{xy} H(x) H(y)
(f(y) - f(x))$. -/
theorem muHLaplacian_eq_tsum (ω : V → V → ℝ) (μ H f : V → ℝ) (x : V) :
    muHLaplacian ω μ H f x =
      (1 / ((H x) ^ 2 * μ x)) * ∑' y, ω x y * H x * H y * (f y - f x) := by
  simp only [muHLaplacian_def, muLaplacian_def, gstMeasure_def, gstWeight_def]

/-- Finite-sum representation of $\Delta_H f(x)$ over any finite set $S$ containing all $y$ with
$\omega_{xy} \ne 0$. -/
theorem muHLaplacian_eq_sum_of_support_subset (ω : V → V → ℝ) (μ H f : V → ℝ) (x : V)
    {S : Finset V} (hS : {y | ω x y ≠ 0} ⊆ (S : Set V)) :
    muHLaplacian ω μ H f x =
      (1 / ((H x) ^ 2 * μ x)) * ∑ y ∈ S, ω x y * H x * H y * (f y - f x) := by
  rw [muHLaplacian_def, muLaplacian_eq_sum_of_support_subset _ _ f x
    (fun y hy ↦ hS fun h0 ↦ hy (by rw [gstWeight_def, h0, zero_mul, zero_mul])), gstMeasure_def]
  simp only [gstWeight_def]

/-- Finite-sum representation of $\Delta_H f(x)$ over `(hfin.finite x).toFinset`. -/
theorem muHLaplacian_eq_sum_toFinset {ω : V → V → ℝ} (hfin : IsLocallyFiniteWeight ω)
    (μ H f : V → ℝ) (x : V) :
    muHLaplacian ω μ H f x =
      (1 / ((H x) ^ 2 * μ x)) *
        ∑ y ∈ (hfin.finite x).toFinset, ω x y * H x * H y * (f y - f x) :=
  muHLaplacian_eq_sum_of_support_subset ω μ H f x fun _ hy ↦ (hfin.finite x).mem_toFinset.mpr hy

/-- Neighbor-finset representation $\Delta_H f(x) = \frac{1}{H(x)^2 \mu(x)} \sum_{y \sim x}
\omega_{xy} H(x) H(y) (f(y) - f(x))$ on the support graph of $\omega$. -/
theorem muHLaplacian_eq_sum_neighborFinset {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    [(supportGraph ω hω).LocallyFinite] (μ H f : V → ℝ) (x : V) :
    muHLaplacian ω μ H f x =
      (1 / ((H x) ^ 2 * μ x)) *
        ∑ y ∈ (supportGraph ω hω).neighborFinset x, ω x y * H x * H y * (f y - f x) :=
  muHLaplacian_eq_sum_of_support_subset ω μ H f x fun y hy ↦ by
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, supportGraph_adj]
    exact lt_of_le_of_ne (hω.nonneg x y) (Ne.symm hy)

@[simp, grind =] lemma muHLaplacian_zero (ω : V → V → ℝ) (μ H : V → ℝ) (x : V) :
    muHLaplacian ω μ H 0 x = 0 :=
  muLaplacian_zero _ _ x

@[simp] lemma muHLaplacian_const (ω : V → V → ℝ) (μ H : V → ℝ) (c : ℝ) (x : V) :
    muHLaplacian ω μ H (fun _ ↦ c) x = 0 :=
  muLaplacian_const _ _ c x

lemma muHLaplacian_add {ω : V → V → ℝ} (hfin : IsLocallyFiniteWeight ω)
    (μ H f g : V → ℝ) (x : V) :
    muHLaplacian ω μ H (f + g) x = muHLaplacian ω μ H f x + muHLaplacian ω μ H g x :=
  muLaplacian_add (isLocallyFiniteWeight_gstWeight hfin H) _ f g x

lemma muHLaplacian_smul (ω : V → V → ℝ) (μ H : V → ℝ) (c : ℝ) (f : V → ℝ) (x : V) :
    muHLaplacian ω μ H (c • f) x = c * muHLaplacian ω μ H f x :=
  muLaplacian_smul _ _ c f x

lemma muHLaplacian_const_mul (ω : V → V → ℝ) (μ H : V → ℝ) (c : ℝ) (f : V → ℝ) (x : V) :
    muHLaplacian ω μ H (fun y ↦ c * f y) x = c * muHLaplacian ω μ H f x :=
  muLaplacian_const_mul _ _ c f x

lemma muHLaplacian_neg (ω : V → V → ℝ) (μ H f : V → ℝ) (x : V) :
    muHLaplacian ω μ H (-f) x = -muHLaplacian ω μ H f x :=
  muLaplacian_neg _ _ f x

lemma muHLaplacian_sub {ω : V → V → ℝ} (hfin : IsLocallyFiniteWeight ω)
    (μ H f g : V → ℝ) (x : V) :
    muHLaplacian ω μ H (f - g) x = muHLaplacian ω μ H f x - muHLaplacian ω μ H g x :=
  muLaplacian_sub (isLocallyFiniteWeight_gstWeight hfin H) _ f g x

/-- On a locally finite weighted graph, for any $H \ge 0$, if $f$ has finite support then
$\Delta_H f$ also has finite support. -/
theorem finite_support_muHLaplacian {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) (μ : V → ℝ) {H : V → ℝ} (hH : ∀ x, 0 ≤ H x)
    {f : V → ℝ} (hf : (Function.support f).Finite) :
    (Function.support (muHLaplacian ω μ H f)).Finite :=
  finite_support_muLaplacian (isGraphWeight_gstWeight_of_locallyFinite hω hfin hH)
    (isLocallyFiniteWeight_gstWeight hfin H) (gstMeasure μ H) hf

/-- For $H > 0$ on a locally finite weighted graph, the transformed weight $\omega^H$ has the
exact same combinatorial support graph as $\omega$. -/
theorem supportGraph_gstWeight_of_locallyFinite {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) {H : V → ℝ} (hH : ∀ x, 0 < H x) :
    supportGraph (gstWeight ω H)
      (isGraphWeight_gstWeight_of_locallyFinite hω hfin fun x ↦ (hH x).le) =
      supportGraph ω hω :=
  supportGraph_gstWeight hω (hfin.inFormalDomain H) hH

/-- Connectedness of the support graph is preserved under the ground-state transform when
$H > 0$. -/
theorem connected_supportGraph_gstWeight {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) (hconn : (supportGraph ω hω).Connected)
    {H : V → ℝ} (hH : ∀ x, 0 < H x) :
    (supportGraph (gstWeight ω H)
      (isGraphWeight_gstWeight_of_locallyFinite hω hfin fun x ↦ (hH x).le)).Connected := by
  rwa [supportGraph_gstWeight_of_locallyFinite hω hfin hH]

/-- **Strong positivity principle for the $H$-Laplacian**: on a connected, locally finite weighted
graph with $\mu > 0$ and $H > 0$, every nonnegative function $z \ge 0$ satisfying $\Delta_H z \le 0$
everywhere is either identically zero or strictly positive everywhere. -/
theorem eq_zero_or_forall_pos_of_muHLaplacian_nonpos {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    (hconn : (supportGraph ω hω).Connected) {μ H z : V → ℝ}
    (hμ : ∀ x, 0 < μ x) (hH : ∀ x, 0 < H x)
    (hz : ∀ x, 0 ≤ z x) (hΔz : ∀ x, muHLaplacian ω μ H z x ≤ 0) :
    (∀ x, z x = 0) ∨ (∀ x, 0 < z x) :=
  eq_zero_or_forall_pos_of_muLaplacian_nonpos
    (isGraphWeight_gstWeight_of_locallyFinite hω hfin fun x ↦ (hH x).le)
    (isLocallyFiniteWeight_gstWeight hfin H)
    (connected_supportGraph_gstWeight hω hfin hconn hH)
    (gstMeasure_pos hμ hH) hz hΔz

/-- Pointwise quotient identity for the $H$-Laplacian:
$\Delta_H(u / H)(x) = \frac{\Delta u(x)}{H(x)} - \frac{u(x) \Delta H(x)}{H(x)^2}$. -/
theorem muHLaplacian_div {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) {μ H : V → ℝ}
    (hμ : ∀ x, 0 < μ x) (hH : ∀ x, 0 < H x) (u : V → ℝ) (x : V) :
    muHLaplacian ω μ H (fun y ↦ u y / H y) x =
      muLaplacian ω μ u x / H x - u x * muLaplacian ω μ H x / (H x) ^ 2 := by
  have hgst := formalSchrodinger_gstWeight (q := 0) hω (hfin.inFormalDomain H) hH
    (hfin.inFormalDomain u) x
  rw [formalSchrodinger_def, gstPotential_def, formalSchrodinger_zero_pot,
    formalSchrodinger_zero_pot] at hgst
  have hμx : μ x ≠ 0 := (hμ x).ne'
  have hHx : H x ≠ 0 := (hH x).ne'
  have hL : formalLaplacian (gstWeight ω H) (fun y ↦ u y / H y) x =
      H x * formalLaplacian ω u x - u x * formalLaplacian ω H x := by
    have hcancel : H x * formalLaplacian ω H x * (u x / H x) = u x * formalLaplacian ω H x := by
      field_simp [hHx]
    linarith
  rw [muHLaplacian_def, muLaplacian_eq_neg_formalLaplacian_div, gstMeasure_def, hL,
    muLaplacian_eq_neg_formalLaplacian_div, muLaplacian_eq_neg_formalLaplacian_div]
  field_simp [hμx, hHx]
  ring

end TransformedLaplacian

/-! ### Concrete Half-Line Graph Benchmarks -/

section Benchmarks

/-- Concrete benchmark on the infinite half-line graph `SimpleGraph.natRayGraph`: under unit edge
and vertex weights, the linear coordinate function $n \mapsto n$ has normalized Laplacian equal to
$1$ at the boundary vertex $0$. -/
theorem muLaplacian_natRayGraph_zero :
    muLaplacian (simpleGraphWeight SimpleGraph.natRayGraph) (fun _ ↦ 1)
      (fun n : ℕ ↦ (n : ℝ)) 0 = 1 := by
  rw [muLaplacian_eq_neg_formalLaplacian_div, formalLaplacian_simpleGraphWeight_eq,
    SimpleGraph.natRayGraph_neighborFinset_zero]
  norm_num

/-- Concrete benchmark on the infinite half-line graph `SimpleGraph.natRayGraph`: under unit edge
and vertex weights, the linear coordinate function $k \mapsto k$ is harmonic ($\Delta f = 0$) at
every interior vertex $n + 1$. -/
theorem muLaplacian_natRayGraph_succ (n : ℕ) :
    muLaplacian (simpleGraphWeight SimpleGraph.natRayGraph) (fun _ ↦ 1)
      (fun k : ℕ ↦ (k : ℝ)) (n + 1) = 0 := by
  rw [muLaplacian_eq_neg_formalLaplacian_div, formalLaplacian_simpleGraphWeight_eq,
    SimpleGraph.natRayGraph_neighborFinset_succ, Finset.sum_pair (by omega)]
  push_cast
  ring

end Benchmarks

end WeightedGraph
