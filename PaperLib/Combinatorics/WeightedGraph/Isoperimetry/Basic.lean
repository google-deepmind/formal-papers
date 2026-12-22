/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.HardyRellich

/-!
# Weighted Graph Boundary Measures, Mean Laplacians, and Green's Formulas

This module develops the normalized (mean) discrete calculus, vertex and edge-boundary measures,
and divergence and integration-by-parts Green's formulas on locally summable weighted graphs
$(X, b)$.

## Main declarations

- **Difference gradient and mean Laplacian**: `WeightedGraph.IsGraphWeight.smul`,
  `WeightedGraph.supportGraph_smul_weight`, `WeightedGraph.weightedDegree_smul_weight`,
  `WeightedGraph.weightedDegree_eq_sum_of_locallyFinite`,
  `WeightedGraph.weightedDegree_simpleGraphWeight`, `WeightedGraph.edgeGrad`,
  `WeightedGraph.meanLaplacian`, `WeightedGraph.meanLaplacian_eq_neg_inv_mul_formalLaplacian`,
  `WeightedGraph.meanLaplacian_mul_weightedDegree`, `WeightedGraph.meanLaplacian_smul_weight`,
  `WeightedGraph.meanLaplacian_eq_sum_of_locallyFinite`,
  `WeightedGraph.meanLaplacian_simpleGraphWeight`.
- **Vertex measure $\mu(\Omega)$ and edge boundary measure $\sigma(\partial\Omega)$**:
  `WeightedGraph.vertexMeasure`, `WeightedGraph.vertexMeasure_pos_of_nonempty`,
  `WeightedGraph.vertexMeasure_simpleGraphWeight`,
  `WeightedGraph.vertexMeasure_simpleGraphWeight_of_finite`,
  `WeightedGraph.edgeBoundaryMeasure`, `WeightedGraph.edgeBoundaryMeasure_singleton`,
  `WeightedGraph.edgeBoundaryMeasure_compl`,
  `WeightedGraph.edgeBoundaryMeasure_eq_sum_of_locallyFinite`,
  `WeightedGraph.edgeBoundaryMeasure_simpleGraphWeight_fintype`,
  `WeightedGraph.edgeBoundaryMeasure_simpleGraphWeight`.
- **Green's formulas**: `WeightedGraph.sum_meanLaplacian_mul_weightedDegree`,
  `WeightedGraph.sum_meanLaplacian_mul_weightedDegree_of_locallyFinite`,
  `WeightedGraph.sum_meanLaplacian_mul_finsupp_eq_neg_half`,
  `WeightedGraph.sum_meanLaplacian_mul_finsupp_eq_neg_half_of_locallyFinite`.

## References

* Stefano Nardulli, Francesco G. Russo, *Two bounds on the noncommuting graph*, arXiv:1502.01287
  (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace WeightedGraph

/-! ### Weight Scaling, Difference Gradient, and Normalized (Mean) Laplacian -/

section DiscreteCalculus

variable {X : Type*}

/-- Nonnegative scalar multiples of a locally summable graph weight remain graph weights. -/
theorem IsGraphWeight.smul {b : X → X → ℝ} (hb : IsGraphWeight b) {c : ℝ} (hc : 0 ≤ c) :
    IsGraphWeight (fun x y ↦ c * b x y) :=
  ⟨fun x y ↦ mul_nonneg hc (hb.nonneg x y),
   fun x y ↦ by dsimp only; rw [hb.symm],
   fun x ↦ by dsimp only; rw [hb.diag, mul_zero],
   fun x ↦ (hb.summable x).mul_left c⟩

/-- Rescaling a graph weight by a strictly positive constant preserves its combinatorial support
graph. -/
theorem supportGraph_smul_weight {b : X → X → ℝ} (hb : IsGraphWeight b) {c : ℝ} (hc : 0 < c) :
    supportGraph (fun x y ↦ c * b x y) (hb.smul hc.le) = supportGraph b hb := by
  ext x y
  rw [supportGraph_adj, supportGraph_adj]
  exact mul_pos_iff_of_pos_left hc

/-- Scaling a graph weight by $c \in \mathbb{R}$ scales every weighted vertex degree by $c$. -/
lemma weightedDegree_smul_weight (c : ℝ) (b : X → X → ℝ) (x : X) :
    weightedDegree (fun u v ↦ c * b u v) x = c * weightedDegree b x := by
  rw [weightedDegree_def, weightedDegree_def, tsum_mul_left]

/-- On a locally finite graph weight, `weightedDegree` reduces to a finite sum over the support
neighborhood of $x$. -/
theorem weightedDegree_eq_sum_of_locallyFinite {b : X → X → ℝ} (hfin : IsLocallyFiniteWeight b)
    (x : X) :
    weightedDegree b x = ∑ y ∈ (hfin.finite x).toFinset, b x y := by
  rw [weightedDegree_def]
  refine tsum_eq_sum fun y hy ↦ ?_
  by_contra hne
  exact hy ((hfin.finite x).mem_toFinset.mpr hne)

/-- For the $\{0, 1\}$-weight of a locally finite simple graph $G$, `weightedDegree` coincides
with the combinatorial vertex degree `G.degree`. -/
theorem weightedDegree_simpleGraphWeight (G : SimpleGraph X) [G.LocallyFinite] (x : X) :
    weightedDegree (simpleGraphWeight G) x = (G.degree x : ℝ) := by
  rw [weightedDegree_def, tsum_eq_sum (s := G.neighborFinset x)]
  · rw [Finset.sum_congr rfl fun y hy ↦
      simpleGraphWeight_of_adj ((G.mem_neighborFinset x y).mp hy)]
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  · intro y hy
    exact simpleGraphWeight_of_not_adj fun h ↦ hy ((G.mem_neighborFinset x y).mpr h)

/-- The discrete difference gradient $(\nabla_{x y} f) = f(y) - f(x)$ along an ordered vertex pair
$(x, y) \in X \times X$. -/
def edgeGrad (f : X → ℝ) (x y : X) : ℝ := f y - f x

lemma edgeGrad_def (f : X → ℝ) : edgeGrad f = fun x y ↦ f y - f x := rfl

@[simp, grind =] lemma edgeGrad_apply (f : X → ℝ) (x y : X) : edgeGrad f x y = f y - f x := rfl

lemma edgeGrad_self (f : X → ℝ) (x : X) : edgeGrad f x x = 0 := sub_self (f x)

lemma edgeGrad_swap (f : X → ℝ) (x y : X) : edgeGrad f y x = -edgeGrad f x y := by
  simp only [edgeGrad_apply]; ring

lemma edgeGrad_const (c : ℝ) (x y : X) : edgeGrad (fun _ ↦ c) x y = 0 := sub_self c

lemma edgeGrad_add (f g : X → ℝ) (x y : X) :
    edgeGrad (f + g) x y = edgeGrad f x y + edgeGrad g x y := by
  simp only [edgeGrad_apply, Pi.add_apply]; ring

lemma edgeGrad_smul (c : ℝ) (f : X → ℝ) (x y : X) :
    edgeGrad (c • f) x y = c * edgeGrad f x y := by
  simp only [edgeGrad_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Reverse triangle inequality for the discrete difference gradient: taking the pointwise absolute
value contracts $|\nabla_{x y} f|$. -/
lemma abs_edgeGrad_abs_le (f : X → ℝ) (x y : X) :
    |edgeGrad (fun z ↦ |f z|) x y| ≤ |edgeGrad f x y| :=
  abs_abs_sub_abs_le (f y) (f x)

/-- The normalized (mean) Laplacian
$(\Delta f)(x) = \deg_b(x)^{-1} \sum_{y \in X} (f(y) - f(x)) b(x, y)$ at $x \in X$ (evaluating to
$0$ when $\deg_b(x) = 0$). -/
noncomputable def meanLaplacian (b : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (weightedDegree b x)⁻¹ * ∑' y, edgeGrad f x y * b x y

lemma meanLaplacian_def (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    meanLaplacian b f x = (weightedDegree b x)⁻¹ * ∑' y, edgeGrad f x y * b x y := rfl

/-- Relationship between the normalized mean Laplacian $\Delta f$ and the unnormalized positive
formal Laplacian $L_b f$: $(\Delta f)(x) = -\deg_b(x)^{-1} (L_b f)(x)$. -/
theorem meanLaplacian_eq_neg_inv_mul_formalLaplacian (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    meanLaplacian b f x = -(weightedDegree b x)⁻¹ * formalLaplacian b f x := by
  rw [meanLaplacian_def, formalLaplacian_def, neg_mul, ← mul_neg, ← tsum_neg]
  exact congrArg _ (tsum_congr fun y ↦ by rw [edgeGrad_apply]; ring)

/-- Multiplying $(\Delta f)(x)$ by a nonzero weighted degree $\deg_b(x) \ne 0$ recovers the
unnormalized outward difference sum $\sum_{y \in X} (f(y) - f(x)) b(x, y)$. -/
theorem meanLaplacian_mul_weightedDegree {b : X → X → ℝ} (f : X → ℝ) {x : X}
    (hdeg : weightedDegree b x ≠ 0) :
    meanLaplacian b f x * weightedDegree b x = ∑' y, (f y - f x) * b x y := by
  rw [meanLaplacian_def, mul_comm, ← mul_assoc, mul_inv_cancel₀ hdeg, one_mul]
  exact tsum_congr fun y ↦ by rw [edgeGrad_apply]

@[simp, grind =] lemma meanLaplacian_zero (b : X → X → ℝ) (x : X) : meanLaplacian b 0 x = 0 := by
  simp [meanLaplacian_def]

@[simp] lemma meanLaplacian_const (b : X → X → ℝ) (c : ℝ) (x : X) :
    meanLaplacian b (fun _ ↦ c) x = 0 := by simp [meanLaplacian_def]

/-- Additivity of `meanLaplacian` on the formal domain $F(X)$. -/
theorem meanLaplacian_add {b : X → X → ℝ} (hb : IsGraphWeight b) {f g : X → ℝ}
    (hf : InFormalDomain b f) (hg : InFormalDomain b g) (x : X) :
    meanLaplacian b (f + g) x = meanLaplacian b f x + meanLaplacian b g x := by
  rw [meanLaplacian_eq_neg_inv_mul_formalLaplacian, meanLaplacian_eq_neg_inv_mul_formalLaplacian,
    meanLaplacian_eq_neg_inv_mul_formalLaplacian, formalLaplacian_add hb hf hg]
  ring

lemma meanLaplacian_smul (b : X → X → ℝ) (c : ℝ) (f : X → ℝ) (x : X) :
    meanLaplacian b (c • f) x = c * meanLaplacian b f x := by
  rw [meanLaplacian_eq_neg_inv_mul_formalLaplacian, meanLaplacian_eq_neg_inv_mul_formalLaplacian,
    formalLaplacian_smul]
  ring

lemma meanLaplacian_neg (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    meanLaplacian b (-f) x = -meanLaplacian b f x := by
  rw [meanLaplacian_eq_neg_inv_mul_formalLaplacian, meanLaplacian_eq_neg_inv_mul_formalLaplacian,
    formalLaplacian_neg]
  ring

lemma meanLaplacian_sub {b : X → X → ℝ} (hb : IsGraphWeight b) {f g : X → ℝ}
    (hf : InFormalDomain b f) (hg : InFormalDomain b g) (x : X) :
    meanLaplacian b (f - g) x = meanLaplacian b f x - meanLaplacian b g x := by
  rw [meanLaplacian_eq_neg_inv_mul_formalLaplacian, meanLaplacian_eq_neg_inv_mul_formalLaplacian,
    meanLaplacian_eq_neg_inv_mul_formalLaplacian, formalLaplacian_sub hb hf hg]
  ring

/-- Scale invariance of `meanLaplacian` under multiplying the graph weight by $c > 0$. -/
theorem meanLaplacian_smul_weight {b : X → X → ℝ} {c : ℝ} (hc : 0 < c) (f : X → ℝ) (x : X) :
    meanLaplacian (fun u v ↦ c * b u v) f x = meanLaplacian b f x := by
  rw [meanLaplacian_def, meanLaplacian_def, weightedDegree_smul_weight, mul_inv,
    show (∑' y, edgeGrad f x y * (c * b x y)) = c * ∑' y, edgeGrad f x y * b x y from by
      rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring]
  have hc0 : c ≠ 0 := hc.ne'
  by_cases hd : weightedDegree b x = 0
  · simp [hd]
  · field_simp [hc0, hd]

/-- Finite-sum representation of `meanLaplacian` for a locally finite graph weight. -/
theorem meanLaplacian_eq_sum_of_locallyFinite {b : X → X → ℝ} (hfin : IsLocallyFiniteWeight b)
    (f : X → ℝ) (x : X) :
    meanLaplacian b f x =
      (weightedDegree b x)⁻¹ * ∑ y ∈ (hfin.finite x).toFinset, (f y - f x) * b x y := by
  rw [meanLaplacian_def]
  congr 1
  rw [tsum_eq_sum (s := (hfin.finite x).toFinset)]
  · exact Finset.sum_congr rfl fun y _ ↦ by rw [edgeGrad_apply]
  · intro y hy
    have hb0 : b x y = 0 := by
      by_contra hne
      exact hy ((hfin.finite x).mem_toFinset.mpr hne)
    rw [hb0, mul_zero]

/-- On the canonical $\{0, 1\}$-weight of a locally finite simple graph $G$, `meanLaplacian`
coincides with $(\deg_G x)^{-1} \sum_{y \sim x} (f(y) - f(x))$. -/
theorem meanLaplacian_simpleGraphWeight (G : SimpleGraph X) [G.LocallyFinite]
    (f : X → ℝ) (x : X) :
    meanLaplacian (simpleGraphWeight G) f x =
      (G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, (f y - f x) := by
  rw [meanLaplacian_eq_neg_inv_mul_formalLaplacian, weightedDegree_simpleGraphWeight,
    formalLaplacian_simpleGraphWeight_eq, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end DiscreteCalculus

/-! ### Vertex Measure $\mu(\Omega)$ and Edge Boundary Measure $\sigma(\partial\Omega)$ -/

section BoundaryMeasures

variable {X : Type*}

/-- The weighted vertex measure $\mu(\Omega) = \sum_{x \in \Omega} \deg_b(x)$ of a finite subset
$\Omega \subseteq X$. -/
noncomputable def vertexMeasure (b : X → X → ℝ) (Ω : Finset X) : ℝ :=
  ∑ x ∈ Ω, weightedDegree b x

lemma vertexMeasure_def (b : X → X → ℝ) (Ω : Finset X) :
    vertexMeasure b Ω = ∑ x ∈ Ω, weightedDegree b x := rfl

@[simp, grind =] lemma vertexMeasure_empty (b : X → X → ℝ) : vertexMeasure b ∅ = 0 := by
  simp [vertexMeasure_def]

@[simp, grind =] lemma vertexMeasure_singleton (b : X → X → ℝ) (x : X) :
    vertexMeasure b {x} = weightedDegree b x := by simp [vertexMeasure_def]

lemma vertexMeasure_insert [DecidableEq X] (b : X → X → ℝ) {x : X} {Ω : Finset X} (hx : x ∉ Ω) :
    vertexMeasure b (insert x Ω) = weightedDegree b x + vertexMeasure b Ω := by
  rw [vertexMeasure_def, vertexMeasure_def, Finset.sum_insert hx]

lemma vertexMeasure_union_disjoint [DecidableEq X] (b : X → X → ℝ) {Ω₁ Ω₂ : Finset X}
    (h : Disjoint Ω₁ Ω₂) :
    vertexMeasure b (Ω₁ ∪ Ω₂) = vertexMeasure b Ω₁ + vertexMeasure b Ω₂ := by
  rw [vertexMeasure_def, vertexMeasure_def, vertexMeasure_def, Finset.sum_union h]

lemma vertexMeasure_sdiff [DecidableEq X] (b : X → X → ℝ) {Ω₁ Ω₂ : Finset X} (h : Ω₁ ⊆ Ω₂) :
    vertexMeasure b (Ω₂ \ Ω₁) = vertexMeasure b Ω₂ - vertexMeasure b Ω₁ := by
  rw [vertexMeasure_def, vertexMeasure_def, vertexMeasure_def, Finset.sum_sdiff_eq_sub h]

lemma vertexMeasure_mono {b : X → X → ℝ} (hb : IsGraphWeight b) {Ω₁ Ω₂ : Finset X}
    (h : Ω₁ ⊆ Ω₂) : vertexMeasure b Ω₁ ≤ vertexMeasure b Ω₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ weightedDegree_nonneg hb x

lemma vertexMeasure_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) (Ω : Finset X) :
    0 ≤ vertexMeasure b Ω :=
  Finset.sum_nonneg fun x _ ↦ weightedDegree_nonneg hb x

private lemma weightedDegree_pos_of_supportGraph_connected {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) [Nontrivial X] (x : X) :
    0 < weightedDegree b x := by
  obtain ⟨z, hxz⟩ := exists_ne x
  obtain ⟨p⟩ := hconn x z
  cases p with
  | nil => exact (hxz rfl).elim
  | @cons _ y _ hadj _ =>
    have hpos : 0 < b x y := (supportGraph_adj b hb x y).mp hadj
    rw [weightedDegree_def]
    exact lt_of_lt_of_le hpos ((hb.summable x).le_tsum y fun w _ ↦ hb.nonneg x w)

/-- On a connected nontrivial weighted graph, every nonempty finite vertex set has strictly
positive vertex measure. -/
theorem vertexMeasure_pos_of_nonempty [Nontrivial X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {Ω : Finset X} (hΩ : Ω.Nonempty) :
    0 < vertexMeasure b Ω := by
  rw [vertexMeasure_def]
  exact Finset.sum_pos (fun x _ ↦ weightedDegree_pos_of_supportGraph_connected hb hconn x) hΩ

lemma vertexMeasure_smul_weight (c : ℝ) (b : X → X → ℝ) (Ω : Finset X) :
    vertexMeasure (fun x y ↦ c * b x y) Ω = c * vertexMeasure b Ω := by
  rw [vertexMeasure_def, vertexMeasure_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ weightedDegree_smul_weight c b x

/-- On a locally finite simple graph $G$, `vertexMeasure (simpleGraphWeight G) Ω` equals the sum of
combinatorial degrees $\sum_{x \in \Omega} \deg_G(x)$. -/
theorem vertexMeasure_simpleGraphWeight (G : SimpleGraph X) [G.LocallyFinite] (Ω : Finset X) :
    vertexMeasure (simpleGraphWeight G) Ω = ∑ x ∈ Ω, (G.degree x : ℝ) := by
  rw [vertexMeasure_def]
  exact Finset.sum_congr rfl fun x _ ↦ weightedDegree_simpleGraphWeight G x

/-- On a finite vertex type $X$ (without requiring a `[G.LocallyFinite]` instance),
`vertexMeasure (simpleGraphWeight G) Ω` equals $\sum_{x \in \Omega} |N_G(x)|$. -/
theorem vertexMeasure_simpleGraphWeight_of_finite [Finite X] (G : SimpleGraph X) (Ω : Finset X) :
    vertexMeasure (simpleGraphWeight G) Ω = ∑ x ∈ Ω, ((G.neighborSet x).ncard : ℝ) := by
  rw [vertexMeasure_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hf_nb : (G.neighborSet x).Finite := (G.neighborSet x).toFinite
  let s : Finset X := hf_nb.toFinset
  rw [weightedDegree_def, tsum_eq_sum (s := s)]
  · have h1 : ∑ y ∈ s, simpleGraphWeight G x y = (s.card : ℝ) := by
      rw [Finset.sum_congr rfl fun y hy ↦ simpleGraphWeight_of_adj (hf_nb.mem_toFinset.mp hy)]
      simp [s]
    rw [h1, Set.ncard_eq_toFinset_card (G.neighborSet x) hf_nb]
  · intro y hy
    exact simpleGraphWeight_of_not_adj fun h ↦ hy (hf_nb.mem_toFinset.mpr h)

/-- The weighted edge boundary measure
$\sigma(\partial\Omega) = \sum_{x \in \Omega} \sum_{y \notin \Omega} b(x, y)$ of a finite vertex
subset $\Omega \subseteq X$. -/
noncomputable def edgeBoundaryMeasure (b : X → X → ℝ) (Ω : Finset X) : ℝ := by
  classical exact ∑ x ∈ Ω, ∑' y, if y ∈ Ω then 0 else b x y

lemma edgeBoundaryMeasure_def (b : X → X → ℝ) (Ω : Finset X) :
    edgeBoundaryMeasure b Ω = by classical exact ∑ x ∈ Ω, ∑' y, if y ∈ Ω then 0 else b x y := rfl

lemma edgeBoundaryMeasure_eq_sum [DecidableEq X] (b : X → X → ℝ) (Ω : Finset X) :
    edgeBoundaryMeasure b Ω = ∑ x ∈ Ω, ∑' y, if y ∈ Ω then 0 else b x y := by
  classical
  rw [edgeBoundaryMeasure_def]
  refine Finset.sum_congr rfl fun x _ ↦ tsum_congr fun y ↦ ?_
  split_ifs <;> rfl

@[simp, grind =] lemma edgeBoundaryMeasure_empty (b : X → X → ℝ) :
    edgeBoundaryMeasure b ∅ = 0 := by classical simp [edgeBoundaryMeasure_eq_sum]

lemma edgeBoundaryMeasure_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) (Ω : Finset X) :
    0 ≤ edgeBoundaryMeasure b Ω := by
  classical
  rw [edgeBoundaryMeasure_eq_sum]
  exact Finset.sum_nonneg fun x _ ↦ tsum_nonneg fun y ↦ by
    split_ifs <;> [exact le_rfl; exact hb.nonneg x y]

/-- The edge boundary measure of a singleton $\{x\}$ equals the weighted degree $\deg_b(x)$. -/
theorem edgeBoundaryMeasure_singleton {b : X → X → ℝ} (hb : IsGraphWeight b) (x : X) :
    edgeBoundaryMeasure b {x} = weightedDegree b x := by
  classical
  rw [edgeBoundaryMeasure_eq_sum, Finset.sum_singleton, weightedDegree_def]
  refine tsum_congr fun y ↦ ?_
  by_cases hy : y = x
  · subst hy; simp [hb.diag]
  · simp [hy]

@[simp] lemma edgeBoundaryMeasure_univ [Fintype X] (b : X → X → ℝ) :
    edgeBoundaryMeasure b Finset.univ = 0 := by classical simp [edgeBoundaryMeasure_eq_sum]

/-- Symmetry of the edge boundary measure under complementation on a finite vertex set:
$\sigma(\partial \Omega^c) = \sigma(\partial \Omega)$. -/
theorem edgeBoundaryMeasure_compl [Fintype X] [DecidableEq X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (Ω : Finset X) :
    edgeBoundaryMeasure b Ωᶜ = edgeBoundaryMeasure b Ω := by
  have hsum : ∀ S : Finset X,
      edgeBoundaryMeasure b S = ∑ x ∈ S, ∑ y ∈ Sᶜ, b x y := fun S ↦ by
    rw [edgeBoundaryMeasure_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tsum_fintype, ← Finset.sum_subset (Finset.subset_univ Sᶜ)]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [Finset.mem_compl.mp hy]
    · intro y _ hy
      simp [Finset.notMem_compl.mp hy]
  rw [hsum Ωᶜ, compl_compl, hsum Ω, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hb.symm y x

lemma edgeBoundaryMeasure_smul_weight (c : ℝ) (b : X → X → ℝ) (Ω : Finset X) :
    edgeBoundaryMeasure (fun x y ↦ c * b x y) Ω = c * edgeBoundaryMeasure b Ω := by
  classical
  rw [edgeBoundaryMeasure_eq_sum, edgeBoundaryMeasure_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  split_ifs <;> ring

/-- Finite-sum formula for `edgeBoundaryMeasure` on a locally finite graph weight. -/
theorem edgeBoundaryMeasure_eq_sum_of_locallyFinite [DecidableEq X] {b : X → X → ℝ}
    (hfin : IsLocallyFiniteWeight b) (Ω : Finset X) :
    edgeBoundaryMeasure b Ω =
      ∑ x ∈ Ω, ∑ y ∈ (hfin.finite x).toFinset.filter (· ∉ Ω), b x y := by
  rw [edgeBoundaryMeasure_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tsum_eq_sum (s := (hfin.finite x).toFinset), Finset.sum_filter]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  · intro y hy
    have hb0 : b x y = 0 := by
      by_contra hne
      exact hy ((hfin.finite x).mem_toFinset.mpr hne)
    simp [hb0]

/-- On a finite simple graph $G$, `edgeBoundaryMeasure (simpleGraphWeight G) Ω` counts the ordered
boundary edges in $\Omega \times \Omega^c$. -/
theorem edgeBoundaryMeasure_simpleGraphWeight_fintype [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (Ω : Finset X) :
    edgeBoundaryMeasure (simpleGraphWeight G) Ω =
      (((Ω ×ˢ Ωᶜ).filter fun p ↦ G.Adj p.1 p.2).card : ℝ) := by
  rw [edgeBoundaryMeasure_eq_sum, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tsum_fintype, ← Finset.sum_subset (Finset.subset_univ Ωᶜ)]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp [Finset.mem_compl.mp hy, simpleGraphWeight_eq_ite]
  · intro y _ hy
    simp [Finset.notMem_compl.mp hy]

/-- On a locally finite simple graph $G$, `edgeBoundaryMeasure (simpleGraphWeight G) Ω` sums the
number of exterior neighbors $|N_G(x) \setminus \Omega|$ over $x \in \Omega$. -/
theorem edgeBoundaryMeasure_simpleGraphWeight (G : SimpleGraph X) [G.LocallyFinite] [DecidableEq X]
    (Ω : Finset X) :
    edgeBoundaryMeasure (simpleGraphWeight G) Ω =
      ∑ x ∈ Ω, (((G.neighborFinset x).filter (· ∉ Ω)).card : ℝ) := by
  rw [edgeBoundaryMeasure_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tsum_eq_sum (s := G.neighborFinset x), Finset.card_filter, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [simpleGraphWeight_of_adj ((G.mem_neighborFinset x y).mp hy)]
    split_ifs <;> simp
  · intro y hy
    rw [simpleGraphWeight_of_not_adj fun h ↦ hy ((G.mem_neighborFinset x y).mpr h)]
    simp

end BoundaryMeasures

/-! ### Green's Formulas (Finite-Subset Divergence and Integration by Parts) -/

section GreenFormulas

variable {X : Type*}

/-- **Green's divergence formula on a finite subset**: for $f \in F(X)$ and a finite subset
$\Omega \subseteq X$ with $\deg_b(x) \ne 0$ on $\Omega$,
$\sum_{x \in \Omega} (\Delta f)(x) \deg_b(x) =
\sum_{x \in \Omega} \sum_{y \notin \Omega} (f(y) - f(x)) b(x, y)$. -/
theorem sum_meanLaplacian_mul_weightedDegree [DecidableEq X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) {f : X → ℝ} (hf : InFormalDomain b f) (Ω : Finset X)
    (hdeg : ∀ x ∈ Ω, weightedDegree b x ≠ 0) :
    ∑ x ∈ Ω, meanLaplacian b f x * weightedDegree b x =
      ∑ x ∈ Ω, ∑' y, if y ∈ Ω then 0 else (f y - f x) * b x y := by
  have hsplit : ∀ x ∈ Ω,
      meanLaplacian b f x * weightedDegree b x =
        (∑ y ∈ Ω, (f y - f x) * b x y) + ∑' y, if y ∈ Ω then 0 else (f y - f x) * b x y := by
    intro x hx
    rw [meanLaplacian_mul_weightedDegree f (hdeg x hx)]
    let g : X → ℝ := fun y ↦ (f y - f x) * b x y
    let g₁ : X → ℝ := fun y ↦ if y ∈ Ω then (f y - f x) * b x y else 0
    let g₂ : X → ℝ := fun y ↦ if y ∈ Ω then 0 else (f y - f x) * b x y
    have hg : Summable g :=
      (summable_edge_diff hb hf x).neg.congr fun y ↦ by dsimp [g]; ring
    have hg₁ : Summable g₁ :=
      summable_of_ne_finset_zero (s := Ω) fun y hy ↦ by simp [g₁, hy]
    have hg₂ : Summable g₂ :=
      (hg.sub hg₁).congr fun y ↦ by dsimp [g, g₁, g₂]; split_ifs <;> ring
    have hsum : g = fun y ↦ g₁ y + g₂ y := funext fun y ↦ by dsimp [g, g₁, g₂]; split_ifs <;> ring
    change (∑' y, g y) = (∑ y ∈ Ω, (f y - f x) * b x y) + ∑' y, g₂ y
    rw [hsum, hg₁.tsum_add hg₂, tsum_eq_sum (f := g₁) (s := Ω) fun y hy ↦ by simp [g₁, hy]]
    congr 1
    exact Finset.sum_congr rfl fun y hy ↦ by simp [g₁, hy]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hskew : ∑ x ∈ Ω, ∑ y ∈ Ω, (f y - f x) * b x y = 0 := by
    have hswap : ∑ x ∈ Ω, ∑ y ∈ Ω, (f y - f x) * b x y =
        -(∑ x ∈ Ω, ∑ y ∈ Ω, (f y - f x) * b x y) := by
      nth_rw 1 [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hb.symm y x]; ring
    linarith
  rw [hskew, zero_add]

/-- Locally finite specialization of `sum_meanLaplacian_mul_weightedDegree` (where every function
lies in the formal domain). -/
theorem sum_meanLaplacian_mul_weightedDegree_of_locallyFinite [DecidableEq X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) (f : X → ℝ) (Ω : Finset X)
    (hdeg : ∀ x ∈ Ω, weightedDegree b x ≠ 0) :
    ∑ x ∈ Ω, meanLaplacian b f x * weightedDegree b x =
      ∑ x ∈ Ω, ∑' y, if y ∈ Ω then 0 else (f y - f x) * b x y :=
  sum_meanLaplacian_mul_weightedDegree hb (hfin.inFormalDomain f) Ω hdeg

/-- **Green's integration-by-parts formula**: for $f \in F(X)$ and finitely supported
$g \in C_c(X)$ with $\deg_b(x) \ne 0$ on $\mathrm{supp}(g)$,
$\sum_{x \in \mathrm{supp}(g)} (\Delta f)(x) g(x) \deg_b(x) =
-\frac{1}{2} \sum_{(x, y) \in X \times X} (f(y) - f(x))(g(y) - g(x)) b(x, y)$. -/
theorem sum_meanLaplacian_mul_finsupp_eq_neg_half {b : X → X → ℝ} (hb : IsGraphWeight b)
    {f : X → ℝ} (hf : InFormalDomain b f) (g : X →₀ ℝ)
    (hdeg : ∀ x ∈ g.support, weightedDegree b x ≠ 0) :
    ∑ x ∈ g.support, meanLaplacian b f x * g x * weightedDegree b x =
      -(1 / 2) * ∑' p : X × X, (f p.2 - f p.1) * (g p.2 - g p.1) * b p.1 p.2 := by
  have hgreen := green_formula (q := 0) hb hf g
  simp only [formalSchrodinger_zero_pot, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero] at hgreen
  have hL : ∑ x ∈ g.support, meanLaplacian b f x * g x * weightedDegree b x =
      -(∑ x ∈ g.support, g x * formalLaplacian b f x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [meanLaplacian_eq_neg_inv_mul_formalLaplacian]
    have hd := hdeg x hx
    field_simp [hd]
  rw [hL, hgreen, neg_mul]
  congr 2
  exact tsum_congr fun _ ↦ by ring

/-- Locally finite specialization of `sum_meanLaplacian_mul_finsupp_eq_neg_half`. -/
theorem sum_meanLaplacian_mul_finsupp_eq_neg_half_of_locallyFinite {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) (f : X → ℝ) (g : X →₀ ℝ)
    (hdeg : ∀ x ∈ g.support, weightedDegree b x ≠ 0) :
    ∑ x ∈ g.support, meanLaplacian b f x * g x * weightedDegree b x =
      -(1 / 2) * ∑' p : X × X, (f p.2 - f p.1) * (g p.2 - g p.1) * b p.1 p.2 :=
  sum_meanLaplacian_mul_finsupp_eq_neg_half hb (hfin.inFormalDomain f) g hdeg

end GreenFormulas

end WeightedGraph
