module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
public import PaperLib.MeasureTheory.Measure.DyadicTree
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Product Coefficients and Dyadic Product Formula Representation

Theory of dyadic product coefficients and the dyadic product formula representation of
Fefferman--Kenig--Pipher (1991) and Ness (2016) over arbitrary finite full binary trees
(`PaperLib.MeasureTheory.DyadicTree`):

* **Single-split product coefficients (`MeasureTheory.productCoeff`)**: for a disjoint measurable
  split $S = L \sqcup R$ with $\mu(S) < \infty$, $a_S$ solves
  $\mu(L) = \frac{1}{2}(1 + a_S)\mu(S)$ and $\mu(R) = \frac{1}{2}(1 - a_S)\mu(S)$ (assigned $0$
  when $\mu(S) = 0$), satisfies $|a_S| \le 1$, and is unique when $\mu(S) \neq 0$.
* **Haar-like functions (`MeasureTheory.haarLike`)**: $h_S = \mathbf{1}_L - \mathbf{1}_R$.
* **Dyadic set systems (`MeasureTheory.DyadicPartition`)**: a finite full binary tree of measurable
  subsets rooted at $X$ together with a naive dyadic probability measure $dy$ supported on $X$
  ($dy(X) = 1$, $dy(X^c) = 0$, $dy(L(S)) = dy(R(S)) = \frac{1}{2} dy(S)$).
* **Dyadic product formula representation**:
  1. Existence and uniqueness of $\mu = \mu(X) \prod_{S \in B_n} (1 + a_S h_S)\,dy$ on the set
     system $B$ and on the generated $\sigma$-algebra $\sigma(B)$ when $\mu(X^c) = 0$.
  2. Strict positivity on all $S \in B$ and exact recovery of parameters $a_S \in (-1, 1)$.
  3. Necessary and sufficient subtree boundary constraints when $a_S \in [-1, 1]$.
* **Unit interval instantiation and sharpness**: `MeasureTheory.unitIntervalDyadicPartition` on
  $[0, 1) \subset \mathbb{R}$ for arbitrary binary trees, non-degenerate positive witnesses, and
  sharpness counterexamples for the boundary constraints.

## Main declarations

* `MeasureTheory.productCoeff`, `MeasureTheory.measureReal_left_eq_of_productCoeff`,
  `MeasureTheory.measureReal_right_eq_of_productCoeff`, `MeasureTheory.productCoeff_unique`,
  `MeasureTheory.abs_productCoeff_le_one`, `MeasureTheory.productCoeff_mem_Icc`.
* `MeasureTheory.haarLike`, `MeasureTheory.haarLike_of_mem_left`,
  `MeasureTheory.haarLike_of_mem_right`, `MeasureTheory.haarLike_of_notMem_union`,
  `MeasureTheory.one_add_mul_haarLike_nonneg`.
* `MeasureTheory.DyadicPartition`,
  `MeasureTheory.DyadicPartition.SatisfiesBoundaryConstraints`,
  `MeasureTheory.DyadicPartition.dyadic_product_formula_representation`,
  `MeasureTheory.DyadicPartition.dyadic_product_formula_eqOn_generateFrom`,
  `MeasureTheory.DyadicPartition.dyadic_product_formula_unique`,
  `MeasureTheory.DyadicPartition.dyadic_product_formula_of_mem_Ioo`,
  `MeasureTheory.DyadicPartition.dyadic_product_formula_of_mem_Icc_iff`.
* `MeasureTheory.unitIntervalDyadicPartition`,
  `MeasureTheory.exists_dyadicProductFormula_strictPos_unitInterval`,
  `MeasureTheory.exists_dyadicProductFormula_boundary_counterexample`.

## References

* Patricia Medina, *Integrating Product Coefficients for Improved 3D LiDAR Data Classification*,
  arXiv:2503.11943 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Product Coefficients on a Single Binary Split -/

section SingleSplit

variable {α : Type*} [MeasurableSpace α]

/-- The product coefficient $a_S$ of a measure $\mu$ on a parent set $S$ with left and right child
subsets $L$ and $R$: equal to $(\mu(L) - \mu(R)) / \mu(S)$ when $\mu_{\mathbb{R}}(S) \neq 0$, and
$0$ when $\mu_{\mathbb{R}}(S) = 0$. -/
noncomputable def productCoeff (μ : Measure α) (S L R : Set α) : ℝ :=
  if μ.real S = 0 then 0 else (μ.real L - μ.real R) / μ.real S

/-- Definitional unfolding of `MeasureTheory.productCoeff`. -/
theorem productCoeff_def (μ : Measure α) (S L R : Set α) :
    productCoeff μ S L R =
      if μ.real S = 0 then 0 else (μ.real L - μ.real R) / μ.real S := by
  rw [productCoeff]

/-- When $\mu_{\mathbb{R}}(S) = 0$, the product coefficient is $0$. -/
@[simp, grind =] theorem productCoeff_of_measureReal_eq_zero {μ : Measure α} {S L R : Set α}
    (hS : μ.real S = 0) : productCoeff μ S L R = 0 := by
  simp [productCoeff, hS]

/-- When $\mu_{\mathbb{R}}(S) \neq 0$, the product coefficient equals
$(\mu_{\mathbb{R}}(L) - \mu_{\mathbb{R}}(R)) / \mu_{\mathbb{R}}(S)$. -/
theorem productCoeff_of_measureReal_ne_zero {μ : Measure α} {S L R : Set α}
    (hS : μ.real S ≠ 0) :
    productCoeff μ S L R = (μ.real L - μ.real R) / μ.real S := by
  simp [productCoeff, hS]

private lemma measureReal_add_children {μ : Measure α} {S L R : Set α}
    (hR : MeasurableSet R) (hdisj : Disjoint L R) (hunion : S = L ∪ R) (hSfin : μ S ≠ ⊤) :
    μ.real S = μ.real L + μ.real R := by
  have hLfin : μ L ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono (hunion ▸ Set.subset_union_left))
  have hRfin : μ R ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono (hunion ▸ Set.subset_union_right))
  rw [hunion, measureReal_union hdisj hR hLfin hRfin]

/-- First defining equation for $a_S$: $\mu(L) = \frac{1}{2}(1 + a_S)\mu(S)$ on any finite
disjoint measurable split $S = L \sqcup R$. -/
theorem measureReal_left_eq_of_productCoeff (μ : Measure α) {S L R : Set α}
    (hR : MeasurableSet R) (hdisj : Disjoint L R) (hunion : S = L ∪ R)
    (hSfin : μ S ≠ ⊤ := by finiteness) :
    μ.real L = (1 / 2 : ℝ) * (1 + productCoeff μ S L R) * μ.real S := by
  have hadd := measureReal_add_children hR hdisj hunion hSfin
  by_cases hS : μ.real S = 0
  · have hL0 : μ.real L = 0 := by
      have hL_nn : 0 ≤ μ.real L := measureReal_nonneg
      have hR_nn : 0 ≤ μ.real R := measureReal_nonneg
      linarith
    simp [hS, hL0]
  · rw [productCoeff_of_measureReal_ne_zero hS]
    field_simp [hS]
    linarith

/-- Second defining equation for $a_S$: $\mu(R) = \frac{1}{2}(1 - a_S)\mu(S)$ on any finite
disjoint measurable split $S = L \sqcup R$. -/
theorem measureReal_right_eq_of_productCoeff (μ : Measure α) {S L R : Set α}
    (hR : MeasurableSet R) (hdisj : Disjoint L R) (hunion : S = L ∪ R)
    (hSfin : μ S ≠ ⊤ := by finiteness) :
    μ.real R = (1 / 2 : ℝ) * (1 - productCoeff μ S L R) * μ.real S := by
  have hadd := measureReal_add_children hR hdisj hunion hSfin
  by_cases hS : μ.real S = 0
  · have hR0 : μ.real R = 0 := by
      have hL_nn : 0 ≤ μ.real L := measureReal_nonneg
      have hR_nn : 0 ≤ μ.real R := measureReal_nonneg
      linarith
    simp [hS, hR0]
  · rw [productCoeff_of_measureReal_ne_zero hS]
    field_simp [hS]
    linarith

/-- When $\mu_{\mathbb{R}}(S) \neq 0$, $a_S$ is the unique real solution to the halving system
$\mu(L) = \frac{1}{2}(1 + a)\mu(S)$ and $\mu(R) = \frac{1}{2}(1 - a)\mu(S)$. -/
theorem productCoeff_unique {μ : Measure α} {S L R : Set α} (hS : μ.real S ≠ 0) {a : ℝ}
    (hL : μ.real L = (1 / 2 : ℝ) * (1 + a) * μ.real S)
    (hR : μ.real R = (1 / 2 : ℝ) * (1 - a) * μ.real S) :
    a = productCoeff μ S L R := by
  rw [productCoeff_of_measureReal_ne_zero hS, hL, hR]
  field_simp [hS]
  ring

/-- Uniform bound $|a_S| \le 1$ on any finite disjoint measurable split $S = L \sqcup R$. -/
theorem abs_productCoeff_le_one (μ : Measure α) {S L R : Set α}
    (hR : MeasurableSet R) (hdisj : Disjoint L R) (hunion : S = L ∪ R)
    (hSfin : μ S ≠ ⊤ := by finiteness) :
    |productCoeff μ S L R| ≤ 1 := by
  have hadd := measureReal_add_children hR hdisj hunion hSfin
  have hL_nn : 0 ≤ μ.real L := measureReal_nonneg
  have hR_nn : 0 ≤ μ.real R := measureReal_nonneg
  by_cases hS : μ.real S = 0
  · simp [hS]
  · have hS_pos : 0 < μ.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hS)
    rw [productCoeff_of_measureReal_ne_zero hS, abs_div, abs_of_pos hS_pos,
      div_le_iff₀ hS_pos, abs_le]
    constructor <;> linarith

/-- Every product coefficient on a finite disjoint measurable split lies in $[-1, 1]$. -/
theorem productCoeff_mem_Icc (μ : Measure α) {S L R : Set α}
    (hR : MeasurableSet R) (hdisj : Disjoint L R) (hunion : S = L ∪ R)
    (hSfin : μ S ≠ ⊤ := by finiteness) :
    productCoeff μ S L R ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_productCoeff_le_one μ hR hdisj hunion hSfin)

end SingleSplit

/-! ### 2. Haar-Like Step Functions -/

section HaarLike

variable {α : Type*}

/-- The Haar-like step function $h_S = \mathbf{1}_L - \mathbf{1}_R$ associated with a split
$S = L \cup R$, equal to $1$ on $L$, $-1$ on $R$, and $0$ outside $L \cup R$. -/
noncomputable def haarLike (L R : Set α) (x : α) : ℝ :=
  L.indicator 1 x - R.indicator 1 x

/-- Definitional unfolding of `MeasureTheory.haarLike`. -/
theorem haarLike_def (L R : Set α) (x : α) :
    haarLike L R x = L.indicator 1 x - R.indicator 1 x := by
  rw [haarLike]

/-- On the left child $L$, $h_S(x) = 1$ when $L$ and $R$ are disjoint. -/
theorem haarLike_of_mem_left {L R : Set α} (hdisj : Disjoint L R) {x : α} (hx : x ∈ L) :
    haarLike L R x = 1 := by
  have hxR : x ∉ R := Set.disjoint_left.mp hdisj hx
  simp [haarLike, hx, hxR]

/-- On the right child $R$, $h_S(x) = -1$ when $L$ and $R$ are disjoint. -/
theorem haarLike_of_mem_right {L R : Set α} (hdisj : Disjoint L R) {x : α} (hx : x ∈ R) :
    haarLike L R x = -1 := by
  have hxL : x ∉ L := Set.disjoint_right.mp hdisj hx
  simp [haarLike, hxL, hx]

/-- Outside $L \cup R$, $h_S(x) = 0$. -/
theorem haarLike_of_notMem_union {L R : Set α} {x : α} (hx : x ∉ L ∪ R) :
    haarLike L R x = 0 := by
  rw [Set.mem_union, not_or] at hx
  simp [haarLike, hx.1, hx.2]

/-- On disjoint sets $L, R$, `haarLike L R x` takes values in $\{-1, 0, 1\}$. -/
theorem haarLike_mem_values {L R : Set α} (hdisj : Disjoint L R) (x : α) :
    haarLike L R x = -1 ∨ haarLike L R x = 0 ∨ haarLike L R x = 1 := by
  by_cases hL : x ∈ L
  · exact Or.inr (Or.inr (haarLike_of_mem_left hdisj hL))
  · by_cases hR : x ∈ R
    · exact Or.inl (haarLike_of_mem_right hdisj hR)
    · exact Or.inr (Or.inl (haarLike_of_notMem_union (by simp [hL, hR])))

/-- Pointwise bound $|h_S(x)| \le 1$ when $L$ and $R$ are disjoint. -/
theorem abs_haarLike_le_one {L R : Set α} (hdisj : Disjoint L R) (x : α) :
    |haarLike L R x| ≤ 1 := by
  rcases haarLike_mem_values hdisj x with h | h | h <;> rw [h] <;> norm_num

/-- For any parameter $a \in [-1, 1]$ and disjoint $L, R$, the density factor $1 + a h_S(x)$ is
everywhere non-negative. -/
theorem one_add_mul_haarLike_nonneg {L R : Set α} (hdisj : Disjoint L R) {a : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (x : α) :
    0 ≤ 1 + a * haarLike L R x := by
  rcases haarLike_mem_values hdisj x with h | h | h <;> rw [h] <;> linarith [ha.1, ha.2]

/-- Measurability of `haarLike L R` when `L` and `R` are measurable. -/
@[fun_prop] theorem measurable_haarLike [MeasurableSpace α] {L R : Set α}
    (hL : MeasurableSet L) (hR : MeasurableSet R) : Measurable (haarLike L R) := by
  have hdef : haarLike L R = fun x ↦ L.indicator 1 x - R.indicator 1 x :=
    funext fun x ↦ haarLike_def L R x
  rw [hdef]
  exact (measurable_const.indicator hL).sub (measurable_const.indicator hR)

end HaarLike

/-! ### 3. Dyadic Set Systems over Arbitrary Finite Binary Trees -/

/-- A dyadic set system indexed by a finite full binary tree `t : DyadicTree` on a measurable
space `α`: a collection of measurable subsets $S \in B$ rooted at $X$ together with a naive
probability measure $dy$ supported on $X$ satisfying $dy(X) = 1$, $dy(X^c) = 0$, and
$dy(L(S)) = dy(R(S)) = \frac{1}{2} dy(S)$ on every split $S = L(S) \sqcup R(S)$. -/
structure DyadicPartition (α : Type*) [MeasurableSpace α] (t : DyadicTree) where
  /-- The subset $S \subseteq \alpha$ corresponding to each node of the binary set system $B$. -/
  setOfNode : t.Node → Set α
  /-- The naive dyadic measure $dy$ on $\alpha$. -/
  dy : Measure α
  /-- The naive measure $dy$ is a finite measure. -/
  isFiniteMeasure_dy : IsFiniteMeasure dy := by infer_instance
  /-- Every dyadic subset $S \in B$ is measurable. -/
  measurableSet_setOfNode : ∀ u : t.Node, MeasurableSet (setOfNode u)
  /-- Left and right children $L(S)$ and $R(S)$ are disjoint for every $S \in B_n$. -/
  disjoint_children : ∀ s : t.NonLeaf,
    Disjoint (setOfNode s.leftChild) (setOfNode s.rightChild)
  /-- Every internal node $S \in B_n$ equals the union $L(S) \cup R(S)$. -/
  setOfNode_toNode_eq_union : ∀ s : t.NonLeaf,
    setOfNode s.toNode = setOfNode s.leftChild ∪ setOfNode s.rightChild
  /-- The naive measure satisfies $dy(X) = 1$ on the root set $X$. -/
  dy_real_root : dy.real (setOfNode .root) = 1
  /-- The naive measure $dy$ vanishes outside the root set $X$. -/
  dy_compl_root : dy (setOfNode .root)ᶜ = 0
  /-- The naive measure halves on left children: $dy(L(S)) = \frac{1}{2} dy(S)$. -/
  dy_real_leftChild : ∀ s : t.NonLeaf,
    dy.real (setOfNode s.leftChild) = (1 / 2 : ℝ) * dy.real (setOfNode s.toNode)
  /-- The naive measure halves on right children: $dy(R(S)) = \frac{1}{2} dy(S)$. -/
  dy_real_rightChild : ∀ s : t.NonLeaf,
    dy.real (setOfNode s.rightChild) = (1 / 2 : ℝ) * dy.real (setOfNode s.toNode)

attribute [instance] DyadicPartition.isFiniteMeasure_dy

namespace DyadicPartition

section Helpers

variable {α : Type*}

private lemma setOfNode_eq_biUnion_subtreeLeaves_aux :
    ∀ {t : DyadicTree} (setOfNode : t.Node → Set α)
      (_ : ∀ s : t.NonLeaf, setOfNode s.toNode = setOfNode s.leftChild ∪ setOfNode s.rightChild)
      (u : t.Node),
      setOfNode u = ⋃ v ∈ u.subtreeLeaves, setOfNode v.toNode
  | .leaf, setOfNode, _, .root => by
    have huniv : (Finset.univ : Finset (DyadicTree.Leaf .leaf)) = {.leaf} := by
      ext v; cases v; simp
    simp [huniv]
  | .node l r, setOfNode, hunion, .root => by
    rw [DyadicTree.Node.subtreeLeaves_root]
    have hsplit :
        (⋃ v : DyadicTree.Leaf (.node l r), setOfNode v.toNode) =
          (⋃ vl : DyadicTree.Leaf l, setOfNode (.left vl.toNode)) ∪
          (⋃ vr : DyadicTree.Leaf r, setOfNode (.right vr.toNode)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨v, hv⟩
        cases v with
        | left vl => exact Or.inl ⟨vl, hv⟩
        | right vr => exact Or.inr ⟨vr, hv⟩
      · rintro (⟨vl, hx⟩ | ⟨vr, hx⟩)
        · exact ⟨.left vl, hx⟩
        · exact ⟨.right vr, hx⟩
    have ihL := setOfNode_eq_biUnion_subtreeLeaves_aux (fun x ↦ setOfNode (.left x))
      (fun s ↦ hunion (.left s)) .root
    have ihR := setOfNode_eq_biUnion_subtreeLeaves_aux (fun x ↦ setOfNode (.right x))
      (fun s ↦ hunion (.right s)) .root
    rw [DyadicTree.Node.subtreeLeaves_root] at ihL ihR
    have hL : setOfNode (.left .root) =
        ⋃ vl : DyadicTree.Leaf l, setOfNode (.left vl.toNode) := by
      simpa using ihL
    have hR : setOfNode (.right .root) =
        ⋃ vr : DyadicTree.Leaf r, setOfNode (.right vr.toNode) := by
      simpa using ihR
    have hroot := hunion .root
    rw [DyadicTree.NonLeaf.toNode_root, DyadicTree.NonLeaf.leftChild_root,
      DyadicTree.NonLeaf.rightChild_root] at hroot
    rw [hroot, hL, hR, ← hsplit]
    ext x
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and]
  | .node _ _, setOfNode, hunion, .left u => by
    have ih := setOfNode_eq_biUnion_subtreeLeaves_aux (fun x ↦ setOfNode (.left x))
      (fun s ↦ hunion (.left s)) u
    rw [DyadicTree.Node.subtreeLeaves_left]
    simpa using ih
  | .node _ _, setOfNode, hunion, .right u => by
    have ih := setOfNode_eq_biUnion_subtreeLeaves_aux (fun x ↦ setOfNode (.right x))
      (fun s ↦ hunion (.right s)) u
    rw [DyadicTree.Node.subtreeLeaves_right]
    simpa using ih

private lemma disjoint_leafSet_aux :
    ∀ {t : DyadicTree} (setOfNode : t.Node → Set α)
      (_ : ∀ s : t.NonLeaf, Disjoint (setOfNode s.leftChild) (setOfNode s.rightChild))
      (_ : ∀ s : t.NonLeaf, setOfNode s.toNode = setOfNode s.leftChild ∪ setOfNode s.rightChild)
      {v w : t.Leaf}, v ≠ w → Disjoint (setOfNode v.toNode) (setOfNode w.toNode)
  | .leaf, _, _, _, .leaf, .leaf, hne => (hne rfl).elim
  | .node _ _, setOfNode, hdisj, hunion, .left _, .left _, hne =>
      disjoint_leafSet_aux (fun x ↦ setOfNode (.left x))
        (fun s ↦ hdisj (.left s)) (fun s ↦ hunion (.left s))
        (fun h ↦ hne (congrArg DyadicTree.Leaf.left h))
  | .node _ _, setOfNode, hdisj, hunion, .right _, .right _, hne =>
      disjoint_leafSet_aux (fun x ↦ setOfNode (.right x))
        (fun s ↦ hdisj (.right s)) (fun s ↦ hunion (.right s))
        (fun h ↦ hne (congrArg DyadicTree.Leaf.right h))
  | .node l r, setOfNode, hdisj, hunion, .left vl, .right wr, _ => by
      have hLsub : setOfNode (.left vl.toNode) ⊆ setOfNode (.left .root) := by
        have := setOfNode_eq_biUnion_subtreeLeaves_aux (fun x ↦ setOfNode (.left x))
          (fun s ↦ hunion (.left s)) .root
        rw [DyadicTree.Node.subtreeLeaves_root] at this
        have hx : setOfNode (.left .root) =
            ⋃ u : DyadicTree.Leaf l, setOfNode (.left u.toNode) := by
          simpa using this
        rw [hx]
        exact Set.subset_iUnion (fun u : DyadicTree.Leaf l ↦ setOfNode (.left u.toNode)) vl
      have hRsub : setOfNode (.right wr.toNode) ⊆ setOfNode (.right .root) := by
        have := setOfNode_eq_biUnion_subtreeLeaves_aux (fun x ↦ setOfNode (.right x))
          (fun s ↦ hunion (.right s)) .root
        rw [DyadicTree.Node.subtreeLeaves_root] at this
        have hx : setOfNode (.right .root) =
            ⋃ u : DyadicTree.Leaf r, setOfNode (.right u.toNode) := by
          simpa using this
        rw [hx]
        exact Set.subset_iUnion (fun u : DyadicTree.Leaf r ↦ setOfNode (.right u.toNode)) wr
      exact (hdisj .root).mono hLsub hRsub
  | .node l r, setOfNode, hdisj, hunion, .right wr, .left vl, _ => by
      have hLsub : setOfNode (.left vl.toNode) ⊆ setOfNode (.left .root) := by
        have := setOfNode_eq_biUnion_subtreeLeaves_aux (fun x ↦ setOfNode (.left x))
          (fun s ↦ hunion (.left s)) .root
        rw [DyadicTree.Node.subtreeLeaves_root] at this
        have hx : setOfNode (.left .root) =
            ⋃ u : DyadicTree.Leaf l, setOfNode (.left u.toNode) := by
          simpa using this
        rw [hx]
        exact Set.subset_iUnion (fun u : DyadicTree.Leaf l ↦ setOfNode (.left u.toNode)) vl
      have hRsub : setOfNode (.right wr.toNode) ⊆ setOfNode (.right .root) := by
        have := setOfNode_eq_biUnion_subtreeLeaves_aux (fun x ↦ setOfNode (.right x))
          (fun s ↦ hunion (.right s)) .root
        rw [DyadicTree.Node.subtreeLeaves_root] at this
        have hx : setOfNode (.right .root) =
            ⋃ u : DyadicTree.Leaf r, setOfNode (.right u.toNode) := by
          simpa using this
        rw [hx]
        exact Set.subset_iUnion (fun u : DyadicTree.Leaf r ↦ setOfNode (.right u.toNode)) wr
      exact (hdisj .root).symm.mono hRsub hLsub

private lemma setOfNode_right_subset_root {l r : DyadicTree}
    (setOfNode : DyadicTree.Node (.node l r) → Set α)
    (hunion : ∀ s : DyadicTree.NonLeaf (.node l r),
      setOfNode s.toNode = setOfNode s.leftChild ∪ setOfNode s.rightChild)
    (w : DyadicTree.Node r) : setOfNode (.right w) ⊆ setOfNode (.right .root) := by
  have h1 := setOfNode_eq_biUnion_subtreeLeaves_aux (fun u ↦ setOfNode (.right u))
    (fun s ↦ hunion (.right s)) w
  have h2 := setOfNode_eq_biUnion_subtreeLeaves_aux (fun u ↦ setOfNode (.right u))
    (fun s ↦ hunion (.right s)) .root
  rw [h1, h2]
  exact Set.biUnion_subset_biUnion_left
    (DyadicTree.Node.subtreeLeaves_subset_of_isDescendant (DyadicTree.Node.isDescendant_root w))

private lemma setOfNode_left_subset_root {l r : DyadicTree}
    (setOfNode : DyadicTree.Node (.node l r) → Set α)
    (hunion : ∀ s : DyadicTree.NonLeaf (.node l r),
      setOfNode s.toNode = setOfNode s.leftChild ∪ setOfNode s.rightChild)
    (w : DyadicTree.Node l) : setOfNode (.left w) ⊆ setOfNode (.left .root) := by
  have h1 := setOfNode_eq_biUnion_subtreeLeaves_aux (fun u ↦ setOfNode (.left u))
    (fun s ↦ hunion (.left s)) w
  have h2 := setOfNode_eq_biUnion_subtreeLeaves_aux (fun u ↦ setOfNode (.left u))
    (fun s ↦ hunion (.left s)) .root
  rw [h1, h2]
  exact Set.biUnion_subset_biUnion_left
    (DyadicTree.Node.subtreeLeaves_subset_of_isDescendant (DyadicTree.Node.isDescendant_root w))

private lemma productDensity_eq_leafDensityFactor_aux :
    ∀ {t : DyadicTree} (setOfNode : t.Node → Set α)
      (_ : ∀ s : t.NonLeaf, Disjoint (setOfNode s.leftChild) (setOfNode s.rightChild))
      (_ : ∀ s : t.NonLeaf, setOfNode s.toNode = setOfNode s.leftChild ∪ setOfNode s.rightChild)
      (a : t.NonLeaf → ℝ) (v : t.Leaf) (x : α),
      x ∈ setOfNode v.toNode →
      (∏ s : t.NonLeaf,
        (1 + a s * haarLike (setOfNode s.leftChild) (setOfNode s.rightChild) x)) =
        DyadicTree.leafDensityFactor a v
  | .leaf, _, _, _, _, .leaf, _x, _ => by
    rw [DyadicTree.leafDensityFactor_leaf]
    exact Finset.prod_eq_one fun (s : DyadicTree.NonLeaf .leaf) _ ↦ by cases s
  | .node l r, setOfNode, hdisj, hunion, a, .left vl, x, hx => by
    rw [DyadicTree.prod_nonLeaf, DyadicTree.leafDensityFactor_left]
    have hdisj0 : Disjoint (setOfNode (.left .root)) (setOfNode (.right .root)) := by
      simpa [DyadicTree.NonLeaf.leftChild_root, DyadicTree.NonLeaf.rightChild_root] using
        hdisj .root
    have hxL : x ∈ setOfNode (.left .root) := by
      have hun := setOfNode_eq_biUnion_subtreeLeaves_aux (fun u ↦ setOfNode (.left u))
        (fun s ↦ hunion (.left s)) .root
      rw [DyadicTree.Node.subtreeLeaves_root] at hun
      exact hun ▸ Set.mem_iUnion₂.mpr ⟨vl, Finset.mem_univ vl, hx⟩
    have hxnotR : x ∉ setOfNode (.right .root) := Set.disjoint_left.mp hdisj0 hxL
    have hroot :
        1 + a .root *
          haarLike (setOfNode (.left .root)) (setOfNode (.right .root)) x = 1 + a .root := by
      rw [haarLike_of_mem_left hdisj0 hxL, mul_one]
    have hR :
        (∏ sr : DyadicTree.NonLeaf r,
          (1 + a (.right sr) *
            haarLike (setOfNode (DyadicTree.NonLeaf.right sr).leftChild)
              (setOfNode (DyadicTree.NonLeaf.right sr).rightChild) x)) = 1 := by
      refine Finset.prod_eq_one fun sr _ ↦ ?_
      have hxnot :
          x ∉ setOfNode (DyadicTree.NonLeaf.right sr).leftChild ∪
            setOfNode (DyadicTree.NonLeaf.right sr).rightChild := by
        rintro (h1 | h2)
        · exact hxnotR (setOfNode_right_subset_root setOfNode hunion _ h1)
        · exact hxnotR (setOfNode_right_subset_root setOfNode hunion _ h2)
      rw [haarLike_of_notMem_union hxnot, mul_zero, add_zero]
    have ih := productDensity_eq_leafDensityFactor_aux (fun u ↦ setOfNode (.left u))
      (fun s ↦ hdisj (.left s)) (fun s ↦ hunion (.left s)) (fun s ↦ a (.left s)) vl x hx
    simp only [DyadicTree.NonLeaf.leftChild_root, DyadicTree.NonLeaf.rightChild_root,
      DyadicTree.NonLeaf.leftChild_left, DyadicTree.NonLeaf.rightChild_left]
    rw [hroot, ih, hR, mul_one]
  | .node l r, setOfNode, hdisj, hunion, a, .right vr, x, hx => by
    rw [DyadicTree.prod_nonLeaf, DyadicTree.leafDensityFactor_right]
    have hdisj0 : Disjoint (setOfNode (.left .root)) (setOfNode (.right .root)) := by
      simpa [DyadicTree.NonLeaf.leftChild_root, DyadicTree.NonLeaf.rightChild_root] using
        hdisj .root
    have hxR : x ∈ setOfNode (.right .root) := by
      have hun := setOfNode_eq_biUnion_subtreeLeaves_aux (fun u ↦ setOfNode (.right u))
        (fun s ↦ hunion (.right s)) .root
      rw [DyadicTree.Node.subtreeLeaves_root] at hun
      exact hun ▸ Set.mem_iUnion₂.mpr ⟨vr, Finset.mem_univ vr, hx⟩
    have hxnotL : x ∉ setOfNode (.left .root) := Set.disjoint_right.mp hdisj0 hxR
    have hroot :
        1 + a .root *
          haarLike (setOfNode (.left .root)) (setOfNode (.right .root)) x = 1 - a .root := by
      rw [haarLike_of_mem_right hdisj0 hxR]
      ring
    have hL :
        (∏ sl : DyadicTree.NonLeaf l,
          (1 + a (.left sl) *
            haarLike (setOfNode (DyadicTree.NonLeaf.left sl).leftChild)
              (setOfNode (DyadicTree.NonLeaf.left sl).rightChild) x)) = 1 := by
      refine Finset.prod_eq_one fun sl _ ↦ ?_
      have hxnot :
          x ∉ setOfNode (DyadicTree.NonLeaf.left sl).leftChild ∪
            setOfNode (DyadicTree.NonLeaf.left sl).rightChild := by
        rintro (h1 | h2)
        · exact hxnotL (setOfNode_left_subset_root setOfNode hunion _ h1)
        · exact hxnotL (setOfNode_left_subset_root setOfNode hunion _ h2)
      rw [haarLike_of_notMem_union hxnot, mul_zero, add_zero]
    have ih := productDensity_eq_leafDensityFactor_aux (fun u ↦ setOfNode (.right u))
      (fun s ↦ hdisj (.right s)) (fun s ↦ hunion (.right s)) (fun s ↦ a (.right s)) vr x hx
    simp only [DyadicTree.NonLeaf.leftChild_root, DyadicTree.NonLeaf.rightChild_root,
      DyadicTree.NonLeaf.leftChild_right, DyadicTree.NonLeaf.rightChild_right]
    rw [hroot, ih, hL, mul_one]

end Helpers

section Core

variable {α : Type*} [MeasurableSpace α] {t : DyadicTree} (D : DyadicPartition α t)

/-- The root parent set $X$ of the dyadic set system. -/
def rootSet : Set α := D.setOfNode .root

/-- Definitional unfolding of `DyadicPartition.rootSet`. -/
theorem rootSet_def : D.rootSet = D.setOfNode .root := by rw [rootSet]

/-- The leaf subset indexed by `v : t.Leaf`. -/
def leafSet (v : t.Leaf) : Set α := D.setOfNode v.toNode

/-- Definitional unfolding of `DyadicPartition.leafSet`. -/
theorem leafSet_def (v : t.Leaf) : D.leafSet v = D.setOfNode v.toNode := by rw [leafSet]

/-- The $\sigma$-algebra $\sigma(B)$ generated by the node sets is coarser than the ambient
$\sigma$-algebra on `α`. -/
theorem generateFrom_setOfNode_le :
    MeasurableSpace.generateFrom (Set.range D.setOfNode) ≤ ‹MeasurableSpace α› :=
  MeasurableSpace.generateFrom_le fun _ ⟨u, hu⟩ ↦ hu ▸ D.measurableSet_setOfNode u

/-- The Haar-like step function $h_S = \mathbf{1}_{L(S)} - \mathbf{1}_{R(S)}$ at an internal node
$s \in B_n$. -/
noncomputable def haar (s : t.NonLeaf) (x : α) : ℝ :=
  haarLike (D.setOfNode s.leftChild) (D.setOfNode s.rightChild) x

/-- Definitional unfolding of `DyadicPartition.haar`. -/
theorem haar_def (s : t.NonLeaf) (x : α) :
    D.haar s x = haarLike (D.setOfNode s.leftChild) (D.setOfNode s.rightChild) x := by
  rw [haar]

/-- The product coefficient $a_S$ of a measure $\mu$ at an internal node $s \in B_n$. -/
noncomputable def nodeProductCoeff (μ : Measure α) (s : t.NonLeaf) : ℝ :=
  productCoeff μ (D.setOfNode s.toNode) (D.setOfNode s.leftChild) (D.setOfNode s.rightChild)

/-- Definitional unfolding of `DyadicPartition.nodeProductCoeff`. -/
theorem nodeProductCoeff_def (μ : Measure α) (s : t.NonLeaf) :
    D.nodeProductCoeff μ s =
      productCoeff μ (D.setOfNode s.toNode) (D.setOfNode s.leftChild)
        (D.setOfNode s.rightChild) := by
  rw [nodeProductCoeff]

/-- The product formula density $\prod_{S \in B_n} (1 + a_S h_S(x))$. -/
noncomputable def productDensity (a : t.NonLeaf → ℝ) (x : α) : ℝ :=
  ∏ s : t.NonLeaf, (1 + a s * D.haar s x)

/-- Definitional unfolding of `DyadicPartition.productDensity`. -/
theorem productDensity_def (a : t.NonLeaf → ℝ) (x : α) :
    D.productDensity a x = ∏ s : t.NonLeaf, (1 + a s * D.haar s x) := by
  rw [productDensity]

/-- The product measure $\mu = m_0 \prod_{S \in B_n} (1 + a_S h_S)\,dy$. -/
noncomputable def productMeasure (m₀ : ℝ) (a : t.NonLeaf → ℝ) : Measure α :=
  D.dy.withDensity fun x ↦ ENNReal.ofReal (m₀ * D.productDensity a x)

/-- Definitional unfolding of `DyadicPartition.productMeasure`. -/
theorem productMeasure_def (m₀ : ℝ) (a : t.NonLeaf → ℝ) :
    D.productMeasure m₀ a =
      D.dy.withDensity fun x ↦ ENNReal.ofReal (m₀ * D.productDensity a x) := by
  rw [productMeasure]

/-- Subtree boundary constraints (3a)--(3b):
(a) if $a_S = 1$, every internal parameter in the subtree rooted at $R(S)$ vanishes;
(b) if $a_S = -1$, every internal parameter in the subtree rooted at $L(S)$ vanishes. -/
def SatisfiesBoundaryConstraints {t : DyadicTree} (a : t.NonLeaf → ℝ) : Prop :=
  (∀ s r : t.NonLeaf, a s = 1 → s.rightChild.IsDescendant r.toNode → a r = 0) ∧
  (∀ s r : t.NonLeaf, a s = -1 → s.leftChild.IsDescendant r.toNode → a r = 0)

/-- Characterization of `DyadicPartition.SatisfiesBoundaryConstraints`. -/
theorem satisfiesBoundaryConstraints_iff {t : DyadicTree} (a : t.NonLeaf → ℝ) :
    SatisfiesBoundaryConstraints a ↔
      (∀ s r : t.NonLeaf, a s = 1 → s.rightChild.IsDescendant r.toNode → a r = 0) ∧
      (∀ s r : t.NonLeaf, a s = -1 → s.leftChild.IsDescendant r.toNode → a r = 0) := by
  rw [SatisfiesBoundaryConstraints]

/-- The naive measure `D.dy` is a probability measure on `α`. -/
theorem isProbabilityMeasure_dy : IsProbabilityMeasure D.dy := by
  constructor
  have hroot_le_top : D.dy D.rootSet ≠ ⊤ := measure_ne_top D.dy _
  have hmeas_compl : MeasurableSet D.rootSetᶜ := by
    rw [D.rootSet_def]
    exact (D.measurableSet_setOfNode .root).compl
  have huniv : D.dy Set.univ = D.dy D.rootSet + D.dy D.rootSetᶜ := by
    rw [← measure_union disjoint_compl_right hmeas_compl, Set.union_compl_self]
  have hroot_one : D.dy D.rootSet = 1 := by
    have h := D.dy_real_root
    rw [← D.rootSet_def, measureReal_def] at h
    have hof := congrArg ENNReal.ofReal h
    rw [ENNReal.ofReal_toReal hroot_le_top, ENNReal.ofReal_one] at hof
    exact hof
  rw [huniv, hroot_one, D.rootSet_def, D.dy_compl_root, add_zero]

/-- The product measure always vanishes outside `D.rootSet`. -/
@[simp] theorem productMeasure_compl_rootSet (m₀ : ℝ) (a : t.NonLeaf → ℝ) :
    (D.productMeasure m₀ a) D.rootSetᶜ = 0 := by
  rw [D.productMeasure_def, D.rootSet_def,
    withDensity_apply _ (D.measurableSet_setOfNode .root).compl]
  have h0 : D.dy.restrict (D.setOfNode .root)ᶜ = 0 :=
    Measure.restrict_eq_zero.mpr D.dy_compl_root
  rw [h0, lintegral_zero_measure]

private lemma dy_real_setOfNode_aux :
    ∀ {t : DyadicTree} (setOfNode : t.Node → Set α) (dy : Measure α)
      (_ : ∀ s : t.NonLeaf, dy.real (setOfNode s.leftChild) =
        (1 / 2 : ℝ) * dy.real (setOfNode s.toNode))
      (_ : ∀ s : t.NonLeaf, dy.real (setOfNode s.rightChild) =
        (1 / 2 : ℝ) * dy.real (setOfNode s.toNode))
      (u : t.Node),
      dy.real (setOfNode u) = (1 / 2 : ℝ) ^ u.depth * dy.real (setOfNode .root)
  | _, _, _, _, _, .root => by simp
  | .node _ _, setOfNode, dy, hL, hR, .left u => by
    have ih := dy_real_setOfNode_aux (fun x ↦ setOfNode (.left x)) dy
      (fun s ↦ hL (.left s)) (fun s ↦ hR (.left s)) u
    have hrootL := hL .root
    rw [DyadicTree.NonLeaf.leftChild_root, DyadicTree.NonLeaf.toNode_root] at hrootL
    rw [DyadicTree.Node.depth_left, ih, hrootL, pow_succ']
    ring
  | .node _ _, setOfNode, dy, hL, hR, .right u => by
    have ih := dy_real_setOfNode_aux (fun x ↦ setOfNode (.right x)) dy
      (fun s ↦ hL (.right s)) (fun s ↦ hR (.right s)) u
    have hrootR := hR .root
    rw [DyadicTree.NonLeaf.rightChild_root, DyadicTree.NonLeaf.toNode_root] at hrootR
    rw [DyadicTree.Node.depth_right, ih, hrootR, pow_succ']
    ring

/-- The naive measure of a node $u$ at depth $d(u)$ equals $2^{-d(u)}$. -/
theorem dy_real_setOfNode (u : t.Node) :
    D.dy.real (D.setOfNode u) = (1 / 2 : ℝ) ^ u.depth := by
  have h := dy_real_setOfNode_aux D.setOfNode D.dy D.dy_real_leftChild D.dy_real_rightChild u
  rw [D.dy_real_root, mul_one] at h
  exact h

/-- The naive measure of every leaf set `v` equals $2^{-d(v)}$. -/
theorem dy_real_leafSet (v : t.Leaf) :
    D.dy.real (D.leafSet v) = (1 / 2 : ℝ) ^ v.depth := by
  rw [D.leafSet_def, D.dy_real_setOfNode, DyadicTree.Leaf.toNode_depth]

/-- Every dyadic node set $S \in B$ is the union of the leaf sets in its subtree. -/
theorem setOfNode_eq_biUnion_subtreeLeaves (u : t.Node) :
    D.setOfNode u = ⋃ v ∈ u.subtreeLeaves, D.leafSet v := by
  simpa [D.leafSet_def] using
    setOfNode_eq_biUnion_subtreeLeaves_aux D.setOfNode D.setOfNode_toNode_eq_union u

/-- Subtree containment: if `u.IsDescendant w`, then `D.setOfNode w ⊆ D.setOfNode u`. -/
theorem setOfNode_subset_of_isDescendant {u w : t.Node} (h : u.IsDescendant w) :
    D.setOfNode w ⊆ D.setOfNode u := by
  rw [D.setOfNode_eq_biUnion_subtreeLeaves w, D.setOfNode_eq_biUnion_subtreeLeaves u]
  exact Set.biUnion_subset_biUnion_left (DyadicTree.Node.subtreeLeaves_subset_of_isDescendant h)

/-- Every dyadic node set is contained in the root set $X$. -/
theorem setOfNode_subset_rootSet (u : t.Node) : D.setOfNode u ⊆ D.rootSet :=
  D.setOfNode_subset_of_isDescendant (DyadicTree.Node.isDescendant_root u)

/-- Distinct leaf nodes correspond to disjoint subsets of $\alpha$. -/
theorem disjoint_leafSet {v w : t.Leaf} (hvw : v ≠ w) :
    Disjoint (D.leafSet v) (D.leafSet w) := by
  simpa [D.leafSet_def] using
    disjoint_leafSet_aux D.setOfNode D.disjoint_children D.setOfNode_toNode_eq_union hvw

/-- The real measure of a node $u$ equals the sum of the real measures of the leaf sets in its
subtree, for any measure $\mu$ finite on $X = D.\mathrm{rootSet}$. -/
theorem measureReal_setOfNode_eq_sum_subtreeLeaves (μ : Measure α)
    (hμ : μ D.rootSet ≠ ⊤ := by finiteness) (u : t.Node) :
    μ.real (D.setOfNode u) = ∑ v ∈ u.subtreeLeaves, μ.real (D.leafSet v) := by
  rw [D.setOfNode_eq_biUnion_subtreeLeaves u]
  exact measureReal_biUnion_finset
    (fun v _ w _ hvw ↦ D.disjoint_leafSet hvw)
    (fun v _ ↦ by rw [D.leafSet_def]; exact D.measurableSet_setOfNode _)
    (fun v _ ↦ ne_top_of_le_ne_top hμ (measure_mono (D.setOfNode_subset_rootSet v.toNode)))

/-- On each leaf set `D.leafSet v`, the product density equals
`DyadicTree.leafDensityFactor a v`. -/
theorem productDensity_eq_leafDensityFactor (a : t.NonLeaf → ℝ) (v : t.Leaf) {x : α}
    (hx : x ∈ D.leafSet v) :
    D.productDensity a x = DyadicTree.leafDensityFactor a v := by
  rw [D.productDensity_def]
  simp_rw [D.haar_def]
  exact productDensity_eq_leafDensityFactor_aux D.setOfNode D.disjoint_children
    D.setOfNode_toNode_eq_union a v x hx

/-- Measurability of the product density `D.productDensity a`. -/
@[fun_prop] theorem measurable_productDensity (a : t.NonLeaf → ℝ) :
    Measurable (D.productDensity a) := by
  have hdef : D.productDensity a = fun x ↦ ∏ s : t.NonLeaf, (1 + a s * D.haar s x) :=
    funext fun x ↦ D.productDensity_def a x
  rw [hdef]
  refine Finset.measurable_prod Finset.univ fun s _ ↦ ?_
  have hhaar : D.haar s =
      haarLike (D.setOfNode s.leftChild) (D.setOfNode s.rightChild) :=
    funext fun x ↦ D.haar_def s x
  rw [hhaar]
  exact measurable_const.add (measurable_const.mul
    (measurable_haarLike (D.measurableSet_setOfNode _) (D.measurableSet_setOfNode _)))

/-- When $a_S \in [-1, 1]$ for all $S \in B_n$, the product density is everywhere non-negative. -/
theorem productDensity_nonneg {a : t.NonLeaf → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) (x : α) :
    0 ≤ D.productDensity a x := by
  rw [D.productDensity_def]
  exact Finset.prod_nonneg fun s _ ↦ by
    rw [D.haar_def]
    exact one_add_mul_haarLike_nonneg (D.disjoint_children s) (ha s) x

/-- When $a_S \in [-1, 1]$ for all $S \in B_n$, the product density is bounded above by
$2^{|B_n|}$. -/
theorem productDensity_le_two_pow {a : t.NonLeaf → ℝ}
    (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) (x : α) :
    D.productDensity a x ≤ (2 : ℝ) ^ Fintype.card t.NonLeaf := by
  rw [D.productDensity_def, ← Finset.card_univ]
  induction (Finset.univ : Finset t.NonLeaf) using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, pow_succ']
    have h0 : 0 ≤ 1 + a s * D.haar s x := by
      rw [D.haar_def]
      exact one_add_mul_haarLike_nonneg (D.disjoint_children s) (ha s) x
    have h2 : 1 + a s * D.haar s x ≤ 2 := by
      rw [D.haar_def]
      have habs := abs_haarLike_le_one (D.disjoint_children s) x
      have has := ha s
      rw [abs_le] at habs
      nlinarith [has.1, has.2, habs.1, habs.2]
    have hprod_nn : 0 ≤ ∏ r ∈ S, (1 + a r * D.haar r x) :=
      Finset.prod_nonneg fun r _ ↦ by
        rw [D.haar_def]
        exact one_add_mul_haarLike_nonneg (D.disjoint_children r) (ha r) x
    nlinarith

/-- For $m_0 \ge 0$ and $a_S \in [-1, 1]$, `D.productMeasure m₀ a` is a finite measure. -/
theorem isFiniteMeasure_productMeasure {m₀ : ℝ} (hm₀ : 0 ≤ m₀) {a : t.NonLeaf → ℝ}
    (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) :
    IsFiniteMeasure (D.productMeasure m₀ a) := by
  constructor
  rw [D.productMeasure_def, withDensity_apply _ MeasurableSet.univ]
  have hle : ∀ x,
      ENNReal.ofReal (m₀ * D.productDensity a x) ≤
        ENNReal.ofReal (m₀ * (2 : ℝ) ^ Fintype.card t.NonLeaf) := fun x ↦
    ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (D.productDensity_le_two_pow ha x) hm₀)
  refine (lintegral_mono hle).trans_lt ?_
  rw [Measure.restrict_univ, lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top D.dy Set.univ)

/-- The integral of $m_0 \prod_{S \in B_n} (1 + a_S h_S)$ over a leaf set `D.leafSet v`
equals $m_0 \cdot 2^{-d(v)} \cdot \mathrm{leafDensityFactor}(a, v)$. -/
theorem setIntegral_leafSet_productDensity (m₀ : ℝ) (a : t.NonLeaf → ℝ) (v : t.Leaf) :
    (∫ x in D.leafSet v, m₀ * D.productDensity a x ∂D.dy) =
      m₀ * ((1 / 2 : ℝ) ^ v.depth * DyadicTree.leafDensityFactor a v) := by
  have hmeas : MeasurableSet (D.leafSet v) := by
    rw [D.leafSet_def]; exact D.measurableSet_setOfNode _
  have hcongr :
      (∫ x in D.leafSet v, m₀ * D.productDensity a x ∂D.dy) =
        ∫ _x in D.leafSet v, m₀ * DyadicTree.leafDensityFactor a v ∂D.dy :=
    setIntegral_congr_fun hmeas fun x hx ↦ by
      rw [D.productDensity_eq_leafDensityFactor a v hx]
  rw [hcongr, setIntegral_const, smul_eq_mul, D.dy_real_leafSet v]
  ring

/-- The integral of $m_0 \prod_{S \in B_n} (1 + a_S h_S)$ over any dyadic set `D.setOfNode u`
equals $m_0 \cdot \mathrm{nodeWeight}(a, u)$. -/
theorem setIntegral_setOfNode_productDensity {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    {a : t.NonLeaf → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) (u : t.Node) :
    (∫ x in D.setOfNode u, m₀ * D.productDensity a x ∂D.dy) =
      m₀ * DyadicTree.nodeWeight a u := by
  have hint : Integrable (fun x ↦ m₀ * D.productDensity a x) D.dy := by
    refine Integrable.of_bound
      (measurable_const.mul (D.measurable_productDensity a)).aestronglyMeasurable
      (m₀ * (2 : ℝ) ^ Fintype.card t.NonLeaf) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm₀ (D.productDensity_nonneg ha x))]
    exact mul_le_mul_of_nonneg_left (D.productDensity_le_two_pow ha x) hm₀
  rw [D.setOfNode_eq_biUnion_subtreeLeaves u,
    integral_biUnion_finset u.subtreeLeaves
      (fun v _ ↦ by rw [D.leafSet_def]; exact D.measurableSet_setOfNode _)
      (fun v _ w _ hvw ↦ D.disjoint_leafSet hvw)
      (fun v _ ↦ hint.integrableOn),
    Finset.sum_congr rfl fun v _ ↦ D.setIntegral_leafSet_productDensity m₀ a v,
    ← Finset.mul_sum, DyadicTree.sum_leafDensityFactor_subtreeLeaves]

/-- The product measure $\mu = m_0 \prod_{S \in B_n} (1 + a_S h_S)\,dy$ assigns real measure
$m_0 \cdot \mathrm{nodeWeight}(a, u)$ to every dyadic set $u \in B$. -/
theorem productMeasure_real_setOfNode {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    {a : t.NonLeaf → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) (u : t.Node) :
    (D.productMeasure m₀ a).real (D.setOfNode u) = m₀ * DyadicTree.nodeWeight a u := by
  have hfin : IsFiniteMeasure (D.productMeasure m₀ a) := D.isFiniteMeasure_productMeasure hm₀ ha
  rw [D.productMeasure_def, measureReal_def,
    withDensity_apply _ (D.measurableSet_setOfNode u),
    ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg hm₀ (D.productDensity_nonneg ha x))
      (measurable_const.mul (D.measurable_productDensity a)).aestronglyMeasurable,
    D.setIntegral_setOfNode_productDensity hm₀ ha u]

/-- The product measure assigns root mass $m_0$ to $X = D.\mathrm{rootSet}$. -/
@[simp] theorem productMeasure_real_rootSet {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    {a : t.NonLeaf → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) :
    (D.productMeasure m₀ a).real D.rootSet = m₀ := by
  rw [D.rootSet_def, D.productMeasure_real_setOfNode hm₀ ha .root, DyadicTree.nodeWeight_root,
    mul_one]

/-- Left-child halving relation for the product measure. -/
theorem productMeasure_real_leftChild {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    {a : t.NonLeaf → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) (s : t.NonLeaf) :
    (D.productMeasure m₀ a).real (D.setOfNode s.leftChild) =
      (1 / 2 : ℝ) * (1 + a s) * (D.productMeasure m₀ a).real (D.setOfNode s.toNode) := by
  rw [D.productMeasure_real_setOfNode hm₀ ha s.leftChild,
    D.productMeasure_real_setOfNode hm₀ ha s.toNode, DyadicTree.nodeWeight_leftChild]
  ring

/-- Right-child halving relation for the product measure. -/
theorem productMeasure_real_rightChild {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    {a : t.NonLeaf → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) (s : t.NonLeaf) :
    (D.productMeasure m₀ a).real (D.setOfNode s.rightChild) =
      (1 / 2 : ℝ) * (1 - a s) * (D.productMeasure m₀ a).real (D.setOfNode s.toNode) := by
  rw [D.productMeasure_real_setOfNode hm₀ ha s.rightChild,
    D.productMeasure_real_setOfNode hm₀ ha s.toNode, DyadicTree.nodeWeight_rightChild]
  ring

private lemma measureReal_setOfNode_eq_mul_nodeWeight_aux :
    ∀ {t : DyadicTree} (setOfNode : t.Node → Set α)
      (_ : ∀ u : t.Node, MeasurableSet (setOfNode u))
      (_ : ∀ s : t.NonLeaf, Disjoint (setOfNode s.leftChild) (setOfNode s.rightChild))
      (_ : ∀ s : t.NonLeaf, setOfNode s.toNode = setOfNode s.leftChild ∪ setOfNode s.rightChild)
      (μ : Measure α) (_ : μ (setOfNode .root) ≠ ⊤) (u : t.Node),
      μ.real (setOfNode u) =
        μ.real (setOfNode .root) * DyadicTree.nodeWeight
          (fun s ↦ productCoeff μ (setOfNode s.toNode) (setOfNode s.leftChild)
            (setOfNode s.rightChild)) u
  | _, _, _, _, _, μ, _, .root => by
    rw [DyadicTree.nodeWeight_root, mul_one]
  | .node _ _, setOfNode, hmeas, hdisj, hunion, μ, hfin, .left u => by
    have hLfin : μ (setOfNode (.left .root)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hfin (measure_mono ?_)
      have hrt := hunion .root
      rw [DyadicTree.NonLeaf.toNode_root, DyadicTree.NonLeaf.leftChild_root,
        DyadicTree.NonLeaf.rightChild_root] at hrt
      rw [hrt]
      exact Set.subset_union_left
    have ih := measureReal_setOfNode_eq_mul_nodeWeight_aux (fun x ↦ setOfNode (.left x))
      (fun x ↦ hmeas (.left x)) (fun s ↦ hdisj (.left s)) (fun s ↦ hunion (.left s))
      μ hLfin u
    have hmeasR : MeasurableSet (setOfNode (DyadicTree.NonLeaf.root.rightChild)) := by
      simpa using hmeas (.right .root)
    have hrootL := measureReal_left_eq_of_productCoeff μ hmeasR (hdisj .root) (hunion .root) hfin
    rw [DyadicTree.NonLeaf.leftChild_root, DyadicTree.NonLeaf.rightChild_root,
      DyadicTree.NonLeaf.toNode_root] at hrootL
    rw [DyadicTree.nodeWeight_left, ih, hrootL]
    simp only [DyadicTree.NonLeaf.toNode_left, DyadicTree.NonLeaf.leftChild_left,
      DyadicTree.NonLeaf.rightChild_left, DyadicTree.NonLeaf.toNode_root,
      DyadicTree.NonLeaf.leftChild_root, DyadicTree.NonLeaf.rightChild_root]
    ring
  | .node _ _, setOfNode, hmeas, hdisj, hunion, μ, hfin, .right u => by
    have hRfin : μ (setOfNode (.right .root)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hfin (measure_mono ?_)
      have hrt := hunion .root
      rw [DyadicTree.NonLeaf.toNode_root, DyadicTree.NonLeaf.leftChild_root,
        DyadicTree.NonLeaf.rightChild_root] at hrt
      rw [hrt]
      exact Set.subset_union_right
    have ih := measureReal_setOfNode_eq_mul_nodeWeight_aux (fun x ↦ setOfNode (.right x))
      (fun x ↦ hmeas (.right x)) (fun s ↦ hdisj (.right s)) (fun s ↦ hunion (.right s))
      μ hRfin u
    have hmeasR : MeasurableSet (setOfNode (DyadicTree.NonLeaf.root.rightChild)) := by
      simpa using hmeas (.right .root)
    have hrootR := measureReal_right_eq_of_productCoeff μ hmeasR (hdisj .root) (hunion .root) hfin
    rw [DyadicTree.NonLeaf.leftChild_root, DyadicTree.NonLeaf.rightChild_root,
      DyadicTree.NonLeaf.toNode_root] at hrootR
    rw [DyadicTree.nodeWeight_right, ih, hrootR]
    simp only [DyadicTree.NonLeaf.toNode_right, DyadicTree.NonLeaf.leftChild_right,
      DyadicTree.NonLeaf.rightChild_right, DyadicTree.NonLeaf.toNode_root,
      DyadicTree.NonLeaf.leftChild_root, DyadicTree.NonLeaf.rightChild_root]
    ring

/-- For any measure $\mu$ finite on $X = D.\mathrm{rootSet}$, the real measure of any node
$u \in B$ equals $\mu(X) \cdot \mathrm{nodeWeight}(a, u)$, where $a$ are the product coefficients
of $\mu$. -/
theorem measureReal_setOfNode_eq_mul_nodeWeight (μ : Measure α)
    (hμ : μ D.rootSet ≠ ⊤ := by finiteness) (u : t.Node) :
    μ.real (D.setOfNode u) =
      μ.real D.rootSet * DyadicTree.nodeWeight (D.nodeProductCoeff μ) u := by
  have hcoeff :
      (fun s : t.NonLeaf ↦ productCoeff μ (D.setOfNode s.toNode) (D.setOfNode s.leftChild)
        (D.setOfNode s.rightChild)) = D.nodeProductCoeff μ :=
    funext fun s ↦ (D.nodeProductCoeff_def μ s).symm
  have h := measureReal_setOfNode_eq_mul_nodeWeight_aux D.setOfNode D.measurableSet_setOfNode
    D.disjoint_children D.setOfNode_toNode_eq_union μ hμ u
  rw [← D.rootSet_def, hcoeff] at h
  exact h

/-! ### 4. Dyadic Product Formula Representation Theorem -/

/-- **Dyadic Product Formula Representation, Part 1** (Fefferman--Kenig--Pipher 1991 / Ness 2016):
every non-negative measure $\mu$ finite on $X$ satisfies the dyadic product formula representation
$\mu(S) = (\mu(X) \prod_{T \in B_n} (1 + a_T h_T)\,dy)(S)$ for every $S \in B$ (both in
$\mathbb{R}_{\ge 0}^\infty$ and as a $dy$-integral), where $a_T \in [-1, 1]$ are the product
coefficients of $\mu$. -/
theorem dyadic_product_formula_representation (μ : Measure α)
    (hμ : μ D.rootSet ≠ ⊤ := by finiteness) :
    (∀ s : t.NonLeaf, D.nodeProductCoeff μ s ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ u : t.Node,
      μ (D.setOfNode u) =
        (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)) (D.setOfNode u)) ∧
    (∀ u : t.Node,
      μ.real (D.setOfNode u) =
        ∫ x in D.setOfNode u,
          μ.real D.rootSet * D.productDensity (D.nodeProductCoeff μ) x ∂D.dy) := by
  have ha : ∀ s : t.NonLeaf, D.nodeProductCoeff μ s ∈ Set.Icc (-1 : ℝ) 1 := fun s ↦ by
    rw [D.nodeProductCoeff_def]
    have hsfin : μ (D.setOfNode s.toNode) ≠ ⊤ :=
      ne_top_of_le_ne_top hμ (measure_mono (D.setOfNode_subset_rootSet s.toNode))
    exact productCoeff_mem_Icc μ (D.measurableSet_setOfNode s.rightChild)
      (D.disjoint_children s) (D.setOfNode_toNode_eq_union s) hsfin
  have hfin : IsFiniteMeasure (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)) :=
    D.isFiniteMeasure_productMeasure measureReal_nonneg ha
  refine ⟨ha, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hreal :
        μ.real (D.setOfNode u) =
          (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)).real (D.setOfNode u) := by
      rw [D.productMeasure_real_setOfNode measureReal_nonneg ha u,
        D.measureReal_setOfNode_eq_mul_nodeWeight μ hμ u]
    have hμu : μ (D.setOfNode u) ≠ ⊤ :=
      ne_top_of_le_ne_top hμ (measure_mono (D.setOfNode_subset_rootSet u))
    have hpu : (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)) (D.setOfNode u) ≠ ⊤ :=
      measure_ne_top _ _
    rw [measureReal_def, measureReal_def] at hreal
    have hof := congrArg ENNReal.ofReal hreal
    rwa [ENNReal.ofReal_toReal hμu, ENNReal.ofReal_toReal hpu] at hof
  · rw [D.setIntegral_setOfNode_productDensity measureReal_nonneg ha u,
      D.measureReal_setOfNode_eq_mul_nodeWeight μ hμ u]

/-- When a measure $\mu$ is finite on $X$ and supported on $X$ ($\mu(X^c) = 0$), $\mu$ agrees with
its dyadic product measure $\mu(X) \prod_{T \in B_n} (1 + a_T h_T)\,dy$ on **every** set in the
$\sigma$-algebra $\sigma(B) = \sigma(\{S : S \in B\})$ generated by the binary set system. -/
theorem dyadic_product_formula_eqOn_generateFrom (μ : Measure α)
    (hμ_root : μ D.rootSet ≠ ⊤ := by finiteness) (hμ_compl : μ D.rootSetᶜ = 0) :
    ∀ E : Set α, MeasurableSet[MeasurableSpace.generateFrom (Set.range D.setOfNode)] E →
      μ E = (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)) E := by
  have hrep := D.dyadic_product_formula_representation μ hμ_root
  have hfin_prod : IsFiniteMeasure (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)) :=
    D.isFiniteMeasure_productMeasure measureReal_nonneg hrep.1
  have hmeas_compl : MeasurableSet D.rootSetᶜ := by
    rw [D.rootSet_def]
    exact (D.measurableSet_setOfNode .root).compl
  have hfin_μ : IsFiniteMeasure μ := by
    constructor
    rw [← Set.union_compl_self D.rootSet, measure_union disjoint_compl_right hmeas_compl]
    exact ENNReal.add_lt_top.mpr ⟨hμ_root.lt_top, by simp [hμ_compl]⟩
  let C : Set (Set α) := insert ∅ (insert D.rootSetᶜ (Set.range D.leafSet))
  have hC_pi : IsPiSystem C := by
    intro A hA B hB hne
    rcases hA with rfl | rfl | ⟨v, rfl⟩
    · simp at hne
    · rcases hB with rfl | rfl | ⟨w, rfl⟩
      · simp at hne
      · simp only [Set.inter_self]; exact Or.inr (Or.inl rfl)
      · exfalso
        obtain ⟨x, hx1, hx2⟩ := hne
        exact hx1 (D.setOfNode_subset_rootSet w.toNode hx2)
    · rcases hB with rfl | rfl | ⟨w, rfl⟩
      · simp at hne
      · exfalso
        obtain ⟨x, hx1, hx2⟩ := hne
        exact hx2 (D.setOfNode_subset_rootSet v.toNode hx1)
      · by_cases hvw : v = w
        · subst hvw; simp only [Set.inter_self]; exact Or.inr (Or.inr ⟨v, rfl⟩)
        · exfalso
          exact Set.not_disjoint_iff_nonempty_inter.mpr hne (D.disjoint_leafSet hvw)
  have hgen :
      MeasurableSpace.generateFrom (Set.range D.setOfNode) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨u, rfl⟩
      rw [D.setOfNode_eq_biUnion_subtreeLeaves u]
      refine Finset.measurableSet_biUnion _ fun v _ ↦ MeasurableSpace.measurableSet_generateFrom ?_
      exact Or.inr (Or.inr ⟨v, rfl⟩)
    · refine MeasurableSpace.generateFrom_le ?_
      rintro S (rfl | rfl | ⟨v, rfl⟩)
      · exact @MeasurableSet.empty α (MeasurableSpace.generateFrom (Set.range D.setOfNode))
      · rw [D.rootSet_def]
        exact (MeasurableSpace.measurableSet_generateFrom
          (s := Set.range D.setOfNode) ⟨.root, rfl⟩).compl
      · rw [D.leafSet_def]
        exact MeasurableSpace.measurableSet_generateFrom
          (s := Set.range D.setOfNode) ⟨v.toNode, rfl⟩
  have hμν : ∀ S ∈ C,
      μ S = (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)) S := by
    rintro S (rfl | rfl | ⟨v, rfl⟩)
    · simp
    · rw [hμ_compl, D.productMeasure_compl_rootSet]
    · exact hrep.2.1 v.toNode
  have huniv :
      μ Set.univ = (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)) Set.univ := by
    have hroot : μ D.rootSet =
        (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)) D.rootSet := by
      rw [D.rootSet_def]
      exact hrep.2.1 .root
    rw [← Set.union_compl_self D.rootSet,
      measure_union disjoint_compl_right hmeas_compl,
      measure_union disjoint_compl_right hmeas_compl,
      hμ_compl, D.productMeasure_compl_rootSet, hroot]
  intro E hE
  exact ext_on_measurableSpace_of_generate_finite _ C hμν D.generateFrom_setOfNode_le hgen hC_pi
    huniv hE

/-- The product coefficients of any measure finite on $X$ satisfy the boundary subtree
constraints (3a) and (3b). -/
theorem satisfiesBoundaryConstraints_nodeProductCoeff (μ : Measure α)
    (hμ : μ D.rootSet ≠ ⊤ := by finiteness) :
    SatisfiesBoundaryConstraints (D.nodeProductCoeff μ) := by
  rw [satisfiesBoundaryConstraints_iff]
  constructor
  · intro s r has hdesc
    have hsfin : μ (D.setOfNode s.toNode) ≠ ⊤ :=
      ne_top_of_le_ne_top hμ (measure_mono (D.setOfNode_subset_rootSet s.toNode))
    have hR0 : μ.real (D.setOfNode s.rightChild) = 0 := by
      rw [measureReal_right_eq_of_productCoeff μ (D.measurableSet_setOfNode s.rightChild)
        (D.disjoint_children s) (D.setOfNode_toNode_eq_union s) hsfin,
        ← D.nodeProductCoeff_def, has]
      ring
    have hr0 : μ.real (D.setOfNode r.toNode) = 0 :=
      le_antisymm
        ((measureReal_mono (D.setOfNode_subset_of_isDescendant hdesc)
          (ne_top_of_le_ne_top hμ
            (measure_mono (D.setOfNode_subset_rootSet s.rightChild)))).trans_eq hR0)
        measureReal_nonneg
    rw [D.nodeProductCoeff_def]
    exact productCoeff_of_measureReal_eq_zero hr0
  · intro s r has hdesc
    have hsfin : μ (D.setOfNode s.toNode) ≠ ⊤ :=
      ne_top_of_le_ne_top hμ (measure_mono (D.setOfNode_subset_rootSet s.toNode))
    have hL0 : μ.real (D.setOfNode s.leftChild) = 0 := by
      rw [measureReal_left_eq_of_productCoeff μ (D.measurableSet_setOfNode s.rightChild)
        (D.disjoint_children s) (D.setOfNode_toNode_eq_union s) hsfin,
        ← D.nodeProductCoeff_def, has]
      ring
    have hr0 : μ.real (D.setOfNode r.toNode) = 0 :=
      le_antisymm
        ((measureReal_mono (D.setOfNode_subset_of_isDescendant hdesc)
          (ne_top_of_le_ne_top hμ (measure_mono (D.setOfNode_subset_rootSet s.leftChild)))).trans_eq
          hL0)
        measureReal_nonneg
    rw [D.nodeProductCoeff_def]
    exact productCoeff_of_measureReal_eq_zero hr0

/-- **Dyadic Product Formula Representation, Part 2**: any assignment $a_S \in (-1, 1)$ and root
mass $m_0 > 0$ determines a finite measure $\mu = m_0 \prod_{S \in B_n} (1 + a_S h_S)\,dy$ strictly
positive on every set $S \in B$, whose product coefficients equal $a_S$. -/
theorem dyadic_product_formula_of_mem_Ioo {m₀ : ℝ} (hm₀ : 0 < m₀)
    {a : t.NonLeaf → ℝ} (ha : ∀ s, a s ∈ Set.Ioo (-1 : ℝ) 1) :
    let μ := D.productMeasure m₀ a
    μ.real D.rootSet = m₀ ∧
    (∀ u : t.Node, 0 < μ.real (D.setOfNode u)) ∧
    (∀ s : t.NonLeaf, D.nodeProductCoeff μ s = a s) := by
  have haIcc : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1 := fun s ↦ ⟨(ha s).1.le, (ha s).2.le⟩
  have hnw_pos : ∀ u : t.Node, 0 < DyadicTree.nodeWeight a u :=
    DyadicTree.nodeWeight_pos_of_mem_Ioo ha
  have hpos : ∀ u : t.Node, 0 < (D.productMeasure m₀ a).real (D.setOfNode u) := fun u ↦ by
    rw [D.productMeasure_real_setOfNode hm₀.le haIcc u]
    exact mul_pos hm₀ (hnw_pos u)
  refine ⟨D.productMeasure_real_rootSet hm₀.le haIcc, hpos, fun s ↦ ?_⟩
  rw [D.nodeProductCoeff_def]
  symm
  exact productCoeff_unique (hpos s.toNode).ne'
    (D.productMeasure_real_leftChild hm₀.le haIcc s)
    (D.productMeasure_real_rightChild hm₀.le haIcc s)

/-- **Dyadic Product Formula Representation, Part 3**: any assignment $a_S \in [-1, 1]$ and
$m_0 > 0$ determines a non-negative finite measure $\mu = m_0 \prod_{S \in B_n} (1 + a_S h_S)\,dy$,
and the parameters $a_S$ coincide with the product coefficients of $\mu$ if and only if they satisfy
the boundary subtree constraints (3a)--(3b). -/
theorem dyadic_product_formula_of_mem_Icc_iff {m₀ : ℝ} (hm₀ : 0 < m₀)
    {a : t.NonLeaf → ℝ} (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) :
    let μ := D.productMeasure m₀ a
    μ.real D.rootSet = m₀ ∧
    ((∀ s : t.NonLeaf, D.nodeProductCoeff μ s = a s) ↔ SatisfiesBoundaryConstraints a) := by
  refine ⟨D.productMeasure_real_rootSet hm₀.le ha, ?_⟩
  have hcoeff_eq : ∀ r : t.NonLeaf,
      D.nodeProductCoeff (D.productMeasure m₀ a) r = a r ↔
        (DyadicTree.nodeWeight a r.toNode = 0 → a r = 0) := by
    intro r
    by_cases hw : DyadicTree.nodeWeight a r.toNode = 0
    · have hμ0 : (D.productMeasure m₀ a).real (D.setOfNode r.toNode) = 0 := by
        rw [D.productMeasure_real_setOfNode hm₀.le ha r.toNode, hw, mul_zero]
      rw [D.nodeProductCoeff_def, productCoeff_of_measureReal_eq_zero hμ0, eq_comm]
      simp [hw]
    · have hμne : (D.productMeasure m₀ a).real (D.setOfNode r.toNode) ≠ 0 := by
        rw [D.productMeasure_real_setOfNode hm₀.le ha r.toNode]
        exact mul_ne_zero hm₀.ne' hw
      have heq : D.nodeProductCoeff (D.productMeasure m₀ a) r = a r := by
        rw [D.nodeProductCoeff_def]
        exact (productCoeff_unique hμne
          (D.productMeasure_real_leftChild hm₀.le ha r)
          (D.productMeasure_real_rightChild hm₀.le ha r)).symm
      simp [heq, hw]
  simp_rw [hcoeff_eq, DyadicTree.nodeWeight_eq_zero_iff, satisfiesBoundaryConstraints_iff]
  constructor
  · intro h
    refine ⟨fun s r has hdesc ↦ h r ⟨s, Or.inl ⟨has, hdesc⟩⟩,
      fun s r has hdesc ↦ h r ⟨s, Or.inr ⟨has, hdesc⟩⟩⟩
  · rintro ⟨hR, hL⟩ r ⟨s, ⟨has, hdesc⟩ | ⟨has, hdesc⟩⟩
    · exact hR s r has hdesc
    · exact hL s r has hdesc

/-- **Uniqueness of Dyadic Product Formula Parameters** (positive root mass): for any measure
$\mu$ with $\mu(X) > 0$, the product coefficients `D.nodeProductCoeff μ` are the unique parameters
$a : B_n \to [-1, 1]$ satisfying the boundary constraints whose product measure agrees with $\mu$ on
every $S \in B$. -/
theorem dyadic_product_formula_unique (μ : Measure α)
    (hX : 0 < μ.real D.rootSet) {a : t.NonLeaf → ℝ}
    (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) (hbc : SatisfiesBoundaryConstraints a)
    (hrep : ∀ u : t.Node,
      μ.real (D.setOfNode u) = (D.productMeasure (μ.real D.rootSet) a).real (D.setOfNode u)) :
    a = D.nodeProductCoeff μ := by
  have h1 := ((D.dyadic_product_formula_of_mem_Icc_iff hX ha).2).mpr hbc
  funext s
  rw [← h1 s, D.nodeProductCoeff_def, D.nodeProductCoeff_def, productCoeff_def, productCoeff_def,
    hrep s.toNode, hrep s.leftChild, hrep s.rightChild]

/-- When $\mu(X) = 0$ on a measure finite on $X$, every product coefficient vanishes identically. -/
theorem nodeProductCoeff_eq_zero_of_measureReal_rootSet_eq_zero (μ : Measure α)
    (hμ : μ D.rootSet ≠ ⊤ := by finiteness) (hX0 : μ.real D.rootSet = 0) (s : t.NonLeaf) :
    D.nodeProductCoeff μ s = 0 := by
  have hs0 : μ.real (D.setOfNode s.toNode) = 0 :=
    le_antisymm
      ((measureReal_mono (D.setOfNode_subset_rootSet s.toNode) hμ).trans_eq hX0)
      measureReal_nonneg
  rw [D.nodeProductCoeff_def, productCoeff_of_measureReal_eq_zero hs0]

end Core

end DyadicPartition

/-! ### 5. Canonical Unit Interval System, Positive Witnesses, and Sharpness -/

private noncomputable def dyadicIntervalAt : {t : DyadicTree} → ℤ → ℤ → t.Node → Set ℝ
  | _, ℓ, k, .root => dyadicInterval1D ℓ k
  | .node _ _, ℓ, k, .left u => dyadicIntervalAt (ℓ + 1) (2 * k) u
  | .node _ _, ℓ, k, .right u => dyadicIntervalAt (ℓ + 1) (2 * k + 1) u

private lemma dyadicIntervalAt_measurable :
    ∀ {t : DyadicTree} (ℓ k : ℤ) (u : t.Node), MeasurableSet (dyadicIntervalAt ℓ k u)
  | _, ℓ, k, .root => measurableSet_dyadicInterval1D ℓ k
  | .node _ _, ℓ, k, .left u => dyadicIntervalAt_measurable (ℓ + 1) (2 * k) u
  | .node _ _, ℓ, k, .right u => dyadicIntervalAt_measurable (ℓ + 1) (2 * k + 1) u

private lemma dyadicIntervalAt_disjoint :
    ∀ {t : DyadicTree} (ℓ k : ℤ) (s : t.NonLeaf),
      Disjoint (dyadicIntervalAt ℓ k s.leftChild) (dyadicIntervalAt ℓ k s.rightChild)
  | .node _ _, ℓ, k, .root => by
    rw [DyadicTree.NonLeaf.leftChild_root, DyadicTree.NonLeaf.rightChild_root,
      dyadicIntervalAt, dyadicIntervalAt, dyadicIntervalAt, dyadicIntervalAt,
      ← dyadicInterval1DEven_def, ← dyadicInterval1DOdd_def]
    exact disjoint_dyadicInterval1DEven_odd ℓ k
  | .node _ _, ℓ, k, .left s => dyadicIntervalAt_disjoint (ℓ + 1) (2 * k) s
  | .node _ _, ℓ, k, .right s => dyadicIntervalAt_disjoint (ℓ + 1) (2 * k + 1) s

private lemma dyadicIntervalAt_union :
    ∀ {t : DyadicTree} (ℓ k : ℤ) (s : t.NonLeaf),
      dyadicIntervalAt ℓ k s.toNode =
        dyadicIntervalAt ℓ k s.leftChild ∪ dyadicIntervalAt ℓ k s.rightChild
  | .node _ _, ℓ, k, .root => by
    rw [DyadicTree.NonLeaf.toNode_root, DyadicTree.NonLeaf.leftChild_root,
      DyadicTree.NonLeaf.rightChild_root, dyadicIntervalAt, dyadicIntervalAt, dyadicIntervalAt,
      dyadicIntervalAt, dyadicIntervalAt, ← dyadicInterval1DEven_def, ← dyadicInterval1DOdd_def]
    exact dyadicInterval1D_eq_even_union_odd ℓ k
  | .node _ _, ℓ, k, .left s => dyadicIntervalAt_union (ℓ + 1) (2 * k) s
  | .node _ _, ℓ, k, .right s => dyadicIntervalAt_union (ℓ + 1) (2 * k + 1) s

private lemma dyadicIntervalAt_volume_real :
    ∀ {t : DyadicTree} {ℓ k : ℤ} {ℓ₀ : ℕ}, 0 ≤ k → k < (2 : ℤ) ^ ℓ₀ →
      ℓ = (ℓ₀ : ℤ) → ∀ (s : t.NonLeaf) (b : Bool),
      (volume.restrict (Set.Ico (0 : ℝ) 1)).real (dyadicIntervalAt ℓ k (s.child b)) =
        (1 / 2 : ℝ) *
          (volume.restrict (Set.Ico (0 : ℝ) 1)).real (dyadicIntervalAt ℓ k s.toNode)
  | .node _ _, ℓ, k, ℓ₀, hk0, hk, hℓ, .root, b => by
    subst hℓ
    have hsubS : dyadicInterval1D (ℓ₀ : ℤ) k ⊆ Set.Ico (0 : ℝ) 1 :=
      dyadicInterval1D_subset_Ico hk0 hk
    cases b
    · simp only [DyadicTree.NonLeaf.child_false, DyadicTree.NonLeaf.leftChild_root,
        DyadicTree.NonLeaf.toNode_root, dyadicIntervalAt]
      have hsubL : dyadicInterval1D ((ℓ₀ : ℤ) + 1) (2 * k) ⊆ Set.Ico (0 : ℝ) 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using
          dyadicInterval1D_subset_Ico (ℓ := ℓ₀ + 1) (by omega) (by rw [pow_succ']; omega)
      rw [measureReal_restrict_apply (measurableSet_dyadicInterval1D _ _),
        measureReal_restrict_apply (measurableSet_dyadicInterval1D _ _),
        Set.inter_eq_left.mpr hsubL, Set.inter_eq_left.mpr hsubS,
        volume_real_dyadicInterval1D, volume_real_dyadicInterval1D,
        show -((ℓ₀ : ℤ) + 1) = -(ℓ₀ : ℤ) - 1 by ring, zpow_sub₀ two_ne_zero, zpow_one]
      ring
    · simp only [DyadicTree.NonLeaf.child_true, DyadicTree.NonLeaf.rightChild_root,
        DyadicTree.NonLeaf.toNode_root, dyadicIntervalAt]
      have hsubR : dyadicInterval1D ((ℓ₀ : ℤ) + 1) (2 * k + 1) ⊆ Set.Ico (0 : ℝ) 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using
          dyadicInterval1D_subset_Ico (ℓ := ℓ₀ + 1) (by omega) (by rw [pow_succ']; omega)
      rw [measureReal_restrict_apply (measurableSet_dyadicInterval1D _ _),
        measureReal_restrict_apply (measurableSet_dyadicInterval1D _ _),
        Set.inter_eq_left.mpr hsubR, Set.inter_eq_left.mpr hsubS,
        volume_real_dyadicInterval1D, volume_real_dyadicInterval1D,
        show -((ℓ₀ : ℤ) + 1) = -(ℓ₀ : ℤ) - 1 by ring, zpow_sub₀ two_ne_zero, zpow_one]
      ring
  | .node _ _, ℓ, k, ℓ₀, hk0, hk, hℓ, .left s, b => by
    subst hℓ
    have ih := dyadicIntervalAt_volume_real (k := 2 * k) (ℓ₀ := ℓ₀ + 1) (by omega)
      (by rw [pow_succ']; omega) (by push_cast; rfl) s b
    cases b
    · simp only [DyadicTree.NonLeaf.child_false, DyadicTree.NonLeaf.leftChild_left,
        DyadicTree.NonLeaf.toNode_left, dyadicIntervalAt]
      rw [DyadicTree.NonLeaf.child_false] at ih
      exact ih
    · simp only [DyadicTree.NonLeaf.child_true, DyadicTree.NonLeaf.rightChild_left,
        DyadicTree.NonLeaf.toNode_left, dyadicIntervalAt]
      rw [DyadicTree.NonLeaf.child_true] at ih
      exact ih
  | .node _ _, ℓ, k, ℓ₀, hk0, hk, hℓ, .right s, b => by
    subst hℓ
    have ih := dyadicIntervalAt_volume_real (k := 2 * k + 1) (ℓ₀ := ℓ₀ + 1) (by omega)
      (by rw [pow_succ']; omega) (by push_cast; rfl) s b
    cases b
    · simp only [DyadicTree.NonLeaf.child_false, DyadicTree.NonLeaf.leftChild_right,
        DyadicTree.NonLeaf.toNode_right, dyadicIntervalAt]
      rw [DyadicTree.NonLeaf.child_false] at ih
      exact ih
    · simp only [DyadicTree.NonLeaf.child_true, DyadicTree.NonLeaf.rightChild_right,
        DyadicTree.NonLeaf.toNode_right, dyadicIntervalAt]
      rw [DyadicTree.NonLeaf.child_true] at ih
      exact ih

/-- Canonical dyadic set system on $[0, 1) \subset \mathbb{R}$ equipped with restricted Lebesgue
measure `volume.restrict (Set.Ico 0 1)` for any finite full binary tree `t : DyadicTree`. -/
noncomputable def unitIntervalDyadicPartition (t : DyadicTree) : DyadicPartition ℝ t where
  setOfNode := dyadicIntervalAt 0 0
  dy := volume.restrict (Set.Ico (0 : ℝ) 1)
  isFiniteMeasure_dy := by infer_instance
  measurableSet_setOfNode := dyadicIntervalAt_measurable 0 0
  disjoint_children := dyadicIntervalAt_disjoint 0 0
  setOfNode_toNode_eq_union := dyadicIntervalAt_union 0 0
  dy_real_root := by
    have hroot : dyadicIntervalAt (t := t) 0 0 .root = Set.Ico (0 : ℝ) 1 := by
      cases t <;> simp [dyadicIntervalAt, dyadicInterval1D_def]
    rw [hroot, measureReal_restrict_apply measurableSet_Ico, Set.inter_self,
      measureReal_def, Real.volume_Ico]
    norm_num
  dy_compl_root := by
    have hroot : dyadicIntervalAt (t := t) 0 0 .root = Set.Ico (0 : ℝ) 1 := by
      cases t <;> simp [dyadicIntervalAt, dyadicInterval1D_def]
    rw [hroot, Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty]
  dy_real_leftChild s :=
    dyadicIntervalAt_volume_real (ℓ₀ := 0) le_rfl (by norm_num) rfl s false
  dy_real_rightChild s :=
    dyadicIntervalAt_volume_real (ℓ₀ := 0) le_rfl (by norm_num) rfl s true

@[simp] theorem unitIntervalDyadicPartition_rootSet (t : DyadicTree) :
    (unitIntervalDyadicPartition t).rootSet = Set.Ico (0 : ℝ) 1 := by
  rw [DyadicPartition.rootSet_def, unitIntervalDyadicPartition]
  cases t <;> simp [dyadicIntervalAt, dyadicInterval1D_def]

private lemma forall_complete_two {P : (DyadicTree.complete 2).NonLeaf → Prop}
    (h0 : P .root) (hL : P (.left .root)) (hR : P (.right .root)) :
    ∀ s : (DyadicTree.complete 2).NonLeaf, P s
  | .root => h0
  | .left .root => hL
  | .right .root => hR

/-- Positive non-degenerate witness on `[0, 1)` for Part 2: on the depth-$2$ complete tree with
nonzero interior parameters $a_{\mathrm{root}} = 1/2$, $a_L = -1/3$, $a_R = 1/4$, the product
measure gives strictly positive mass to every node and recovers the exact parameters. -/
theorem exists_dyadicProductFormula_strictPos_unitInterval :
    ∃ (a : (DyadicTree.complete 2).NonLeaf → ℝ),
      let D := unitIntervalDyadicPartition (DyadicTree.complete 2)
      let μ := D.productMeasure 2 a
      (∀ s, a s ∈ Set.Ioo (-1 : ℝ) 1) ∧
      μ.real D.rootSet = 2 ∧
      (∀ u, 0 < μ.real (D.setOfNode u)) ∧
      (∀ s, D.nodeProductCoeff μ s = a s) := by
  let a : (DyadicTree.complete 2).NonLeaf → ℝ
    | .root => 1 / 2
    | .left .root => -1 / 3
    | .right .root => 1 / 4
  have h0 : a .root = 1 / 2 := rfl
  have hL : a (.left .root) = -1 / 3 := rfl
  have hR : a (.right .root) = 1 / 4 := rfl
  have ha : ∀ s, a s ∈ Set.Ioo (-1 : ℝ) 1 :=
    forall_complete_two (by rw [h0]; norm_num) (by rw [hL]; norm_num) (by rw [hR]; norm_num)
  refine ⟨a, ha, ?_⟩
  exact (unitIntervalDyadicPartition (DyadicTree.complete 2)).dyadic_product_formula_of_mem_Ioo
    (by norm_num) ha

/-- Sharpness counterexample for Part 3's boundary subtree constraints: on the depth-$2$ tree with
$a_{\mathrm{root}} = 1$, $a_L = 0$, and $a_R = 1/2 \neq 0$, the product measure assigns $0$ to
$R(X)$ and hence assigns product coefficient $0 \neq 1/2$ to $R(X)$. -/
theorem exists_dyadicProductFormula_boundary_counterexample :
    ∃ (a : (DyadicTree.complete 2).NonLeaf → ℝ) (s : (DyadicTree.complete 2).NonLeaf),
      let D := unitIntervalDyadicPartition (DyadicTree.complete 2)
      let μ := D.productMeasure 1 a
      (∀ r, a r ∈ Set.Icc (-1 : ℝ) 1) ∧
      ¬ DyadicPartition.SatisfiesBoundaryConstraints a ∧
      D.nodeProductCoeff μ s ≠ a s := by
  let a : (DyadicTree.complete 2).NonLeaf → ℝ
    | .root => 1
    | .left .root => 0
    | .right .root => 1 / 2
  have h0 : a .root = 1 := rfl
  have hL : a (.left .root) = 0 := rfl
  have hR : a (.right .root) = 1 / 2 := rfl
  have ha : ∀ r, a r ∈ Set.Icc (-1 : ℝ) 1 :=
    forall_complete_two (by rw [h0]; norm_num) (by rw [hL]; norm_num) (by rw [hR]; norm_num)
  have hnot : ¬ DyadicPartition.SatisfiesBoundaryConstraints a := by
    intro hbc
    rw [DyadicPartition.satisfiesBoundaryConstraints_iff] at hbc
    have hdesc : (DyadicTree.NonLeaf.root (l := DyadicTree.complete 1)
        (r := DyadicTree.complete 1)).rightChild.IsDescendant
        ((DyadicTree.NonLeaf.right (DyadicTree.NonLeaf.root (l := DyadicTree.complete 0)
          (r := DyadicTree.complete 0))).toNode) := by
      simp
    have hzero := hbc.1 .root (.right .root) h0 hdesc
    rw [hR] at hzero
    norm_num at hzero
  let rnode : (DyadicTree.complete 2).NonLeaf := .right .root
  refine ⟨a, rnode, ha, hnot, ?_⟩
  let D := unitIntervalDyadicPartition (DyadicTree.complete 2)
  have hmeas0 : (D.productMeasure 1 a).real (D.setOfNode rnode.toNode) = 0 := by
    rw [D.productMeasure_real_setOfNode zero_le_one ha, one_mul, DyadicTree.nodeWeight_eq_zero_iff]
    refine ⟨.root, Or.inl ⟨h0, ?_⟩⟩
    change (DyadicTree.Node.right (l := DyadicTree.complete 1) (r := DyadicTree.complete 1)
      .root).IsDescendant rnode.toNode
    simp [rnode]
  have hc0 : D.nodeProductCoeff (D.productMeasure 1 a) rnode = 0 := by
    rw [D.nodeProductCoeff_def, productCoeff_of_measureReal_eq_zero hmeas0]
  rw [hc0]
  change 0 ≠ a (.right .root)
  rw [hR]
  norm_num

end MeasureTheory
