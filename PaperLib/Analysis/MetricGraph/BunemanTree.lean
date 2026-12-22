module

public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Geometry.Metric.TreeMetric.Buneman

import Mathlib.Data.Finset.Max

/-!
# Buneman's Four-Point Condition, Real-Tree Helly Property, and Finite Metric Tree Realization

This module bridges Buneman's four-point $0$-hyperbolicity condition on pseudometric spaces
(`Metric.SatisfiesFourPointCondition`, defined as `Metric.FourPointCondition`) to the
$\mathbb{R}$-tree and finite `MetricGraph` theory: unique geodesic medians, geodesic convexity of
closed balls, the Helly intersection property, Jung's $1/2$-radius theorem, and finite $1$-Lipschitz
extensions into $\mathbb{R}$-trees (`Metric.IsRealTree`), culminating in Buneman's finite metric
tree realization theorem (`MetricGraph.exists_isMetricTree_vertex_isometry`,
`Metric.satisfiesFourPointCondition_iff_exists_isMetricTree_isometry`,
`Metric.satisfiesFourPointCondition_iff_exists_isRealTree_isometry`) and four-point cycle and
branching-star sharpness witnesses. All results are proved under standard Lean axioms.

## Main declarations

- `Metric.SatisfiesFourPointCondition`, `Metric.satisfiesFourPointCondition_def`,
  `Metric.satisfiesFourPointCondition_iff`, `Metric.satisfiesFourPointCondition_iff_distinct`,
  `Metric.satisfiesFourPointCondition_iff_max_attained_twice`,
  `Metric.IsRealTree.satisfiesFourPointCondition`,
  `Metric.Isometry.satisfiesFourPointCondition`: bridge from `Metric.SatisfiesFourPointCondition`
  to `Metric.FourPointCondition` and equivalences.
- `Metric.IsRealTree.existsUnique_median`,
  `Metric.IsRealTree.nonempty_biInter_of_metricSegment_subset`,
  `Metric.IsRealTree.nonempty_biInter_closedBall`,
  `Metric.IsRealTree.exists_lipschitzWith_one_extension`,
  `Metric.IsRealTree.exists_center_dist_le_half`: medians, Helly property, finite $1$-Lipschitz
  extension, and Jung $1/2$-radius bound on $\mathbb{R}$-trees.
- `MetricGraph.exists_isMetricTree_vertex_isometry`,
  `Metric.satisfiesFourPointCondition_iff_exists_isMetricTree_isometry`,
  `Metric.satisfiesFourPointCondition_iff_exists_isRealTree_isometry`: Buneman's finite metric tree
  and $\mathbb{R}$-tree isometric realization theorems.
- `Metric.exists_four_point_cycle_not_satisfiesFourPointCondition`,
  `Metric.exists_four_point_star_satisfiesFourPointCondition`: four-point cycle obstruction and
  non-collinear branching-star witnesses.

## References

* Franklin Ashworth, Oliver Clarke, Jeffrey Giansiracusa, Jackson Jones, Julio Quijas-Aceves, et
  al., *The phylogenetic rank of a graph*, arXiv:2609.19372 (2026) (source licensed under CC BY
  4.0).
-/

public section

universe u

namespace Metric

/-! ### 1. Buneman's Four-Point Condition -/

/-- A pseudometric space $X$ satisfies *Buneman's four-point condition* ($0$-hyperbolicity) if
every quadruple $s, t, u, v \in X$ satisfies
$\mathrm{dist}(s, t) + \mathrm{dist}(u, v) \le
\max(\mathrm{dist}(s, u) + \mathrm{dist}(t, v), \mathrm{dist}(s, v) + \mathrm{dist}(u, t))$.
Defined via the canonical `Metric.FourPointCondition` carrier. -/
abbrev SatisfiesFourPointCondition (X : Type*) [PseudoMetricSpace X] : Prop :=
  FourPointCondition X

theorem satisfiesFourPointCondition_iff {X : Type*} [PseudoMetricSpace X] :
    SatisfiesFourPointCondition X ↔
      ∀ s t u v : X,
        dist s t + dist u v ≤ max (dist s u + dist t v) (dist s v + dist u t) := by
  rw [SatisfiesFourPointCondition, fourPointCondition_iff]
  refine ⟨fun h s t u v ↦ ?_, fun h s t u v ↦ ?_⟩ <;>
    simpa only [dist_comm u t] using h s t u v

/-- Definitional unfolding of `Metric.SatisfiesFourPointCondition`. -/
theorem satisfiesFourPointCondition_def (X : Type*) [PseudoMetricSpace X] :
    SatisfiesFourPointCondition X =
      ∀ s t u v : X,
        dist s t + dist u v ≤ max (dist s u + dist t v) (dist s v + dist u t) :=
  propext satisfiesFourPointCondition_iff

/-- Buneman's four-point condition holds on $X$ if and only if the symmetric triple of four-point
inequalities holds on every quadruple of pairwise distinct points of $X$. -/
theorem satisfiesFourPointCondition_iff_distinct {X : Type*} [PseudoMetricSpace X] :
    SatisfiesFourPointCondition X ↔
      ∀ ⦃s t u v : X⦄, s ≠ t → s ≠ u → s ≠ v → t ≠ u → t ≠ v → u ≠ v →
        (dist s t + dist u v ≤ max (dist s u + dist t v) (dist s v + dist u t) ∧
         dist s u + dist t v ≤ max (dist s t + dist u v) (dist s v + dist u t) ∧
         dist s v + dist u t ≤ max (dist s t + dist u v) (dist s u + dist t v)) := by
  rw [SatisfiesFourPointCondition, fourPointCondition_iff_distinct]
  refine ⟨fun h s t u v h1 h2 h3 h4 h5 h6 ↦ ?_, fun h s t u v h1 h2 h3 h4 h5 h6 ↦ ?_⟩
  · simpa only [dist_comm u t] using h h1 h2 h3 h4 h5 h6
  · simpa only [dist_comm u t] using h h1 h2 h3 h4 h5 h6

/-- Buneman's characterization of the four-point condition: among the three pairwise distance sums
$\mathrm{dist}(s, t) + \mathrm{dist}(u, v)$, $\mathrm{dist}(s, u) + \mathrm{dist}(t, v)$, and
$\mathrm{dist}(s, v) + \mathrm{dist}(u, t)$ on any four points, the maximum is attained at least
twice. -/
theorem satisfiesFourPointCondition_iff_max_attained_twice {X : Type*} [PseudoMetricSpace X] :
    SatisfiesFourPointCondition X ↔
      ∀ s t u v : X,
        let a := dist s t + dist u v
        let b := dist s u + dist t v
        let c := dist s v + dist u t
        let m := max a (max b c)
        (a = m ∧ b = m) ∨ (a = m ∧ c = m) ∨ (b = m ∧ c = m) := by
  rw [SatisfiesFourPointCondition, fourPointCondition_iff_max_attained_twice]
  refine ⟨fun h s t u v ↦ ?_, fun h s t u v ↦ ?_⟩
  · simpa only [dist_comm u t] using h s t u v
  · simpa only [dist_comm u t] using h s t u v

/-- Every $\mathbb{R}$-tree (`Metric.IsRealTree`) satisfies Buneman's four-point condition. -/
theorem IsRealTree.satisfiesFourPointCondition (T : Type*) [MetricSpace T] [IsRealTree T] :
    SatisfiesFourPointCondition T :=
  IsRealTree.fourPointCondition T

/-- Pullback of `Metric.SatisfiesFourPointCondition` along an isometric embedding $f : X \to Y$. -/
theorem Isometry.satisfiesFourPointCondition {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hY : SatisfiesFourPointCondition Y) {f : X → Y} (hf : Isometry f) :
    SatisfiesFourPointCondition X :=
  hf.fourPointCondition hY

/-! ### 2. Medians, Ball Geodesic Convexity, Helly Property, and Lipschitz Extensions -/

/-- Every triple of points $x, y, z$ in an $\mathbb{R}$-tree $T$ admits a unique *median*
$m \in [x, y]_T \cap [y, z]_T \cap [x, z]_T$. -/
theorem IsRealTree.existsUnique_median {T : Type*} [MetricSpace T] [IsRealTree T] (x y z : T) :
    ∃! m : T, m ∈ metricSegment T x y ∧ m ∈ metricSegment T y z ∧ m ∈ metricSegment T x z := by
  set s : ℝ := (dist x y + dist x z - dist y z) / 2 with hs_def
  have hs : s ∈ Set.Icc (0 : ℝ) (dist x y) :=
    ⟨by linarith [dist_triangle y x z, dist_comm y x, hs_def],
     by linarith [dist_triangle x y z, hs_def]⟩
  let m : T := IsRealTree.pointAtDist x y ⟨s, hs⟩
  have hmxy : m ∈ metricSegment T x y := IsRealTree.pointAtDist_mem_metricSegment x y ⟨s, hs⟩
  have hxm : dist x m = s := IsRealTree.dist_left_pointAtDist x y ⟨s, hs⟩
  have hmy : dist m y = dist x y - s := IsRealTree.dist_pointAtDist_right x y ⟨s, hs⟩
  have hmz_lo : (dist x z + dist y z - dist x y) / 2 ≤ dist m z := by
    linarith [dist_triangle x m z, hs_def]
  have hmz_hi : dist m z ≤ (dist x z + dist y z - dist x y) / 2 := by
    rcases le_max_iff.mp (IsRealTree.four_point_ineq x y m z) with h | h <;>
      linarith [dist_comm y m, hs_def]
  have hmz : dist m z = (dist x z + dist y z - dist x y) / 2 := le_antisymm hmz_hi hmz_lo
  have hmyz : m ∈ metricSegment T y z :=
    mem_metricSegment_iff.mpr (by linarith [dist_comm y m, hs_def])
  have hmxz : m ∈ metricSegment T x z := mem_metricSegment_iff.mpr (by linarith [hs_def])
  refine ⟨m, ⟨hmxy, hmyz, hmxz⟩, fun m' ⟨h1, h2, h3⟩ ↦ ?_⟩
  rw [mem_metricSegment_iff] at h1 h2 h3
  exact IsRealTree.eq_of_mem_metricSegment_of_dist_eq h1 hmxy
    (by linarith [dist_comm y m', hs_def])

/-- Closed balls in an $\mathbb{R}$-tree are geodesically convex: if $u, v \in \overline{B}(c, r)$,
then $[u, v]_T \subseteq \overline{B}(c, r)$. -/
private lemma metricSegment_subset_closedBall {T : Type*} [MetricSpace T] [IsRealTree T]
    {c u v : T} {r : ℝ} (hu : u ∈ closedBall c r) (hv : v ∈ closedBall c r) :
    metricSegment T u v ⊆ closedBall c r := by
  intro z hz; rw [mem_closedBall] at hu hv ⊢
  have hseg := mem_metricSegment_iff.mp hz
  have huz : 0 ≤ dist u z := dist_nonneg; have hzv : 0 ≤ dist z v := dist_nonneg
  rcases le_max_iff.mp (IsRealTree.four_point_ineq u v z c) with h | h <;>
    linarith [dist_comm v z]

private lemma helly_three {T : Type*} [MetricSpace T] [IsRealTree T] {C₀ C₁ C₂ : Set T}
    (h₀ : ∀ u ∈ C₀, ∀ v ∈ C₀, metricSegment T u v ⊆ C₀)
    (h₁ : ∀ u ∈ C₁, ∀ v ∈ C₁, metricSegment T u v ⊆ C₁)
    (h₂ : ∀ u ∈ C₂, ∀ v ∈ C₂, metricSegment T u v ⊆ C₂)
    (h01 : (C₀ ∩ C₁).Nonempty) (h12 : (C₁ ∩ C₂).Nonempty) (h02 : (C₀ ∩ C₂).Nonempty) :
    (C₀ ∩ C₁ ∩ C₂).Nonempty := by
  obtain ⟨x₀₁, hx₀₁₀, hx₀₁₁⟩ := h01
  obtain ⟨x₁₂, hx₁₂₁, hx₁₂₂⟩ := h12
  obtain ⟨x₀₂, hx₀₂₀, hx₀₂₂⟩ := h02
  obtain ⟨m, ⟨hm1, hm2, hm3⟩, -⟩ := IsRealTree.existsUnique_median x₀₁ x₁₂ x₀₂
  exact ⟨m, ⟨h₀ x₀₁ hx₀₁₀ x₀₂ hx₀₂₀ hm3, h₁ x₀₁ hx₀₁₁ x₁₂ hx₁₂₁ hm1⟩,
    h₂ x₁₂ hx₁₂₂ x₀₂ hx₀₂₂ hm2⟩

private lemma helly_fin {T : Type*} [MetricSpace T] [IsRealTree T] :
    ∀ (n : ℕ) (C : Fin (n + 1) → Set T),
      (∀ i, ∀ u ∈ C i, ∀ v ∈ C i, metricSegment T u v ⊆ C i) →
      (∀ i j, (C i ∩ C j).Nonempty) → (⋂ i, C i).Nonempty
  | 0, C, _, hpair => by
    obtain ⟨x, hx, -⟩ := hpair 0 0
    exact ⟨x, Set.mem_iInter.mpr fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ hx⟩
  | k + 1, C, hconv, hpair => by
    let C' : Fin (k + 1) → Set T := Fin.cases (C 0 ∩ C 1) (fun j ↦ C j.succ.succ)
    have hconv' : ∀ i, ∀ u ∈ C' i, ∀ v ∈ C' i, metricSegment T u v ⊆ C' i := fun i ↦
      Fin.cases (fun u hu v hv z hz ↦ ⟨hconv 0 u hu.1 v hv.1 hz, hconv 1 u hu.2 v hv.2 hz⟩)
        (fun j ↦ hconv j.succ.succ) i
    have hpair' : ∀ i₁ i₂, (C' i₁ ∩ C' i₂).Nonempty := fun i₁ i₂ ↦
      Fin.cases
        (Fin.cases (by obtain ⟨x, hx⟩ := hpair 0 1; exact ⟨x, hx, hx⟩)
          (fun j₂ ↦ helly_three (hconv 0) (hconv 1) (hconv j₂.succ.succ)
            (hpair 0 1) (hpair 1 j₂.succ.succ) (hpair 0 j₂.succ.succ)) i₂)
        (fun j₁ ↦ Fin.cases
          (by obtain ⟨x, ⟨hx0, hx1⟩, hxj⟩ := helly_three (hconv 0) (hconv 1) (hconv j₁.succ.succ)
                (hpair 0 1) (hpair 1 j₁.succ.succ) (hpair 0 j₁.succ.succ)
              exact ⟨x, hxj, hx0, hx1⟩)
          (fun j₂ ↦ hpair j₁.succ.succ j₂.succ.succ) i₂) i₁
    obtain ⟨x, hx⟩ := helly_fin k C' hconv' hpair'
    have hx' : ∀ i, x ∈ C' i := Set.mem_iInter.mp hx
    exact ⟨x, Set.mem_iInter.mpr fun m ↦ Fin.cases (hx' 0).1
      (fun m' ↦ Fin.cases (hx' 0).2 (fun j ↦ hx' j.succ) m') m⟩

/-- Helly's theorem for geodesically convex sets in an $\mathbb{R}$-tree: every finite nonempty
family of pairwise intersecting geodesically convex subsets of $T$ has nonempty intersection. -/
theorem IsRealTree.nonempty_biInter_of_metricSegment_subset {T ι : Type*}
    [MetricSpace T] [IsRealTree T] {s : Finset ι} (hs : s.Nonempty) (C : ι → Set T)
    (hconv : ∀ i ∈ s, ∀ u ∈ C i, ∀ v ∈ C i, metricSegment T u v ⊆ C i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, (C i ∩ C j).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty := by
  classical
  have hcard : s.card = s.card - 1 + 1 := (Nat.succ_pred_eq_of_pos hs.card_pos).symm
  let e : Fin (s.card - 1 + 1) ≃ s := (finCongr hcard).symm.trans s.equivFin.symm
  obtain ⟨x, hx⟩ := helly_fin (s.card - 1) (fun k ↦ C (e k).val)
    (fun k ↦ hconv (e k).val (e k).property)
    (fun k₁ k₂ ↦ hpair (e k₁).val (e k₁).property (e k₂).val (e k₂).property)
  exact ⟨x, Set.mem_iInter₂.mpr fun i hi ↦ by
    simpa only [Equiv.apply_symm_apply] using Set.mem_iInter.mp hx (e.symm ⟨i, hi⟩)⟩

/-- Helly property for closed balls in an $\mathbb{R}$-tree: a finite nonempty family of closed
balls $\overline{B}(c_i, r_i)$ with $r_i \ge 0$ and $\mathrm{dist}(c_i, c_j) \le r_i + r_j$ has
nonempty common intersection. -/
theorem IsRealTree.nonempty_biInter_closedBall {T ι : Type*} [MetricSpace T] [IsRealTree T]
    {s : Finset ι} (hs : s.Nonempty) (c : ι → T) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hpair : ∀ i ∈ s, ∀ j ∈ s, dist (c i) (c j) ≤ r i + r j) :
    (⋂ i ∈ s, closedBall (c i) (r i)).Nonempty := by
  refine IsRealTree.nonempty_biInter_of_metricSegment_subset hs (fun i ↦ closedBall (c i) (r i))
    (fun i _ _ hu _ hv ↦ metricSegment_subset_closedBall hu hv) fun i hi j hj ↦ ?_
  let t : ℝ := min (dist (c i) (c j)) (r i)
  have ht : t ∈ Set.Icc (0 : ℝ) (dist (c i) (c j)) :=
    ⟨le_min dist_nonneg (hr i hi), min_le_left _ _⟩
  refine ⟨IsRealTree.pointAtDist (c i) (c j) ⟨t, ht⟩, ?_, ?_⟩
  · rw [mem_closedBall, dist_comm, IsRealTree.dist_left_pointAtDist]; exact min_le_right _ _
  · rw [mem_closedBall, IsRealTree.dist_pointAtDist_right]; dsimp only [t]
    rcases le_total (dist (c i) (c j)) (r i) with hle | hle
    · rw [min_eq_left hle, sub_self]; exact hr j hj
    · rw [min_eq_right hle]; linarith [hpair i hi j hj]

/-- Finite $1$-Lipschitz extension theorem into nonempty $\mathbb{R}$-trees (Kirk): for any finite
pseudometric space $X$, subset $A \subseteq X$, and $1$-Lipschitz map $f : A \to T$ into a
nonempty $\mathbb{R}$-tree $T$, there exists a $1$-Lipschitz extension $g : X \to T$ with
$g(a) = f(a)$ for all $a \in A$. -/
theorem IsRealTree.exists_lipschitzWith_one_extension {X : Type*} [PseudoMetricSpace X]
    [Finite X] {T : Type*} [MetricSpace T] [Nonempty T] [IsRealTree T]
    (A : Set X) {f : A → T} (hf : LipschitzWith 1 f) :
    ∃ g : X → T, LipschitzWith 1 g ∧ ∀ a : A, g a = f a := by
  classical
  cases nonempty_fintype X
  suffices h : ∀ n : ℕ, ∀ (B : Set X) (fB : B → T),
      Nat.card (Bᶜ : Set X) = n → LipschitzWith 1 fB →
      ∃ g : X → T, LipschitzWith 1 g ∧ ∀ b : B, g b = fB b from
    h (Nat.card (Aᶜ : Set X)) A f rfl hf
  intro n; induction n with
  | zero =>
    intro B fB hcard hfB
    have hall : ∀ x : X, x ∈ B := fun x ↦ by
      by_contra hx
      have hpos : 0 < Nat.card (Bᶜ : Set X) := @Nat.card_pos (Bᶜ : Set X) ⟨⟨x, hx⟩⟩ inferInstance
      omega
    refine ⟨fun x ↦ fB ⟨x, hall x⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun _ ↦ rfl⟩
    simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using
      hfB.dist_le_mul ⟨x, hall x⟩ ⟨y, hall y⟩
  | succ k ih =>
    intro B fB hcard hfB
    obtain ⟨⟨x₀, hx₀⟩⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Bᶜ : Set X))).1
    have hfB_dist : ∀ u v : B, dist (fB u) (fB v) ≤ dist (u : X) (v : X) := fun u v ↦ by
      simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using hfB.dist_le_mul u v
    have hy₀ : ∃ y₀ : T, ∀ b : B, dist (fB b) y₀ ≤ dist (b : X) x₀ := by
      by_cases hne : B.Nonempty
      · have : Nonempty B := hne.to_subtype
        obtain ⟨y₀, hy₀⟩ := IsRealTree.nonempty_biInter_closedBall
          (s := (Finset.univ : Finset B)) Finset.univ_nonempty fB
          (fun b ↦ dist (b : X) x₀) (fun _ _ ↦ dist_nonneg)
          (fun u _ v _ ↦ (hfB_dist u v).trans
            (by linarith [dist_triangle (u : X) x₀ (v : X), dist_comm x₀ (v : X)]))
        refine ⟨y₀, fun b ↦ ?_⟩
        have hb := mem_closedBall.mp (Set.mem_iInter₂.mp hy₀ b (Finset.mem_univ b))
        rwa [dist_comm] at hb
      · exact ⟨Classical.arbitrary T, fun b ↦ False.elim (hne ⟨b.val, b.property⟩)⟩
    obtain ⟨y₀, hy₀⟩ := hy₀
    let B' : Set X := insert x₀ B
    let fB' : B' → T :=
        fun z ↦ if hz : z.val = x₀ then y₀ else fB ⟨z.val, z.property.resolve_left hz⟩
    have hcard' : Nat.card (B'ᶜ : Set X) = k := by
      let eCompl : Option (B'ᶜ : Set X) ≃ (Bᶜ : Set X) :=
        { toFun
            | none => ⟨x₀, hx₀⟩
            | some z => ⟨z.val, fun hzB ↦ z.property (Set.mem_insert_of_mem x₀ hzB)⟩
          invFun := fun z ↦ if hzx : z.val = x₀ then none
            else some ⟨z.val, fun hmem ↦ (Set.mem_insert_iff.mp hmem).elim hzx z.property⟩
          left_inv := fun o ↦ by
            cases o with
            | none => simp
            | some z => simp [show z.val ≠ x₀ from fun h ↦ z.property (h ▸ Set.mem_insert x₀ B)]
          right_inv := fun z ↦ by
            by_cases hzx : z.val = x₀
            · simp only [hzx, ↓reduceDIte]; exact Subtype.ext hzx.symm
            · simp [hzx] }
      have h1 := Nat.card_congr eCompl
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard] at h1
      omega
    have hfB' : LipschitzWith 1 fB' := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      simp only [NNReal.coe_one, one_mul, Subtype.dist_eq]
      by_cases hu : u.val = x₀ <;> by_cases hv : v.val = x₀ <;> simp only [fB', hu, hv, ↓reduceDIte]
      · rw [dist_self, dist_self]
      · rw [dist_comm y₀, dist_comm x₀]; exact hy₀ ⟨v.val, v.property.resolve_left hv⟩
      · exact hy₀ ⟨u.val, u.property.resolve_left hu⟩
      · exact hfB_dist ⟨u.val, u.property.resolve_left hu⟩ ⟨v.val, v.property.resolve_left hv⟩
    obtain ⟨g, hg_lip, hg_ext⟩ := ih B' fB' hcard' hfB'
    refine ⟨g, hg_lip, fun b ↦ ?_⟩
    have hne : (b : X) ≠ x₀ := fun h ↦ hx₀ (h ▸ b.property)
    simpa only [fB', hne, ↓reduceDIte] using hg_ext ⟨b.val, Set.mem_insert_of_mem x₀ b.property⟩

/-- Jung's $1/2$-radius theorem for $\mathbb{R}$-trees: every finite nonempty family
$(p_i)_{i \in s}$ in an $\mathbb{R}$-tree $T$ of pairwise distance at most $D \ge 0$ is contained
in a closed ball of radius $D / 2$. -/
theorem IsRealTree.exists_center_dist_le_half {T ι : Type*} [MetricSpace T] [IsRealTree T]
    {s : Finset ι} (hs : s.Nonempty) (p : ι → T) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ D) :
    ∃ c : T, ∀ i ∈ s, dist (p i) c ≤ D / 2 := by
  obtain ⟨c, hc⟩ := IsRealTree.nonempty_biInter_closedBall hs p (fun _ ↦ D / 2)
    (fun _ _ ↦ by linarith) (fun i hi j hj ↦ by linarith [hdiam i hi j hj])
  exact ⟨c, fun i hi ↦ by
    simpa only [dist_comm] using mem_closedBall.mp (Set.mem_iInter₂.mp hc i hi)⟩

end Metric

/-! ### 3. Buneman's Finite Metric Tree Realization Theorem -/

namespace MetricGraph

private lemma exists_fin_tree_of_tree_isometry {X V BEdge : Type} [PseudoMetricSpace X]
    (G : MetricGraph V BEdge Empty) (hG : G.IsMetricTree) (w : X → V)
    (hw : let _ : Fact G.IsPreconnected := ⟨hG.isPreconnected⟩
          let _ : Fact G.HasPosInfEdgeLen := ⟨hG.hasPosInfEdgeLen⟩
          ∀ x y : X, dist (Point.vertex (w x) : G.Point) (.vertex (w y)) = dist x y) :
    ∃ (nV nE : ℕ) (Γ : MetricGraph (Fin nV) (Fin nE) Empty) (hΓ : Γ.IsMetricTree),
      let _ : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
      let _ : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
      ∃ v : X → Fin nV, Isometry (fun x ↦ (Point.vertex (v x) : Γ.Point)) := by
  obtain ⟨Γ, hΓ, ⟨φ⟩⟩ := hG.exists_combIso_fin
  have : Fact G.IsPreconnected := ⟨hG.isPreconnected⟩
  have : Fact G.HasPosInfEdgeLen := ⟨hG.hasPosInfEdgeLen⟩
  have : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
  have : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
  refine ⟨Nat.card V, Nat.card BEdge, Γ, hΓ, fun x ↦ φ.vEquiv.symm (w x),
    Isometry.of_dist_eq fun x y ↦ ?_⟩
  have h1 := φ.toIsometryEquiv.dist_eq (.vertex (φ.vEquiv.symm (w x)))
    (.vertex (φ.vEquiv.symm (w y)))
  simp only [CombIso.toIsometryEquiv_vertex, Equiv.apply_symm_apply] at h1
  exact h1.symm.trans (hw x y)

private lemma exists_attach_nonneg_leaf {V BEdge : Type}
    (G : MetricGraph V BEdge Empty) (hG : G.IsMetricTree)
    (v₀ : V) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ (V' BEdge' : Type) (G' : MetricGraph V' BEdge' Empty) (hG' : G'.IsMetricTree)
      (emb : V → V') (leaf : V'),
      let _ : Fact G.IsPreconnected := ⟨hG.isPreconnected⟩
      let _ : Fact G.HasPosInfEdgeLen := ⟨hG.hasPosInfEdgeLen⟩
      let _ : Fact G'.IsPreconnected := ⟨hG'.isPreconnected⟩
      let _ : Fact G'.HasPosInfEdgeLen := ⟨hG'.hasPosInfEdgeLen⟩
      (∀ u₁ u₂ : V,
        dist (Point.vertex (emb u₁) : G'.Point) (.vertex (emb u₂)) =
          dist (Point.vertex u₁ : G.Point) (.vertex u₂)) ∧
      (∀ u : V,
        dist (Point.vertex (emb u) : G'.Point) (.vertex leaf) =
          dist (Point.vertex u : G.Point) (.vertex v₀) + ℓ) := by
  have : Fact G.IsPreconnected := ⟨hG.isPreconnected⟩
  have : Fact G.HasPosInfEdgeLen := ⟨hG.hasPosInfEdgeLen⟩
  rcases eq_or_lt_of_le hℓ with rfl | hpos
  · exact ⟨V, BEdge, G, hG, id, v₀, fun _ _ ↦ rfl, fun _ ↦ (add_zero _).symm⟩
  · let G' := G.pointedWedgeRayless (segmentGraph ℓ hpos) v₀ false
    have hG' : G'.IsMetricTree :=
      isMetricTree_pointedWedgeRayless v₀ false hG (isMetricTree_segmentGraph ℓ hpos)
    have : Fact G'.IsPreconnected := ⟨hG'.isPreconnected⟩
    have : Fact G'.HasPosInfEdgeLen := ⟨hG'.hasPosInfEdgeLen⟩
    have hinl_eq : ∀ u : V,
        G.pointedWedgeRaylessInl (segmentGraph ℓ hpos) v₀ false (.vertex u) =
          (Point.vertex (.inl u) : G'.Point) := fun _ ↦ rfl
    have hinr_true :
        G.pointedWedgeRaylessInr (segmentGraph ℓ hpos) v₀ false (.vertex true) =
          (Point.vertex (.inr ⟨true, by decide⟩) : G'.Point) := by
      let ψ := G.pointedWedgeRaylessCombIso (segmentGraph ℓ hpos) v₀ false
      apply ψ.pointEquiv.injective
      rw [G.pointedWedgeRaylessInr_def, Equiv.apply_symm_apply, G.pointedWedgeInr_vertex,
        CombIso.pointEquiv_vertex, (G.pointedWedgeRaylessCombIso_def _ v₀ false).1,
        Equiv.refl_apply, wedgeVertexInr_of_ne v₀ (by decide)]
    refine ⟨WedgeVertex V Bool false, BEdge ⊕ PUnit.{1}, G', hG',
      Sum.inl, .inr ⟨true, by decide⟩, fun u₁ u₂ ↦ ?_, fun u ↦ ?_⟩
    · rw [← hinl_eq u₁, ← hinl_eq u₂]
      exact (isometry_pointedWedgeRaylessInl G (segmentGraph ℓ hpos) v₀ false).dist_eq _ _
    · rw [← hinl_eq u, ← hinr_true]
      have hcross := dist_pointedWedgeRaylessInl_pointedWedgeRaylessInr
        G (segmentGraph ℓ hpos) v₀ false (.vertex u) (.vertex true)
      rwa [dist_segmentGraph_false_true ℓ hpos] at hcross

private def IsCherry {X : Type} [PseudoMetricSpace X] (r a b : X) : Prop :=
  Metric.SatisfiesFourPointCondition X ∧ a ≠ r ∧ b ≠ r ∧ a ≠ b ∧
    ∀ x y : X, x ≠ r → y ≠ r → x ≠ y →
      dist x r + dist y r - dist x y ≤ dist a r + dist b r - dist a b

private noncomputable def cherryLenA {X : Type} [PseudoMetricSpace X] (r a b : X) : ℝ :=
  (dist a b + dist a r - dist b r) / 2

private noncomputable def cherryLenB {X : Type} [PseudoMetricSpace X] (r a b : X) : ℝ :=
  (dist a b + dist b r - dist a r) / 2

private lemma isCherry_identities {X : Type} [PseudoMetricSpace X] {r a b : X}
    (hc : IsCherry r a b) :
    0 ≤ cherryLenA r a b ∧ 0 ≤ cherryLenB r a b ∧
      cherryLenA r a b + cherryLenB r a b = dist a b ∧
      ∀ x : X, x ≠ a → x ≠ b →
        dist x a - cherryLenA r a b = dist x b - cherryLenB r a b ∧
          0 ≤ dist x a - cherryLenA r a b := by
  rcases hc with ⟨hX, har, hbr, -, hmax⟩
  have hX4 := Metric.satisfiesFourPointCondition_iff.mp hX
  refine ⟨by simp only [cherryLenA]; linarith [dist_triangle b a r, dist_comm b a],
    by simp only [cherryLenB]; linarith [dist_triangle a b r],
    by simp only [cherryLenA, cherryLenB]; ring, fun x hxa hxb ↦ ?_⟩
  by_cases hxr : x = r
  · subst hxr
    refine ⟨by simp only [cherryLenA, cherryLenB, dist_comm x a, dist_comm x b]; ring, ?_⟩
    simp only [cherryLenA, dist_comm x a]
    linarith [dist_triangle a x b, dist_comm x b]
  · have h1 := hmax x b hxr hbr hxb
    have h2 := hmax x a hxr har hxa
    have heq : dist a r + dist x b = dist b r + dist x a := by
      rcases le_max_iff.mp (hX4 r a x b) with h3a | h3b <;>
        rcases le_max_iff.mp (hX4 r b x a) with h4a | h4b
      · linarith [dist_comm r x, dist_comm r a, dist_comm r b, dist_comm b a]
      · linarith [dist_comm r x, dist_comm r a, dist_comm r b, dist_comm b x]
      · linarith [dist_comm r x, dist_comm r a, dist_comm r b, dist_comm b a]
      · linarith [dist_comm r a, dist_comm r b, dist_comm a x, dist_comm b x]
    refine ⟨by simp only [cherryLenA, cherryLenB]; linarith, ?_⟩
    simp only [cherryLenA]
    linarith [dist_triangle a x b, dist_comm a x]

private structure CherryReduced (X : Type) [PseudoMetricSpace X] (r a b : X)
    (hc : IsCherry r a b) where
  val : {x : X // x ≠ a ∧ x ≠ b} ⊕ Unit

private noncomputable def cherryDist {X : Type} [PseudoMetricSpace X] {r a b : X}
    {hc : IsCherry r a b} : CherryReduced X r a b hc → CherryReduced X r a b hc → ℝ
  | ⟨.inl x⟩, ⟨.inl y⟩ => dist x.val y.val
  | ⟨.inl x⟩, ⟨.inr _⟩ => dist x.val a - cherryLenA r a b
  | ⟨.inr _⟩, ⟨.inl y⟩ => dist y.val a - cherryLenA r a b
  | ⟨.inr _⟩, ⟨.inr _⟩ => 0

private noncomputable instance instPseudoMetricSpaceCherryReduced {X : Type} [PseudoMetricSpace X]
    {r a b : X} {hc : IsCherry r a b} : PseudoMetricSpace (CherryReduced X r a b hc) where
  dist := cherryDist
  dist_self u := by
    rcases u with ⟨x⟩; cases x with | inl x => exact dist_self x.val | inr _ => rfl
  dist_comm u v := by
    rcases u with ⟨x⟩; rcases v with ⟨y⟩; cases x <;> cases y
    exacts [dist_comm _ _, rfl, rfl, rfl]
  dist_triangle u v w := by
    obtain ⟨-, -, hsum, hbr⟩ := isCherry_identities hc
    have hX4 := Metric.satisfiesFourPointCondition_iff.mp hc.1
    rcases u with ⟨x⟩; rcases v with ⟨y⟩; rcases w with ⟨z⟩
    cases x <;> cases y <;> cases z
    · exact dist_triangle _ _ _
    · rename_i x y _
      change dist x.val a - cherryLenA r a b ≤ dist x.val y.val + (dist y.val a - cherryLenA r a b)
      linarith [dist_triangle x.val y.val a]
    · rename_i x _ z
      change dist x.val z.val ≤
          (dist x.val a - cherryLenA r a b) + (dist z.val a - cherryLenA r a b)
      have hx := (hbr x.val x.property.1 x.property.2).1; have hz :=
          (hbr z.val z.property.1 z.property.2).1
      rcases le_max_iff.mp (hX4 x.val z.val a b) with h | h <;> linarith [dist_comm a z.val]
    · rename_i x _ _; exact le_of_eq (add_zero _).symm
    · rename_i _ y z
      change dist z.val a - cherryLenA r a b ≤ (dist y.val a - cherryLenA r a b) + dist y.val z.val
      linarith [dist_triangle z.val y.val a, dist_comm z.val y.val]
    · rename_i _ y _; exact add_nonneg (hbr y.val y.property.1 y.property.2).2
        (hbr y.val y.property.1 y.property.2).2
    · rename_i _ _ z; exact le_of_eq (zero_add _).symm
    · exact le_of_eq (add_zero 0).symm

private lemma satisfiesFourPointCondition_cherryReduced {X : Type} [PseudoMetricSpace X]
    {r a b : X} (hc : IsCherry r a b) :
    Metric.SatisfiesFourPointCondition (CherryReduced X r a b hc) := by
  rw [Metric.satisfiesFourPointCondition_iff_distinct]
  intro s t u v hst hsu hsv htu htv huv
  let φ : CherryReduced X r a b hc → X | ⟨.inl x⟩ => x.val | ⟨.inr _⟩ => a
  let wt : CherryReduced X r a b hc → ℝ | ⟨.inl _⟩ => 0 | ⟨.inr _⟩ => cherryLenA r a b
  have hshift : ∀ {p q : CherryReduced X r a b hc}, p ≠ q →
      dist p q + wt p + wt q = dist (φ p) (φ q) := by
    intro p q hpq; rcases p with ⟨x⟩; rcases q with ⟨y⟩; cases x <;> cases y
    · rename_i x y; change dist x.val y.val + 0 + 0 = dist x.val y.val; ring
    · rename_i x _; change dist x.val a - cherryLenA r a b + 0 + cherryLenA r a b =
        dist x.val a; ring
    · rename_i _ y; change dist y.val a - cherryLenA r a b + cherryLenA r a b + 0 = dist a y.val
      rw [dist_comm a y.val]; ring
    · rename_i u₁ u₂; cases u₁; cases u₂; exact False.elim (hpq rfl)
  have hst' := hshift hst; have huv' := hshift huv
  have hsu' := hshift hsu; have htv' := hshift htv
  have hsv' := hshift hsv; have hut' := hshift htu.symm
  have h3 := Metric.satisfiesFourPointCondition_iff.mp hc.1
  refine ⟨?_, ?_, ?_⟩
  · rcases le_max_iff.mp (h3 (φ s) (φ t) (φ u) (φ v)) with h | h
    exacts [le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)]
  · rcases le_max_iff.mp (h3 (φ s) (φ u) (φ t) (φ v)) with h | h
    exacts [le_max_of_le_left (by linarith [dist_comm (φ t) (φ u)]),
      le_max_of_le_right (by linarith [dist_comm (φ t) (φ u)])]
  · rcases le_max_iff.mp (h3 (φ s) (φ v) (φ u) (φ t)) with h | h
    exacts [le_max_of_le_right (by linarith [dist_comm (φ v) (φ t)]),
      le_max_of_le_left (by linarith)]

private lemma exists_isMetricTree_vertex_isometry_aux :
    ∀ n : ℕ, ∀ (X : Type) [PseudoMetricSpace X] [Fintype X],
      Fintype.card X = n → Metric.SatisfiesFourPointCondition X →
      ∃ (nV nE : ℕ) (Γ : MetricGraph (Fin nV) (Fin nE) Empty) (hΓ : Γ.IsMetricTree),
        let _ : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
        let _ : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
        ∃ v : X → Fin nV, Isometry (fun x ↦ (Point.vertex (v x) : Γ.Point)) := by
  intro n; refine Nat.strong_induction_on n fun n ih X _ _ hcard hX ↦ ?_
  classical
  by_cases hdup : ∃ a b : X, a ≠ b ∧ dist a b = 0
  · obtain ⟨a, b, hab, hd0⟩ := hdup
    let Y := {x : X // x ≠ b}
    have hcardY : Fintype.card Y < n := by
      have h1 : Fintype.card Y = Fintype.card X - Fintype.card {x : X // x = b} :=
        Fintype.card_subtype_compl (fun x : X ↦ x = b)
      have h2 : Fintype.card {x : X // x = b} = 1 := Fintype.card_unique
      have hpos : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨b⟩
      omega
    have hY4 : Metric.SatisfiesFourPointCondition Y :=
      Metric.Isometry.satisfiesFourPointCondition hX (Isometry.of_dist_eq fun _ _ ↦ rfl)
    obtain ⟨nV, nE, Γ, hΓ, vY, hvY⟩ := ih (Fintype.card Y) hcardY Y rfl hY4
    let _ : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
    let _ : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
    have hd_eq : ∀ z : X, dist z b = dist z a := fun z ↦
      le_antisymm (by linarith [dist_triangle z a b])
        (by linarith [dist_triangle z b a, dist_comm b a])
    let v : X → Fin nV := fun x ↦ if hx : x = b then vY ⟨a, hab⟩ else vY ⟨x, hx⟩
    refine ⟨nV, nE, Γ, hΓ, v, Isometry.of_dist_eq fun x y ↦ ?_⟩
    by_cases hx : x = b <;> by_cases hy : y = b <;> simp only [v, hx, hy, ↓reduceDIte]
    · rw [dist_self, dist_self]
    · rw [hvY.dist_eq ⟨a, hab⟩ ⟨y, hy⟩]; change dist a y = dist b y
      rw [dist_comm a y, dist_comm b y, hd_eq y]
    · rw [hvY.dist_eq ⟨x, hx⟩ ⟨a, hab⟩]; exact (hd_eq x).symm
    · exact hvY.dist_eq ⟨x, hx⟩ ⟨y, hy⟩
  · push Not at hdup
    have hpos_dist : ∀ x y : X, x ≠ y → 0 < dist x y := fun x y hne ↦
      lt_of_le_of_ne dist_nonneg (hdup x y hne).symm
    by_cases hn1 : n ≤ 1
    · have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn1)
      exact exists_fin_tree_of_tree_isometry trivialTree isMetricTree_trivialTree (fun _ ↦ ())
        fun x y ↦ by rw [hsub.elim x y, dist_self, dist_self]
    · by_cases hn2 : n = 2
      · let e : Fin 2 ≃ X := ((Fintype.equivFin X).trans (finCongr (hcard.trans hn2))).symm
        let x₀ : X := e 0; let x₁ : X := e 1
        have hx01 : x₀ ≠ x₁ := fun h ↦ Fin.zero_ne_one (e.injective h)
        have hL : 0 < dist x₀ x₁ := hpos_dist x₀ x₁ hx01
        let w : X → Bool := fun x ↦ if x = x₀ then false else true
        have hexh : ∀ x : X, x = x₀ ∨ x = x₁ := fun x ↦ by
          rcases heq : e.symm x with ⟨k, hk⟩
          have hx : x = e ⟨k, hk⟩ := by simpa using congrArg e heq
          have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl
          exacts [Or.inl hx, Or.inr hx]
        refine exists_fin_tree_of_tree_isometry (segmentGraph (dist x₀ x₁) hL)
          (isMetricTree_segmentGraph (dist x₀ x₁) hL) w fun x y ↦ ?_
        rcases hexh x with rfl | rfl <;> rcases hexh y with rfl | rfl
        · simp [w]
        · simp [w, hx01.symm, dist_segmentGraph_false_true]
        · rw [dist_comm, dist_comm x₁ x₀]; simp [w, hx01.symm, dist_segmentGraph_false_true]
        · simp [w, hx01.symm]
      · have hn3 : 3 ≤ n := by omega
        obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
        let S : Finset (X × X) :=
          Finset.univ.filter fun p : X × X ↦ p.1 ≠ r ∧ p.2 ≠ r ∧ p.1 ≠ p.2
        have hS_ne : S.Nonempty := by
          have hcard_er : 1 < (Finset.univ.erase r).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcard]; omega
          obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hcard_er
          exact ⟨(u, w), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.ne_of_mem_erase hu, Finset.ne_of_mem_erase hw, huw⟩⟩
        obtain ⟨⟨a, b⟩, habS, hmaxS⟩ :=
          Finset.exists_max_image S (fun p : X × X ↦ dist p.1 r + dist p.2 r - dist p.1 p.2) hS_ne
        rcases (Finset.mem_filter.mp habS).2 with ⟨har, hbr, hab⟩
        have hc : IsCherry r a b := ⟨hX, har, hbr, hab, fun x y hxr hyr hxy ↦
          hmaxS (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr, hyr, hxy⟩)⟩
        obtain ⟨hℓa, hℓb, hℓsum, hbr_id⟩ := isCherry_identities hc
        let eZ : ({x : X // x ≠ a ∧ x ≠ b} ⊕ Unit) ≃ CherryReduced X r a b hc :=
          ⟨CherryReduced.mk, CherryReduced.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
        let instFT : Fintype (CherryReduced X r a b hc) := Fintype.ofEquiv _ eZ
        have hcardZ : @Fintype.card (CherryReduced X r a b hc) instFT < n := by
          have eX : ({x : X // x ≠ a ∧ x ≠ b} ⊕ Bool) ≃ X :=
            { toFun := Sum.elim Subtype.val (fun s ↦ if s then b else a)
              invFun := fun x ↦
                if hxa : x = a then .inr false
                else if hxb : x = b then .inr true else .inl ⟨x, hxa, hxb⟩
              left_inv := fun z ↦ by
                rcases z with x | s; · simp [x.property.1, x.property.2]
                · cases s <;> simp [hab.symm]
              right_inv := fun x ↦ by
                by_cases hxa : x = a; · subst hxa; simp
                · by_cases hxb : x = b; · subst hxb; simp [hxa]
                  · simp [hxa, hxb] }
          have hcX := Fintype.card_congr eX
          rw [Fintype.card_sum, Fintype.card_bool, hcard] at hcX
          have hcZ : @Fintype.card (CherryReduced X r a b hc) instFT =
              Fintype.card {x : X // x ≠ a ∧ x ≠ b} + 1 := by
            rw [← Fintype.card_congr eZ, Fintype.card_sum, Fintype.card_unit]
          omega
        obtain ⟨nV', nE', Γ', hΓ', v', hv'⟩ :=
          @ih (@Fintype.card (CherryReduced X r a b hc) instFT) hcardZ
            (CherryReduced X r a b hc) _ instFT rfl (satisfiesFourPointCondition_cherryReduced hc)
        let _ : Fact Γ'.IsPreconnected := ⟨hΓ'.isPreconnected⟩
        let _ : Fact Γ'.HasPosInfEdgeLen := ⟨hΓ'.hasPosInfEdgeLen⟩
        let p₀ : Fin nV' := v' ⟨.inr ()⟩
        obtain ⟨V₁, E₁, G₁, hG₁, emb₁, va₁, hemb₁, hva₁⟩ :=
          exists_attach_nonneg_leaf Γ' hΓ' p₀ hℓa
        let _ : Fact G₁.IsPreconnected := ⟨hG₁.isPreconnected⟩
        let _ : Fact G₁.HasPosInfEdgeLen := ⟨hG₁.hasPosInfEdgeLen⟩
        obtain ⟨V₂, E₂, G₂, hG₂, emb₂, vb₂, hemb₂, hvb₂⟩ :=
          exists_attach_nonneg_leaf G₁ hG₁ (emb₁ p₀) hℓb
        let _ : Fact G₂.IsPreconnected := ⟨hG₂.isPreconnected⟩
        let _ : Fact G₂.HasPosInfEdgeLen := ⟨hG₂.hasPosInfEdgeLen⟩
        let w : X → V₂ := fun x ↦
          if hxa : x = a then emb₂ va₁
          else if hxb : x = b then vb₂ else emb₂ (emb₁ (v' ⟨.inl ⟨x, hxa, hxb⟩⟩))
        have hdist_rest_a : ∀ (x : X) (hxa : x ≠ a) (hxb : x ≠ b),
            dist (Point.vertex (emb₂ (emb₁ (v' ⟨.inl ⟨x, hxa, hxb⟩⟩))) : G₂.Point)
              (.vertex (emb₂ va₁)) = dist x a := fun x hxa hxb ↦ by
          rw [hemb₂, hva₁, hv'.dist_eq ⟨.inl ⟨x, hxa, hxb⟩⟩ ⟨.inr ()⟩]
          change dist x a - cherryLenA r a b + cherryLenA r a b = dist x a; ring
        have hdist_rest_b : ∀ (x : X) (hxa : x ≠ a) (hxb : x ≠ b),
            dist (Point.vertex (emb₂ (emb₁ (v' ⟨.inl ⟨x, hxa, hxb⟩⟩))) : G₂.Point)
              (.vertex vb₂) = dist x b := fun x hxa hxb ↦ by
          rw [hvb₂, hemb₁, hv'.dist_eq ⟨.inl ⟨x, hxa, hxb⟩⟩ ⟨.inr ()⟩]
          change dist x a - cherryLenA r a b + cherryLenB r a b = dist x b
          linarith [(hbr_id x hxa hxb).1]
        have hdist_ab :
            dist (Point.vertex (emb₂ va₁) : G₂.Point) (.vertex vb₂) = dist a b := by
          rw [hvb₂, dist_comm (Point.vertex va₁ : G₁.Point), hva₁ p₀, dist_self, zero_add, hℓsum]
        refine exists_fin_tree_of_tree_isometry G₂ hG₂ w fun x y ↦ ?_
        by_cases hxa : x = a
        · subst hxa
          by_cases hya : y = x; · subst hya; simp [w]
          · by_cases hyb : y = b
            · subst hyb; simp only [w, hya, ↓reduceDIte]; exact hdist_ab
            · simp only [w, ↓reduceDIte, hya, hyb]
              rw [dist_comm, hdist_rest_a y hya hyb, dist_comm]
        · by_cases hxb : x = b
          · subst hxb
            by_cases hya : y = a
            · subst hya; simp only [w, hxa, ↓reduceDIte]; rw [dist_comm, hdist_ab, dist_comm]
            · by_cases hyb : y = x; · subst hyb; simp [w, hxa]
              · simp only [w, hxa, ↓reduceDIte, hya, hyb]
                rw [dist_comm, hdist_rest_b y hya hyb, dist_comm]
          · by_cases hya : y = a
            · subst hya; simp only [w, hxa, hxb, ↓reduceDIte]; exact hdist_rest_a x hxa hxb
            · by_cases hyb : y = b
              · subst hyb; simp only [w, hxa, hxb, ↓reduceDIte, hya]; exact hdist_rest_b x hxa hxb
              · simp only [w, hxa, hxb, hya, hyb, ↓reduceDIte]
                rw [hemb₂, hemb₁, hv'.dist_eq ⟨.inl ⟨x, hxa, hxb⟩⟩ ⟨.inl ⟨y, hya, hyb⟩⟩]; rfl

private structure FinCopy {X : Type u} (n : ℕ) (e : Fin n ≃ X) where
  idx : Fin n

private noncomputable instance instPseudoMetricSpaceFinCopy {X : Type u} [PseudoMetricSpace X]
    {n : ℕ} {e : Fin n ≃ X} : PseudoMetricSpace (FinCopy n e) where
  dist p q := dist (e p.idx) (e q.idx)
  dist_self p := dist_self (e p.idx)
  dist_comm p q := dist_comm (e p.idx) (e q.idx)
  dist_triangle p q r := dist_triangle (e p.idx) (e q.idx) (e r.idx)

private instance instFintypeFinCopy {X : Type u} {n : ℕ} {e : Fin n ≃ X} :
    Fintype (FinCopy n e) :=
  Fintype.ofEquiv (Fin n) ⟨FinCopy.mk, FinCopy.idx, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- **Buneman's finite metric tree vertex-realization theorem**: every finite pseudometric space
$X$ satisfying `Metric.SatisfiesFourPointCondition X` embeds isometrically into the vertex set of a
`Fin`-indexed finite metric tree $\Gamma$. -/
theorem exists_isMetricTree_vertex_isometry {X : Type u} [PseudoMetricSpace X] [Finite X]
    (hX : Metric.SatisfiesFourPointCondition X) :
    ∃ (nV nE : ℕ) (Γ : MetricGraph (Fin nV) (Fin nE) Empty) (hΓ : Γ.IsMetricTree),
      let _ : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
      let _ : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
      ∃ v : X → Fin nV, Isometry (fun x ↦ (Point.vertex (v x) : Γ.Point)) := by
  cases nonempty_fintype X
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  have hiso : Isometry (fun p : FinCopy (Fintype.card X) e ↦ e p.idx) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  have hcopy : Metric.SatisfiesFourPointCondition (FinCopy (Fintype.card X) e) :=
    Metric.Isometry.satisfiesFourPointCondition hX hiso
  obtain ⟨nV, nE, Γ, hΓ, v₀, hv₀⟩ :=
    exists_isMetricTree_vertex_isometry_aux (Fintype.card (FinCopy (Fintype.card X) e))
      (FinCopy (Fintype.card X) e) rfl hcopy
  let _ : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
  let _ : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
  refine ⟨nV, nE, Γ, hΓ, fun x ↦ v₀ ⟨e.symm x⟩, Isometry.of_dist_eq fun x y ↦ ?_⟩
  have hd := hv₀.dist_eq ⟨e.symm x⟩ ⟨e.symm y⟩
  change dist (Point.vertex (v₀ ⟨e.symm x⟩) : Γ.Point) (.vertex (v₀ ⟨e.symm y⟩)) =
    dist (e (e.symm x)) (e (e.symm y)) at hd
  simpa only [Equiv.apply_symm_apply] using hd

end MetricGraph

/-! ### 4. Isometric Realization Equivalences and Sharpness Witnesses -/

namespace Metric

/-- A finite pseudometric space $X$ satisfies Buneman's four-point condition if and only if it
admits an isometric embedding into the point metric space of a `Fin`-indexed finite metric tree. -/
theorem satisfiesFourPointCondition_iff_exists_isMetricTree_isometry
    {X : Type u} [PseudoMetricSpace X] [Finite X] :
    SatisfiesFourPointCondition X ↔
      ∃ (nV nE : ℕ) (Γ : MetricGraph (Fin nV) (Fin nE) Empty) (hΓ : Γ.IsMetricTree),
        let _ : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
        let _ : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
        ∃ f : X → Γ.Point, Isometry f := by
  refine ⟨fun hX ↦ ?_, ?_⟩
  · obtain ⟨nV, nE, Γ, hΓ, v, hv⟩ := MetricGraph.exists_isMetricTree_vertex_isometry hX
    exact ⟨nV, nE, Γ, hΓ, fun x ↦ .vertex (v x), hv⟩
  · rintro ⟨nV, nE, Γ, hΓ, f, hf⟩
    have : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
    have : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
    have : IsRealTree Γ.Point := Γ.isRealTree_of_isMetricTree hΓ
    exact hf.fourPointCondition (IsRealTree.fourPointCondition Γ.Point)

/-- A finite pseudometric space $X$ in `Type u` satisfies Buneman's four-point condition if and
only if it embeds isometrically into a nonempty $\mathbb{R}$-tree in `Type u`. -/
theorem satisfiesFourPointCondition_iff_exists_isRealTree_isometry
    {X : Type u} [PseudoMetricSpace X] [Finite X] :
    SatisfiesFourPointCondition X ↔
      ∃ (T : Type u) (_ : MetricSpace T) (_ : Nonempty T) (_ : IsRealTree T)
        (f : X → T), Isometry f := by
  refine ⟨fun hX ↦ ?_, ?_⟩
  · obtain ⟨nV, nE, Γ, hΓ, f, hf⟩ :=
      satisfiesFourPointCondition_iff_exists_isMetricTree_isometry.mp hX
    have : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
    have : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
    have : IsRealTree Γ.Point := Γ.isRealTree_of_isMetricTree hΓ
    obtain ⟨v₀⟩ := hΓ.isConnected.nonempty
    refine ⟨ULift.{u} Γ.Point, inferInstance, ⟨ULift.up (.vertex v₀)⟩, inferInstance,
      fun x ↦ ULift.up (f x), Isometry.of_dist_eq fun x y ↦ hf.dist_eq x y⟩
  · rintro ⟨T, instM, -, instRT, f, hf⟩
    let _ := instM
    exact hf.fourPointCondition (@IsRealTree.fourPointCondition T instM instRT)

/-- Concrete negative witness: the unit $4$-cycle metric `(SimpleGraph.cycleGraph 4).WeightedMetric`
is a $4$-element metric space that violates `Metric.SatisfiesFourPointCondition` (i.e.
`Metric.FourPointCondition`) and therefore admits no isometric embedding into any $\mathbb{R}$-tree.
-/
theorem exists_four_point_cycle_not_satisfiesFourPointCondition :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X),
      Fintype.card X = 4 ∧ ¬ SatisfiesFourPointCondition X ∧
        ¬ ∃ (T : Type) (_ : MetricSpace T) (_ : Nonempty T) (_ : IsRealTree T)
          (f : X → T), Isometry f := by
  let C := (SimpleGraph.cycleGraph 4).WeightedMetric (fun _ _ ↦ (1 : ℝ))
    SimpleGraph.connected_cycleGraph_add_one
    (SimpleGraph.isPosEdgeWeight_const (SimpleGraph.cycleGraph 4) one_pos)
  let instFT : Fintype C := Fintype.ofEquiv (Fin 4) (SimpleGraph.toWeightedMetric _ _ _ _)
  have hcard : @Fintype.card C instFT = 4 := by
    rw [← Fintype.card_congr (SimpleGraph.toWeightedMetric _ _ _ _), Fintype.card_fin]
  refine ⟨C, inferInstance, instFT, hcard, not_fourPointCondition_cycleGraph_four, ?_⟩
  rintro ⟨T, instM, -, instRT, f, hf⟩
  exact not_exists_isometry_isRealTree_cycleGraph_four ⟨T, instM, instRT, f, hf⟩

/-- Concrete positive branching witness: the $4$-point star subset (center plus three unit-spoke
tips) of `Metric.StarTree (Fin 3)` has cardinality $4$, satisfies
`Metric.SatisfiesFourPointCondition`, embeds isometrically into the vertex set of a finite metric
tree, and admits no isometric embedding into $\mathbb{R}$. -/
theorem exists_four_point_star_satisfiesFourPointCondition :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X),
      Fintype.card X = 4 ∧ SatisfiesFourPointCondition X ∧
        (¬ ∃ f : X → ℝ, Isometry f) ∧
        ∃ (nV nE : ℕ) (Γ : MetricGraph (Fin nV) (Fin nE) Empty) (hΓ : Γ.IsMetricTree),
          let _ : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
          let _ : Fact Γ.HasPosInfEdgeLen := ⟨hΓ.hasPosInfEdgeLen⟩
          ∃ v : X → Fin nV, Isometry (fun x ↦ (MetricGraph.Point.vertex (v x) : Γ.Point)) := by
  let r₁ : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  let q : Fin 4 → StarTree (Fin 3)
    | 0 => StarTree.center | 1 => StarTree.spoke 0 r₁
    | 2 => StarTree.spoke 1 r₁ | 3 => StarTree.spoke 2 r₁
  have hq_inj : Function.Injective q := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [q] at hij ⊢
  let S : Set (StarTree (Fin 3)) := Set.range q
  let e : Fin 4 ≃ S := Equiv.ofInjective q hq_inj
  let instFT : Fintype S := Fintype.ofEquiv (Fin 4) e
  have hcard : @Fintype.card S instFT = 4 := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have hS4 : SatisfiesFourPointCondition S :=
    Isometry.satisfiesFourPointCondition
      (IsRealTree.satisfiesFourPointCondition (StarTree (Fin 3)))
      (Isometry.of_dist_eq fun _ _ ↦ rfl)
  have hd_tips : ∀ {i j : Fin 3}, i ≠ j →
      dist (StarTree.spoke i r₁) (StarTree.spoke j r₁) = 2 := fun hij ↦ by
    rw [StarTree.dist_spoke_spoke_ne hij r₁ r₁]; norm_num [r₁]
  have hno_real : ¬ ∃ f : S → ℝ, Isometry f := by
    rintro ⟨f, hf⟩
    have h12 : |f (e 1) - f (e 2)| = 2 := by
      rw [← Real.dist_eq, hf.dist_eq]; exact hd_tips (by decide)
    have h23 : |f (e 2) - f (e 3)| = 2 := by
      rw [← Real.dist_eq, hf.dist_eq]; exact hd_tips (by decide)
    have h13 : |f (e 1) - f (e 3)| = 2 := by
      rw [← Real.dist_eq, hf.dist_eq]; exact hd_tips (by decide)
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp h12 with a | a <;>
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp h23 with b | b <;>
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp h13 with c | c <;> linarith
  have : Finite S := Finite.of_fintype S
  exact ⟨S, inferInstance, instFT, hcard, hS4, hno_real,
    MetricGraph.exists_isMetricTree_vertex_isometry hS4⟩

end Metric
