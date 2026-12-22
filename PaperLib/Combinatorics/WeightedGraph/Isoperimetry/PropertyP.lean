/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.Basic

/-!
# Strict Geodesic Balls, Relative Isoperimetric Dimension, and Property $P$

This module introduces strict combinatorial geodesic balls $B_r(\xi)$, inward edge weights
$\mu^\xi_x$, the relative isoperimetric dimension $\nu_r$, and the Chung–Grigor'yan–Yau
curvature-dimension Property $P(\delta, \iota, R_0)$ on locally summable weighted graphs $(X, b)$.

## Main declarations

- **Strict geodesic balls**: `WeightedGraph.strictBall`,
  `WeightedGraph.strictBall_eq_singleton_of_le_one`, `WeightedGraph.strictBall_subset_metricBall`,
  `WeightedGraph.finite_strictBall`, `WeightedGraph.strictBall_natCast_succ`.
- **Inward weight and relative isoperimetric dimension**: `WeightedGraph.inwardWeight`,
  `WeightedGraph.inwardWeight_pos_of_ne`, `WeightedGraph.inwardWeight_of_dist_eq_one`,
  `WeightedGraph.relIsoDim`, `WeightedGraph.bddBelow_relIsoDim_set`,
  `WeightedGraph.one_le_relIsoDim`, `WeightedGraph.inwardWeight_le_weightedDegree_div_relIsoDim`,
  `WeightedGraph.relIsoDim_anti`, `WeightedGraph.relIsoDim_eq_of_forall_dist_lt`,
  `WeightedGraph.relIsoDim_two_simpleGraphWeight`.
- **Chung–Grigor'yan–Yau Property $P$**: `WeightedGraph.HasPropertyP`,
  `WeightedGraph.abs_dist_sub_dist_le_one_of_adj`, `WeightedGraph.HasPropertyP.mk_of_connected`,
  `WeightedGraph.HasPropertyP.smul_weight`, `WeightedGraph.hasPropertyP_completeGraph_fin3`,
  `WeightedGraph.not_hasPropertyP_completeGraph_fin3_two`.

## References

* Stefano Nardulli, Francesco G. Russo, *Two bounds on the noncommuting graph*, arXiv:1502.01287
  (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace WeightedGraph

/-! ### Strict Geodesic Balls, Inward Weight, Relative Isoperimetric Dimension, and Property $P$ -/

section BallsAndPropertyP

variable {X : Type*}

/-- The strict combinatorial geodesic ball $B_r(\xi) = \{x \in X \mid d_G(\xi, x) < r\}$ of real
radius $r \in \mathbb{R}$ centered at $\xi \in X$. -/
def strictBall (G : SimpleGraph X) (ξ : X) (r : ℝ) : Set X :=
  {x : X | (G.dist ξ x : ℝ) < r}

lemma strictBall_def (G : SimpleGraph X) (ξ : X) (r : ℝ) :
    strictBall G ξ r = {x : X | (G.dist ξ x : ℝ) < r} := rfl

@[simp, grind =]
lemma mem_strictBall_iff {G : SimpleGraph X} {ξ x : X} {r : ℝ} :
    x ∈ strictBall G ξ r ↔ (G.dist ξ x : ℝ) < r := Iff.rfl

lemma strictBall_of_nonpos {G : SimpleGraph X} {ξ : X} {r : ℝ} (hr : r ≤ 0) :
    strictBall G ξ r = ∅ := by
  ext x
  simp only [mem_strictBall_iff, Set.mem_empty_iff_false, iff_false, not_lt]
  exact hr.trans (Nat.cast_nonneg _)

lemma self_mem_strictBall (G : SimpleGraph X) (ξ : X) {r : ℝ} (hr : 0 < r) :
    ξ ∈ strictBall G ξ r := by
  rw [mem_strictBall_iff, G.dist_self, Nat.cast_zero]
  exact hr

/-- On a connected graph, any strict ball of radius $0 < r \le 1$ reduces to the singleton
$\{\xi\}$. -/
theorem strictBall_eq_singleton_of_le_one {G : SimpleGraph X} (hG : G.Connected) (ξ : X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    strictBall G ξ r = {ξ} := by
  ext x
  simp only [mem_strictBall_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hlt1 : (G.dist ξ x : ℝ) < (1 : ℕ) := by simpa using lt_of_lt_of_le hx hr1
    have hd0 : G.dist ξ x = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp hlt1)
    by_contra hne
    exact absurd hd0 ((hG ξ x).pos_dist_of_ne (Ne.symm hne)).ne'
  · rintro rfl
    exact self_mem_strictBall G _ hr0

lemma strictBall_mono {G : SimpleGraph X} {ξ : X} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    strictBall G ξ r₁ ⊆ strictBall G ξ r₂ :=
  fun _ hx ↦ lt_of_lt_of_le hx h

/-- On a connected graph, `strictBall G ξ r` is contained in the closed combinatorial ball
`G.metricBall ξ ⌈r⌉₊`. -/
theorem strictBall_subset_metricBall {G : SimpleGraph X} (hG : G.Connected) (ξ : X) (r : ℝ) :
    strictBall G ξ r ⊆ G.metricBall ξ ⌈r⌉₊ := by
  intro x hx
  rw [mem_strictBall_iff] at hx
  obtain ⟨p, hp⟩ := (hG ξ x).exists_walk_length_eq_dist
  have hle : G.dist ξ x ≤ ⌈r⌉₊ := Nat.cast_le.mp ((le_of_lt hx).trans (Nat.le_ceil r))
  exact SimpleGraph.mem_metricBall_iff_exists_walk.mpr ⟨p, hp.le.trans hle⟩

/-- On a connected locally finite simple graph, every strict geodesic ball is finite. -/
theorem finite_strictBall {G : SimpleGraph X} [G.LocallyFinite] (hG : G.Connected) (ξ : X)
    (r : ℝ) : (strictBall G ξ r).Finite :=
  (G.finite_metricBall ξ ⌈r⌉₊).subset (strictBall_subset_metricBall hG ξ r)

lemma strictBall_natCast_succ (G : SimpleGraph X) (ξ : X) (k : ℕ) :
    strictBall G ξ ((k : ℝ) + 1) = {x : X | G.dist ξ x ≤ k} := by
  ext x
  rw [mem_strictBall_iff, Set.mem_ofPred_eq, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
    Nat.cast_lt, Nat.lt_succ_iff]

/-- The inward edge weight $\mu^\xi_x = \sum_{y : d(\xi, y) < d(\xi, x)} b(x, y)$ from $x$ toward
the basepoint $\xi$ in the support graph of $b$. -/
noncomputable def inwardWeight (b : X → X → ℝ) (hb : IsGraphWeight b) (ξ x : X) : ℝ :=
  ∑' y, if (supportGraph b hb).dist ξ y < (supportGraph b hb).dist ξ x then b x y else 0

lemma inwardWeight_def (b : X → X → ℝ) (hb : IsGraphWeight b) (ξ x : X) :
    inwardWeight b hb ξ x =
      ∑' y, if (supportGraph b hb).dist ξ y < (supportGraph b hb).dist ξ x then b x y else 0 := rfl

@[simp] lemma inwardWeight_self (b : X → X → ℝ) (hb : IsGraphWeight b) (ξ : X) :
    inwardWeight b hb ξ ξ = 0 := by simp [inwardWeight_def]

lemma inwardWeight_nonneg (b : X → X → ℝ) (hb : IsGraphWeight b) (ξ x : X) :
    0 ≤ inwardWeight b hb ξ x := by
  rw [inwardWeight_def]
  exact tsum_nonneg fun y ↦ by split_ifs <;> [exact hb.nonneg x y; exact le_rfl]

private lemma summable_inwardWeight_term (b : X → X → ℝ) (hb : IsGraphWeight b) (ξ x : X) :
    Summable (fun y ↦
      if (supportGraph b hb).dist ξ y < (supportGraph b hb).dist ξ x then b x y else 0) :=
  Summable.of_nonneg_of_le
    (fun y ↦ by split_ifs <;> [exact hb.nonneg x y; exact le_rfl])
    (fun y ↦ by split_ifs <;> [exact le_rfl; exact hb.nonneg x y])
    (hb.summable x)

lemma inwardWeight_le_weightedDegree (b : X → X → ℝ) (hb : IsGraphWeight b) (ξ x : X) :
    inwardWeight b hb ξ x ≤ weightedDegree b x := by
  rw [inwardWeight_def, weightedDegree_def]
  exact (summable_inwardWeight_term b hb ξ x).tsum_le_tsum
    (fun y ↦ by split_ifs <;> [exact le_rfl; exact hb.nonneg x y]) (hb.summable x)

/-- On a connected weighted graph, every vertex $x \ne \xi$ has strictly positive inward weight
$\mu^\xi_x > 0$ along a shortest walk from $\xi$ to $x$. -/
theorem inwardWeight_pos_of_ne {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {ξ x : X} (hx : x ≠ ξ) :
    0 < inwardWeight b hb ξ x := by
  obtain ⟨p, hp⟩ := (hconn ξ x).exists_walk_length_eq_dist
  have hnp : ¬ p.Nil := fun hnil ↦ hx hnil.eq.symm
  let y := p.penultimate
  have hadj : (supportGraph b hb).Adj y x := p.adj_penultimate hnp
  have hpos_b : 0 < b x y := (supportGraph_adj b hb x y).mp hadj.symm
  have hd_lt : (supportGraph b hb).dist ξ y < (supportGraph b hb).dist ξ x := by
    have hdl := SimpleGraph.Walk.length_dropLast p
    have hpos_len : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hnp
    have hdist_le : (supportGraph b hb).dist ξ y ≤ p.dropLast.length :=
      SimpleGraph.dist_le p.dropLast
    omega
  rw [inwardWeight_def]
  have hle := (summable_inwardWeight_term b hb ξ x).le_tsum y fun w _ ↦ by
    split_ifs
    · exact hb.nonneg x w
    · exact le_rfl
  have hle' : b x y ≤ ∑' w,
      if (supportGraph b hb).dist ξ w < (supportGraph b hb).dist ξ x then b x w else 0 := by
    simpa [hd_lt] using hle
  exact lt_of_lt_of_le hpos_b hle'

/-- At distance $d(\xi, x) = 1$ on a connected weighted graph, the inward weight $\mu^\xi_x$ equals
the single edge weight $b(x, \xi)$. -/
theorem inwardWeight_of_dist_eq_one {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {ξ x : X}
    (hd : (supportGraph b hb).dist ξ x = 1) :
    inwardWeight b hb ξ x = b x ξ := by
  classical
  rw [inwardWeight_def, hd]
  have heq : (fun y ↦ if (supportGraph b hb).dist ξ y < 1 then b x y else 0) =
      fun y ↦ if y = ξ then b x y else 0 := by
    ext y
    have hiff : (supportGraph b hb).dist ξ y < 1 ↔ y = ξ := by
      rw [Nat.lt_one_iff]
      refine ⟨fun h0 ↦ ?_, fun hy ↦ hy ▸ (supportGraph b hb).dist_self⟩
      by_contra hne
      exact absurd h0 ((hconn ξ y).pos_dist_of_ne (Ne.symm hne)).ne'
    simp [hiff]
  rw [heq, tsum_ite_eq]

/-- Scaling the graph weight by $c > 0$ scales `inwardWeight` by $c$. -/
theorem inwardWeight_smul_weight {b : X → X → ℝ} (hb : IsGraphWeight b) {c : ℝ} (hc : 0 < c)
    (ξ x : X) :
    inwardWeight (fun u v ↦ c * b u v) (hb.smul hc.le) ξ x = c * inwardWeight b hb ξ x := by
  rw [inwardWeight_def, inwardWeight_def, supportGraph_smul_weight hb hc, ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  split_ifs <;> ring

/-- The relative isoperimetric dimension at scale $r$:
$\nu_r = \inf \{\deg_b(x) / \mu^\xi_x \mid \xi \in X,\, x \in B_r(\xi) \setminus \{\xi\}\}$. -/
noncomputable def relIsoDim (b : X → X → ℝ) (hb : IsGraphWeight b) (r : ℝ) : ℝ :=
  sInf {q : ℝ | ∃ ξ x : X, x ∈ strictBall (supportGraph b hb) ξ r ∧ x ≠ ξ ∧
    q = weightedDegree b x / inwardWeight b hb ξ x}

lemma relIsoDim_def (b : X → X → ℝ) (hb : IsGraphWeight b) (r : ℝ) :
    relIsoDim b hb r =
      sInf {q : ℝ | ∃ ξ x : X, x ∈ strictBall (supportGraph b hb) ξ r ∧ x ≠ ξ ∧
        q = weightedDegree b x / inwardWeight b hb ξ x} := rfl

/-- The defining quotient set of `relIsoDim` is bounded below (by $0$ in general, and by $1$ on
connected graphs). -/
theorem bddBelow_relIsoDim_set (b : X → X → ℝ) (hb : IsGraphWeight b) (r : ℝ) :
    BddBelow {q : ℝ | ∃ ξ x : X, x ∈ strictBall (supportGraph b hb) ξ r ∧ x ≠ ξ ∧
      q = weightedDegree b x / inwardWeight b hb ξ x} := by
  refine ⟨0, ?_⟩
  rintro q ⟨ξ, x, -, -, rfl⟩
  exact div_nonneg (weightedDegree_nonneg hb x) (inwardWeight_nonneg b hb ξ x)

/-- On a connected weighted graph, $1$ is a lower bound for the defining set of `relIsoDim`. -/
theorem one_mem_lowerBounds_relIsoDim_set {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (r : ℝ) :
    (1 : ℝ) ∈ lowerBounds {q : ℝ | ∃ ξ x : X, x ∈ strictBall (supportGraph b hb) ξ r ∧ x ≠ ξ ∧
      q = weightedDegree b x / inwardWeight b hb ξ x} := by
  rintro q ⟨ξ, x, -, hne, rfl⟩
  exact (one_le_div (inwardWeight_pos_of_ne hb hconn hne)).mpr
    (inwardWeight_le_weightedDegree b hb ξ x)

private lemma nonempty_relIsoDim_set {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) [Nontrivial X] {r : ℝ} (hr : 1 < r) :
    {q : ℝ | ∃ ξ x : X, x ∈ strictBall (supportGraph b hb) ξ r ∧ x ≠ ξ ∧
      q = weightedDegree b x / inwardWeight b hb ξ x}.Nonempty := by
  obtain ⟨ξ, z, hne⟩ := exists_pair_ne X
  obtain ⟨p⟩ := hconn ξ z
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ x _ hadj _ =>
    have hx_ne : x ≠ ξ := (supportGraph b hb).ne_of_adj hadj.symm
    have hdist : (supportGraph b hb).dist ξ x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hx_mem : x ∈ strictBall (supportGraph b hb) ξ r := by
      rw [mem_strictBall_iff, hdist, Nat.cast_one]
      exact hr
    exact ⟨_, ξ, x, hx_mem, hx_ne, rfl⟩

/-- On a connected nontrivial weighted graph, $\nu_r \ge 1$ for every radius $r > 1$. -/
theorem one_le_relIsoDim [Nontrivial X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {r : ℝ} (hr : 1 < r) :
    1 ≤ relIsoDim b hb r :=
  le_csInf (nonempty_relIsoDim_set hb hconn hr) (one_mem_lowerBounds_relIsoDim_set hb hconn r)

/-- Pointwise lower bound $\nu_r \le \deg_b(x) / \mu^\xi_x$ for
$x \in B_r(\xi) \setminus \{\xi\}$. -/
theorem relIsoDim_le_div {b : X → X → ℝ} (hb : IsGraphWeight b) {ξ x : X} {r : ℝ}
    (hx : x ∈ strictBall (supportGraph b hb) ξ r) (hne : x ≠ ξ) :
    relIsoDim b hb r ≤ weightedDegree b x / inwardWeight b hb ξ x :=
  csInf_le (bddBelow_relIsoDim_set b hb r) ⟨ξ, x, hx, hne, rfl⟩

/-- Upper bound on the inward weight in terms of the relative isoperimetric dimension:
$\mu^\xi_x \le \deg_b(x) / \nu_r$ for $x \in B_r(\xi) \setminus \{\xi\}$ on a connected weighted
graph. -/
theorem inwardWeight_le_weightedDegree_div_relIsoDim {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {ξ x : X} {r : ℝ}
    (hx : x ∈ strictBall (supportGraph b hb) ξ r) (hne : x ≠ ξ) :
    inwardWeight b hb ξ x ≤ weightedDegree b x / relIsoDim b hb r := by
  have h1 : 1 ≤ relIsoDim b hb r :=
    le_csInf ⟨_, ξ, x, hx, hne, rfl⟩ (one_mem_lowerBounds_relIsoDim_set hb hconn r)
  have hnu_pos : 0 < relIsoDim b hb r := lt_of_lt_of_le zero_lt_one h1
  have hin_pos : 0 < inwardWeight b hb ξ x := inwardWeight_pos_of_ne hb hconn hne
  have hle := (le_div_iff₀ hin_pos).mp (relIsoDim_le_div hb hx hne)
  rw [le_div_iff₀ hnu_pos, mul_comm]
  exact hle

/-- Antitonicity of the relative isoperimetric dimension $\nu_r$ for $1 < r_1 \le r_2$ on a
connected nontrivial weighted graph. -/
theorem relIsoDim_anti [Nontrivial X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {r₁ r₂ : ℝ}
    (hr₁ : 1 < r₁) (hr : r₁ ≤ r₂) :
    relIsoDim b hb r₂ ≤ relIsoDim b hb r₁ := by
  refine csInf_le_csInf (bddBelow_relIsoDim_set b hb r₂) (nonempty_relIsoDim_set hb hconn hr₁) ?_
  rintro q ⟨ξ, x, hx, hne, rfl⟩
  exact ⟨ξ, x, strictBall_mono hr hx, hne, rfl⟩

/-- Stabilization of `relIsoDim` above the diameter: if every pair of vertices has distance
strictly less than $r_1$ and $r_1 \le r_2$, then $\nu_{r_1} = \nu_{r_2}$. -/
theorem relIsoDim_eq_of_forall_dist_lt (b : X → X → ℝ) (hb : IsGraphWeight b) {r₁ r₂ : ℝ}
    (hdist : ∀ ξ x : X, ((supportGraph b hb).dist ξ x : ℝ) < r₁) (hr : r₁ ≤ r₂) :
    relIsoDim b hb r₁ = relIsoDim b hb r₂ := by
  rw [relIsoDim_def, relIsoDim_def]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, mem_strictBall_iff]
  refine exists_congr fun ξ ↦ exists_congr fun x ↦ ?_
  simp [hdist ξ x, (hdist ξ x).trans_le hr]

/-- At scale $r = 2$, the relative isoperimetric dimension of an unweighted connected nontrivial
locally finite simple graph $G$ equals the minimum vertex degree $\inf_{x \in X} \deg_G(x)$. -/
theorem relIsoDim_two_simpleGraphWeight (G : SimpleGraph X) [G.LocallyFinite] [Nontrivial X]
    (hG : G.Connected) :
    relIsoDim (simpleGraphWeight G) (isGraphWeight_simpleGraphWeight G) 2 =
      sInf {q : ℝ | ∃ x : X, q = (G.degree x : ℝ)} := by
  let hb := isGraphWeight_simpleGraphWeight G
  have hsupp : supportGraph (simpleGraphWeight G) hb = G := supportGraph_simpleGraphWeight G
  rw [relIsoDim_def]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, mem_strictBall_iff, hsupp]
  constructor
  · rintro ⟨ξ, x, hlt, hne, rfl⟩
    have hlt2 : G.dist ξ x < 2 := by
      have h' : (G.dist ξ x : ℝ) < ((2 : ℕ) : ℝ) := by simpa using hlt
      exact Nat.cast_lt.mp h'
    have hpos : 0 < G.dist ξ x := (hG ξ x).pos_dist_of_ne hne.symm
    have hd1 : G.dist ξ x = 1 := by omega
    have hadj : G.Adj ξ x := SimpleGraph.dist_eq_one_iff_adj.mp hd1
    have hin : inwardWeight (simpleGraphWeight G) hb ξ x = 1 := by
      rw [inwardWeight_of_dist_eq_one hb (hsupp.symm ▸ hG) (by simpa [hsupp] using hd1),
        simpleGraphWeight_of_adj hadj.symm]
    exact ⟨x, by rw [weightedDegree_simpleGraphWeight, hin, div_one]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, hxz⟩ := exists_ne x
    obtain ⟨p⟩ := hG x z
    cases p with
    | nil => exact (hxz rfl).elim
    | @cons _ ξ _ hadj _ =>
      have hne : x ≠ ξ := G.ne_of_adj hadj
      have hd1 : G.dist ξ x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      have hin : inwardWeight (simpleGraphWeight G) hb ξ x = 1 := by
        rw [inwardWeight_of_dist_eq_one hb (hsupp.symm ▸ hG) (by simpa [hsupp] using hd1),
          simpleGraphWeight_of_adj hadj]
      refine ⟨ξ, x, ?_, hne, ?_⟩
      · rw [hd1]; norm_num
      · rw [weightedDegree_simpleGraphWeight, hin, div_one]

/-- Scale invariance of `relIsoDim` under multiplying the graph weight by $c > 0$. -/
theorem relIsoDim_smul_weight {b : X → X → ℝ} (hb : IsGraphWeight b) {c : ℝ} (hc : 0 < c)
    (r : ℝ) :
    relIsoDim (fun u v ↦ c * b u v) (hb.smul hc.le) r = relIsoDim b hb r := by
  rw [relIsoDim_def, relIsoDim_def]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, supportGraph_smul_weight hb hc, weightedDegree_smul_weight,
    inwardWeight_smul_weight hb hc, mul_div_mul_left _ _ hc.ne']

/-- The Chung–Grigor'yan–Yau curvature-dimension / comparison **Property $P(\delta, \iota, R_0)$**
on a weighted graph $(X, b)$: connectedness of the support graph, parameter bounds $\iota \ge 1$,
$\delta > 0$, $R_0 > 0$, $1$-Lipschitz behavior of combinatorial distance along edges, existence of
a basepoint-indexed comparison family $q_\xi : X \to \mathbb{R}$ satisfying $q_\xi \ge 0$,
$q_\xi(x) = 0 \iff x = \xi$, $|q_\xi(y) - q_\xi(x)| \le d(\xi, x) + \iota$ for $x \in B_{R_0}(\xi)$
and $y \sim x$, and $(\Delta q_\xi)(x) \ge \delta$ on $B_{R_0}(\xi)$, together with the dimension
threshold $\delta \nu_{R_0 + 1} \ge 1$. -/
def HasPropertyP (b : X → X → ℝ) (hb : IsGraphWeight b) (δ ι R₀ : ℝ) : Prop :=
  (supportGraph b hb).Connected ∧ 1 ≤ ι ∧ 0 < δ ∧ 0 < R₀ ∧
    (∀ ξ x y : X, (supportGraph b hb).Adj x y →
      |((supportGraph b hb).dist ξ y : ℝ) - ((supportGraph b hb).dist ξ x : ℝ)| ≤ 1) ∧
    (∃ q : X → X → ℝ,
      (∀ ξ x, 0 ≤ q ξ x) ∧
      (∀ ξ x, q ξ x = 0 ↔ x = ξ) ∧
      (∀ ξ x y, x ∈ strictBall (supportGraph b hb) ξ R₀ → (supportGraph b hb).Adj x y →
        |q ξ y - q ξ x| ≤ ((supportGraph b hb).dist ξ x : ℝ) + ι) ∧
      (∀ ξ x, x ∈ strictBall (supportGraph b hb) ξ R₀ → δ ≤ meanLaplacian b (q ξ) x)) ∧
    1 ≤ δ * relIsoDim b hb (R₀ + 1)

lemma hasPropertyP_def (b : X → X → ℝ) (hb : IsGraphWeight b) (δ ι R₀ : ℝ) :
    HasPropertyP b hb δ ι R₀ =
      ((supportGraph b hb).Connected ∧ 1 ≤ ι ∧ 0 < δ ∧ 0 < R₀ ∧
        (∀ ξ x y : X, (supportGraph b hb).Adj x y →
          |((supportGraph b hb).dist ξ y : ℝ) - ((supportGraph b hb).dist ξ x : ℝ)| ≤ 1) ∧
        (∃ q : X → X → ℝ,
          (∀ ξ x, 0 ≤ q ξ x) ∧
          (∀ ξ x, q ξ x = 0 ↔ x = ξ) ∧
          (∀ ξ x y, x ∈ strictBall (supportGraph b hb) ξ R₀ → (supportGraph b hb).Adj x y →
            |q ξ y - q ξ x| ≤ ((supportGraph b hb).dist ξ x : ℝ) + ι) ∧
          (∀ ξ x, x ∈ strictBall (supportGraph b hb) ξ R₀ → δ ≤ meanLaplacian b (q ξ) x)) ∧
        1 ≤ δ * relIsoDim b hb (R₀ + 1)) := rfl

@[simp, grind =] lemma hasPropertyP_iff (b : X → X → ℝ) (hb : IsGraphWeight b) (δ ι R₀ : ℝ) :
    HasPropertyP b hb δ ι R₀ ↔
      (supportGraph b hb).Connected ∧ 1 ≤ ι ∧ 0 < δ ∧ 0 < R₀ ∧
        (∀ ξ x y : X, (supportGraph b hb).Adj x y →
          |((supportGraph b hb).dist ξ y : ℝ) - ((supportGraph b hb).dist ξ x : ℝ)| ≤ 1) ∧
        (∃ q : X → X → ℝ,
          (∀ ξ x, 0 ≤ q ξ x) ∧
          (∀ ξ x, q ξ x = 0 ↔ x = ξ) ∧
          (∀ ξ x y, x ∈ strictBall (supportGraph b hb) ξ R₀ → (supportGraph b hb).Adj x y →
            |q ξ y - q ξ x| ≤ ((supportGraph b hb).dist ξ x : ℝ) + ι) ∧
          (∀ ξ x, x ∈ strictBall (supportGraph b hb) ξ R₀ → δ ≤ meanLaplacian b (q ξ) x)) ∧
        1 ≤ δ * relIsoDim b hb (R₀ + 1) := Iff.rfl

/-- On any connected simple graph $G$, the combinatorial distance $x \mapsto d_G(\xi, x)$ is
$1$-Lipschitz across edges: $|d_G(\xi, y) - d_G(\xi, x)| \le 1$ whenever $x \sim y$. -/
theorem abs_dist_sub_dist_le_one_of_adj {G : SimpleGraph X} (hG : G.Connected) (ξ : X)
    {x y : X} (hadj : G.Adj x y) :
    |(G.dist ξ y : ℝ) - (G.dist ξ x : ℝ)| ≤ 1 := by
  have hle : ∀ {u v : X}, G.Adj u v → G.dist ξ v ≤ G.dist ξ u + 1 := by
    intro u v huv
    obtain ⟨p, hp⟩ := (hG ξ u).exists_walk_length_eq_dist
    calc G.dist ξ v ≤ (p.concat huv).length := SimpleGraph.dist_le _
      _ = p.length + 1 := SimpleGraph.Walk.length_concat p huv
      _ = G.dist ξ u + 1 := by rw [hp]
  have h1 : (G.dist ξ y : ℝ) ≤ (G.dist ξ x : ℝ) + 1 := by exact_mod_cast hle hadj
  have h2 : (G.dist ξ x : ℝ) ≤ (G.dist ξ y : ℝ) + 1 := by exact_mod_cast hle hadj.symm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Smart constructor for `HasPropertyP` discharging the edge-Lipschitz distance condition
automatically from connectedness of `supportGraph b hb`. -/
theorem HasPropertyP.mk_of_connected {b : X → X → ℝ} {hb : IsGraphWeight b} {δ ι R₀ : ℝ}
    (hconn : (supportGraph b hb).Connected) (hι : 1 ≤ ι) (hδ : 0 < δ) (hR₀ : 0 < R₀)
    (hq : ∃ q : X → X → ℝ,
      (∀ ξ x, 0 ≤ q ξ x) ∧
      (∀ ξ x, q ξ x = 0 ↔ x = ξ) ∧
      (∀ ξ x y, x ∈ strictBall (supportGraph b hb) ξ R₀ → (supportGraph b hb).Adj x y →
        |q ξ y - q ξ x| ≤ ((supportGraph b hb).dist ξ x : ℝ) + ι) ∧
      (∀ ξ x, x ∈ strictBall (supportGraph b hb) ξ R₀ → δ ≤ meanLaplacian b (q ξ) x))
    (hdim : 1 ≤ δ * relIsoDim b hb (R₀ + 1)) :
    HasPropertyP b hb δ ι R₀ :=
  ⟨hconn, hι, hδ, hR₀, fun ξ _ _ hadj ↦ abs_dist_sub_dist_le_one_of_adj hconn ξ hadj, hq, hdim⟩

/-- Scale invariance of `HasPropertyP` under multiplying the graph weight by $c > 0$. -/
theorem HasPropertyP.smul_weight {b : X → X → ℝ} {hb : IsGraphWeight b} {δ ι R₀ : ℝ}
    (hP : HasPropertyP b hb δ ι R₀) {c : ℝ} (hc : 0 < c) :
    HasPropertyP (fun u v ↦ c * b u v) (hb.smul hc.le) δ ι R₀ := by
  rcases hP with ⟨hconn, hι, hδ, hR₀, hdist, ⟨q, hq0, hq_iff, hqlip, hqlap⟩, hdim⟩
  refine ⟨?_, hι, hδ, hR₀, ?_, ⟨q, hq0, hq_iff, ?_, ?_⟩, ?_⟩
  · rwa [supportGraph_smul_weight hb hc]
  · intro ξ x y hadj
    rw [supportGraph_smul_weight hb hc] at hadj ⊢
    exact hdist ξ x y hadj
  · intro ξ x y hx hadj
    rw [supportGraph_smul_weight hb hc] at hx hadj ⊢
    exact hqlip ξ x y hx hadj
  · intro ξ x hx
    rw [supportGraph_smul_weight hb hc] at hx
    rw [meanLaplacian_smul_weight hc]
    exact hqlap ξ x hx
  · rwa [relIsoDim_smul_weight hb hc]

/-- Positive benchmark witness: the complete graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`) satisfies
Property $P(1, 1, 1)$. -/
theorem hasPropertyP_completeGraph_fin3 :
    HasPropertyP (simpleGraphWeight (⊤ : SimpleGraph (Fin 3)))
      (isGraphWeight_simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) 1 1 1 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let hb := isGraphWeight_simpleGraphWeight G
  have hsupp : supportGraph (simpleGraphWeight G) hb = G := supportGraph_simpleGraphWeight G
  have hconn : (supportGraph (simpleGraphWeight G) hb).Connected :=
    hsupp.symm ▸ SimpleGraph.connected_top
  have hball : ∀ ξ, strictBall (supportGraph (simpleGraphWeight G) hb) ξ 1 = {ξ} :=
    fun ξ ↦ strictBall_eq_singleton_of_le_one hconn ξ zero_lt_one le_rfl
  refine HasPropertyP.mk_of_connected hconn le_rfl zero_lt_one zero_lt_one ?_ ?_
  · refine ⟨fun ξ x ↦ if x = ξ then 0 else 1, ?_, ?_, ?_, ?_⟩
    · intro ξ x; dsimp only; split_ifs <;> norm_num
    · intro ξ x; dsimp only; split_ifs with h <;> simp [h]
    · intro ξ x y hx _
      obtain rfl : x = ξ := Set.mem_singleton_iff.mp (hball ξ ▸ hx)
      simp only [ite_true, sub_zero, SimpleGraph.dist_self, Nat.cast_zero, zero_add]
      split_ifs <;> norm_num
    · intro ξ x hx
      obtain rfl : x = ξ := Set.mem_singleton_iff.mp (hball ξ ▸ hx)
      rw [meanLaplacian_simpleGraphWeight]
      have hsum : ∑ y ∈ G.neighborFinset x, ((if y = x then (0 : ℝ) else 1) -
          (if x = x then 0 else 1)) = (G.degree x : ℝ) := by
        rw [Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl fun y hy ↦ by
          simp [G.ne_of_adj ((G.mem_neighborFinset x y).mp hy).symm]]
        simp [SimpleGraph.card_neighborFinset_eq_degree]
      let y : Fin 3 := if x = 0 then 1 else 0
      have hadj : G.Adj x y := by
        dsimp only [y]; split_ifs with h; · rw [h]; decide
        · exact h
      have hdeg_pos : 0 < G.degree x :=
        Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hadj⟩
      rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdeg_pos.ne')]
  · rw [one_mul]; exact one_le_relIsoDim hb hconn (by norm_num)

/-- Negative sharpness witness: $K_3$ (`⊤ : SimpleGraph (Fin 3)`) does not satisfy Property
$P(2, 1, 1)$, showing that $\delta = 1$ is sharp for $\iota = 1$, $R_0 = 1$ on $K_3$. -/
theorem not_hasPropertyP_completeGraph_fin3_two :
    ¬ HasPropertyP (simpleGraphWeight (⊤ : SimpleGraph (Fin 3)))
      (isGraphWeight_simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) 2 1 1 := by
  intro hP
  let G : SimpleGraph (Fin 3) := ⊤
  let hb := isGraphWeight_simpleGraphWeight G
  have hsupp : supportGraph (simpleGraphWeight G) hb = G := supportGraph_simpleGraphWeight G
  rcases hP with ⟨-, -, -, -, -, ⟨q, -, -, hqlip, hqlap⟩, -⟩
  have hmem0 : (0 : Fin 3) ∈ strictBall (supportGraph (simpleGraphWeight G) hb) 0 1 :=
    self_mem_strictBall _ 0 zero_lt_one
  have hlap0 : 2 ≤ meanLaplacian (simpleGraphWeight G) (q 0) 0 := hqlap 0 0 hmem0
  rw [meanLaplacian_simpleGraphWeight] at hlap0
  have hle1 : ∀ y ∈ G.neighborFinset 0, q 0 y - q 0 0 ≤ 1 := by
    intro y hy
    have hadj : (supportGraph (simpleGraphWeight G) hb).Adj 0 y := by
      rw [hsupp]; exact (G.mem_neighborFinset 0 y).mp hy
    have hlip := hqlip 0 0 y hmem0 hadj
    rw [SimpleGraph.dist_self, Nat.cast_zero, zero_add] at hlip
    exact (le_abs_self _).trans hlip
  have hsum_le : ∑ y ∈ G.neighborFinset 0, (q 0 y - q 0 0) ≤ (G.degree 0 : ℝ) := by
    calc ∑ y ∈ G.neighborFinset 0, (q 0 y - q 0 0)
        ≤ ∑ _y ∈ G.neighborFinset 0, (1 : ℝ) := Finset.sum_le_sum hle1
      _ = (G.degree 0 : ℝ) := by simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg0 : G.degree 0 = 2 := by decide
  rw [hdeg0] at hlap0 hsum_le
  norm_num at hlap0 hsum_le
  linarith

end BallsAndPropertyP

end WeightedGraph
