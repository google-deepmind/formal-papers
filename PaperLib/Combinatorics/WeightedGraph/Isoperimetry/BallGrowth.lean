/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.PropertyP

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Strict Ball Boundary Decomposition and Polynomial Ball Growth under Property $P$

This module establishes the boundary decomposition of strict geodesic balls in terms of inward
weights, together with polynomial ball volume growth and surface-to-volume ball isoperimetric
inequalities under Chung–Grigor'yan–Yau Property $P(\delta, \iota, R_0)$.

## Main declarations

- **Finite strict geodesic balls**: `WeightedGraph.isLocallyFiniteWeight_simpleGraphWeight`,
  `WeightedGraph.finite_strictBall_supportGraph`, `WeightedGraph.strictBallFinset`,
  `WeightedGraph.mem_strictBallFinset_iff`,
  `WeightedGraph.strictBallFinset_eq_singleton_of_le_one`.
- **Strict ball boundary decomposition**:
  `WeightedGraph.sum_strictBall_toFinset_eq_inwardWeight`,
  `WeightedGraph.edgeBoundaryMeasure_strictBall_of_finite`,
  `WeightedGraph.edgeBoundaryMeasure_strictBallFinset`.
- **Ball volume growth and ball isoperimetry under Property $P$**:
  `WeightedGraph.HasPropertyP.nontrivial`, `WeightedGraph.HasPropertyP.weightedDegree_pos`,
  `WeightedGraph.HasPropertyP.one_le_relIsoDim_succ`,
  `WeightedGraph.subset_strictBall_edgeBoundaryMeasure_ge`,
  `WeightedGraph.ball_edgeBoundaryMeasure_ge`, `WeightedGraph.ball_vertexMeasure_add_one_ge`,
  `WeightedGraph.ball_vertexMeasure_ge_prod`, `WeightedGraph.ball_vertexMeasure_ge_rpow`,
  `WeightedGraph.ball_isoperimetric_ineq`.

## References

* Stefano Nardulli, Francesco G. Russo, *Two bounds on the noncommuting graph*, arXiv:1502.01287
  (2015) (source licensed under CC BY 3.0).
-/

public section

namespace WeightedGraph

/-! ### Finite Strict Geodesic Balls on Locally Finite Weighted Graphs -/

section StrictBallFinset

variable {X : Type*}

/-- Every locally finite simple graph induces a locally finite $\{0, 1\}$-valued graph weight. -/
theorem isLocallyFiniteWeight_simpleGraphWeight (G : SimpleGraph X) [G.LocallyFinite] :
    IsLocallyFiniteWeight (simpleGraphWeight G) := by
  rw [isLocallyFiniteWeight_iff]
  refine fun x ↦ (G.neighborFinset x).finite_toSet.subset fun y hy ↦ ?_
  rw [Finset.mem_coe, G.mem_neighborFinset]
  by_contra hna
  exact hy (simpleGraphWeight_of_not_adj hna)

private lemma finite_dist_le_supportGraph {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (ξ : X) :
    ∀ k : ℕ, {x : X | (supportGraph b hb).dist ξ x ≤ k}.Finite
  | 0 => (Set.finite_singleton ξ).subset fun x hx ↦ Set.mem_singleton_iff.mpr <| by
      by_contra hne
      exact ((hconn ξ x).pos_dist_of_ne (Ne.symm hne)).ne' (Nat.eq_zero_of_le_zero hx)
  | k + 1 => by
    have ih := finite_dist_le_supportGraph hb hfin hconn ξ k
    refine (ih.union (ih.biUnion fun u _ ↦ hfin.finite u)).subset fun x hx ↦ ?_
    obtain ⟨p, hp⟩ := (hconn ξ x).exists_walk_length_eq_dist
    by_cases hnil : p.Nil
    · exact Or.inl (by simp [hnil.eq])
    · have hb_pos : 0 < b p.penultimate x :=
        (supportGraph_adj b hb _ x).mp (p.adj_penultimate hnil)
      have hdl := SimpleGraph.Walk.length_dropLast p
      have hpos : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hnil
      have hle : (supportGraph b hb).dist ξ p.penultimate ≤ p.dropLast.length :=
        SimpleGraph.dist_le p.dropLast
      have hx' : (supportGraph b hb).dist ξ x ≤ k + 1 := hx
      have hdist_u : (supportGraph b hb).dist ξ p.penultimate ≤ k := by omega
      exact Or.inr (Set.mem_biUnion hdist_u hb_pos.ne')

/-- On a connected locally finite weighted graph, every strict geodesic ball $B_r(\xi)$ in the
support graph is finite. -/
theorem finite_strictBall_supportGraph {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (ξ : X) (r : ℝ) :
    (strictBall (supportGraph b hb) ξ r).Finite :=
  (finite_dist_le_supportGraph hb hfin hconn ξ ⌈r⌉₊).subset fun _ hx ↦
    Nat.cast_le.mp ((mem_strictBall_iff.mp hx).le.trans (Nat.le_ceil r))

/-- The strict combinatorial geodesic ball $B_r(\xi) = \{x \in X \mid d(\xi, x) < r\}$ bundled as a
`Finset X` on a connected locally finite weighted graph. -/
@[expose]
noncomputable def strictBallFinset {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (ξ : X) (r : ℝ) :
    Finset X :=
  (finite_strictBall_supportGraph hb hfin hconn ξ r).toFinset

lemma strictBallFinset_def {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (ξ : X) (r : ℝ) :
    strictBallFinset hb hfin hconn ξ r =
      (finite_strictBall_supportGraph hb hfin hconn ξ r).toFinset := rfl

@[simp, grind =]
lemma mem_strictBallFinset_iff {b : X → X → ℝ} {hb : IsGraphWeight b}
    {hfin : IsLocallyFiniteWeight b} {hconn : (supportGraph b hb).Connected}
    {ξ x : X} {r : ℝ} :
    x ∈ strictBallFinset hb hfin hconn ξ r ↔ ((supportGraph b hb).dist ξ x : ℝ) < r := by
  rw [strictBallFinset_def, Set.Finite.mem_toFinset, mem_strictBall_iff]

@[simp]
lemma coe_strictBallFinset {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (ξ : X) (r : ℝ) :
    (strictBallFinset hb hfin hconn ξ r : Set X) = strictBall (supportGraph b hb) ξ r := by
  rw [strictBallFinset_def, Set.Finite.coe_toFinset]

lemma strictBallFinset_mono {b : X → X → ℝ} {hb : IsGraphWeight b}
    {hfin : IsLocallyFiniteWeight b} {hconn : (supportGraph b hb).Connected}
    {ξ : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    strictBallFinset hb hfin hconn ξ r₁ ⊆ strictBallFinset hb hfin hconn ξ r₂ :=
  fun _ hx ↦ mem_strictBallFinset_iff.mpr ((mem_strictBallFinset_iff.mp hx).trans_le hr)

lemma self_mem_strictBallFinset {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (ξ : X)
    {r : ℝ} (hr : 0 < r) :
    ξ ∈ strictBallFinset hb hfin hconn ξ r := by
  rw [mem_strictBallFinset_iff, SimpleGraph.dist_self, Nat.cast_zero]; exact hr

/-- On a connected locally finite weighted graph, any strict ball finset of radius $0 < r \le 1$
equals the singleton $\{\xi\}$. -/
theorem strictBallFinset_eq_singleton_of_le_one {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (ξ : X)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    strictBallFinset hb hfin hconn ξ r = {ξ} := by
  rw [← Finset.coe_inj, coe_strictBallFinset, Finset.coe_singleton]
  exact strictBall_eq_singleton_of_le_one hconn ξ hr₀ hr₁

end StrictBallFinset

/-! ### Strict Ball Boundary Decomposition and Elementary Growth Inequalities -/

section BallBoundaryAndGrowth

variable {X : Type*}

/-- For a vertex $y \in B_{r + 1}(\xi) \setminus B_r(\xi)$, the sum of $b(y, x)$ over
$x \in B_r(\xi)$ equals the inward weight $\mu^\xi_y$. -/
theorem sum_strictBall_toFinset_eq_inwardWeight {b : X → X → ℝ} (hb : IsGraphWeight b)
    {ξ y : X} {r : ℝ} (hfin_r : (strictBall (supportGraph b hb) ξ r).Finite)
    (hyr : ¬ ((supportGraph b hb).dist ξ y : ℝ) < r)
    (hyr1 : ((supportGraph b hb).dist ξ y : ℝ) < r + 1) :
    ∑ x ∈ hfin_r.toFinset, b y x = inwardWeight b hb ξ y := by
  rw [inwardWeight_def, tsum_eq_sum (s := hfin_r.toFinset)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxr := mem_strictBall_iff.mp (hfin_r.mem_toFinset.mp hx)
    simp [Nat.cast_lt.mp (hxr.trans_le (not_lt.mp hyr))]
  · intro x hx
    have hxr : r ≤ ((supportGraph b hb).dist ξ x : ℝ) := not_lt.mp fun h ↦
      hx (hfin_r.mem_toFinset.mpr (mem_strictBall_iff.mpr h))
    have hnot : ¬ (supportGraph b hb).dist ξ x < (supportGraph b hb).dist ξ y := fun hlt ↦ by
      have hcast : ((supportGraph b hb).dist ξ x : ℝ) + 1 ≤
          ((supportGraph b hb).dist ξ y : ℝ) := by exact_mod_cast (hlt : _ + 1 ≤ _)
      linarith
    simp [hnot]

/-- **Boundary decomposition of strict geodesic balls** (general finite-ball version): whenever
$B_{r + 1}(\xi)$ is finite on a connected weighted graph, the edge boundary measure
$\sigma(\partial B_r(\xi))$ equals the sum of inward weights $\mu^\xi_y$ over the spherical shell
$B_{r + 1}(\xi) \setminus B_r(\xi)$. -/
theorem edgeBoundaryMeasure_strictBall_of_finite [DecidableEq X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hconn : (supportGraph b hb).Connected) {ξ : X} {r : ℝ}
    (hfin_r : (strictBall (supportGraph b hb) ξ r).Finite)
    (hfin_r1 : (strictBall (supportGraph b hb) ξ (r + 1)).Finite) :
    edgeBoundaryMeasure b hfin_r.toFinset =
      ∑ y ∈ hfin_r1.toFinset \ hfin_r.toFinset, inwardWeight b hb ξ y := by
  rw [edgeBoundaryMeasure_eq_sum]
  have hinner : ∀ x ∈ hfin_r.toFinset,
      (∑' y, if y ∈ hfin_r.toFinset then 0 else b x y) =
        ∑ y ∈ hfin_r1.toFinset \ hfin_r.toFinset, b y x := fun x hx ↦ by
    have hxr := mem_strictBall_iff.mp (hfin_r.mem_toFinset.mp hx)
    rw [tsum_eq_sum (s := hfin_r1.toFinset \ hfin_r.toFinset)]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [(Finset.mem_sdiff.mp hy).2, ↓reduceIte, hb.symm x y]
    · intro y hy
      by_cases hy0 : y ∈ hfin_r.toFinset
      · simp [hy0]
      · simp only [hy0, ↓reduceIte]
        have hge : r + 1 ≤ ((supportGraph b hb).dist ξ y : ℝ) := not_lt.mp fun hlt ↦
          hy (Finset.mem_sdiff.mpr ⟨hfin_r1.mem_toFinset.mpr (mem_strictBall_iff.mpr hlt), hy0⟩)
        by_contra hbne
        have hadj := (supportGraph_adj b hb x y).mpr (lt_of_le_of_ne (hb.nonneg x y) (Ne.symm hbne))
        linarith [(abs_le.mp (abs_dist_sub_dist_le_one_of_adj hconn ξ hadj)).2]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rcases Finset.mem_sdiff.mp hy with ⟨hy1, hy0⟩
  exact sum_strictBall_toFinset_eq_inwardWeight hb hfin_r
    (fun h ↦ hy0 (hfin_r.mem_toFinset.mpr (mem_strictBall_iff.mpr h)))
    (mem_strictBall_iff.mp (hfin_r1.mem_toFinset.mp hy1))

/-- **Boundary decomposition of strict geodesic balls**: on a connected locally finite weighted
graph, $\sigma(\partial B_r(\xi)) = \sum_{y \in B_{r + 1}(\xi) \setminus B_r(\xi)} \mu^\xi_y$. -/
theorem edgeBoundaryMeasure_strictBallFinset [DecidableEq X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (ξ : X) (r : ℝ) :
    edgeBoundaryMeasure b (strictBallFinset hb hfin hconn ξ r) =
      ∑ y ∈ strictBallFinset hb hfin hconn ξ (r + 1) \ strictBallFinset hb hfin hconn ξ r,
        inwardWeight b hb ξ y :=
  edgeBoundaryMeasure_strictBall_of_finite hb hconn
    (finite_strictBall_supportGraph hb hfin hconn ξ r)
    (finite_strictBall_supportGraph hb hfin hconn ξ (r + 1))

private lemma div_one_add_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + t) ≤ Real.log (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  rw [Real.le_log_iff_exp_le h1t]
  have hexp := Real.add_one_le_exp (-(t / (1 + t)))
  have halg : -(t / (1 + t)) + 1 = (1 + t)⁻¹ := by field_simp [h1t.ne']; ring
  rw [halg, Real.exp_neg] at hexp
  exact (inv_le_inv₀ h1t (Real.exp_pos _)).mp hexp

private lemma one_add_inv_rpow_le_exp {y n : ℝ} (hy : 0 < y) (hn : 0 < n) :
    (1 + 1 / (y + n)) ^ n ≤ Real.exp (n / (y + n)) := by
  have hyn : 0 < y + n := by linarith
  have hle : 1 + 1 / (y + n) ≤ Real.exp (1 / (y + n)) := by
    linarith [Real.add_one_le_exp (1 / (y + n))]
  calc (1 + 1 / (y + n)) ^ n
      ≤ (Real.exp (1 / (y + n))) ^ n := Real.rpow_le_rpow (by positivity) hle hn.le
    _ = Real.exp (n / (y + n)) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, one_div_mul_eq_div]

private lemma exp_div_add_le_one_add_div {y n : ℝ} (hy : 0 < y) (hn : 0 < n) :
    Real.exp (n / (y + n)) ≤ 1 + n / y := by
  have hyn : 0 < y + n := by linarith
  refine (Real.le_log_iff_exp_le (by positivity)).mp ?_
  have hlog := div_one_add_le_log_one_add (div_nonneg hn.le hy.le)
  have halg : (n / y) / (1 + n / y) = n / (y + n) := by field_simp [hy.ne', hyn.ne']
  rwa [halg] at hlog

end BallBoundaryAndGrowth

/-! ### Ball Volume Growth and Ball Isoperimetry under Property $P$ -/

section BallIsoperimetry

variable {X : Type*}

/-- Any weighted graph satisfying Property $P(\delta, \iota, R_0)$ has at least two vertices. -/
theorem HasPropertyP.nontrivial {b : X → X → ℝ} {hb : IsGraphWeight b} {δ ι R₀ : ℝ}
    (hP : HasPropertyP b hb δ ι R₀) : Nontrivial X := by
  by_contra hnot
  have hall : ∀ x y : X, x = y := fun x y ↦ by by_contra hne; exact hnot ⟨x, y, hne⟩
  have hempty : {q : ℝ | ∃ ξ x : X, x ∈ strictBall (supportGraph b hb) ξ (R₀ + 1) ∧ x ≠ ξ ∧
      q = weightedDegree b x / inwardWeight b hb ξ x} = ∅ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ξ, x, -, hne, -⟩
    exact hne (hall x ξ)
  rcases (hasPropertyP_iff b hb δ ι R₀).mp hP with ⟨-, -, -, -, -, -, hdim⟩
  rw [relIsoDim_def, hempty, Real.sInf_empty, mul_zero] at hdim
  linarith

/-- Under Property $P(\delta, \iota, R_0)$, every vertex has strictly positive weighted degree. -/
theorem HasPropertyP.weightedDegree_pos {b : X → X → ℝ} {hb : IsGraphWeight b}
    {δ ι R₀ : ℝ} (hP : HasPropertyP b hb δ ι R₀) (x : X) :
    0 < weightedDegree b x := by
  have hpos := @vertexMeasure_pos_of_nonempty X hP.nontrivial b hb hP.1 {x}
    (Finset.singleton_nonempty x)
  rwa [vertexMeasure_singleton] at hpos

/-- Under Property $P(\delta, \iota, R_0)$, the relative isoperimetric dimension satisfies
$1 \le \nu_{R_0 + 1}$. -/
theorem HasPropertyP.one_le_relIsoDim_succ {b : X → X → ℝ} {hb : IsGraphWeight b}
    {δ ι R₀ : ℝ} (hP : HasPropertyP b hb δ ι R₀) :
    1 ≤ relIsoDim b hb (R₀ + 1) := by
  rcases (hasPropertyP_iff b hb δ ι R₀).mp hP with ⟨hconn, -, -, hR₀, -, -, -⟩
  exact @one_le_relIsoDim X hP.nontrivial b hb hconn (R₀ + 1) (by linarith)

/-- **Green divergence lower bound inside a strict ball**: under Property $P(\delta, \iota, R_0)$,
every finite subset $S \subseteq B_r(\xi)$ ($0 < r \le R_0$) satisfies
$\frac{\delta}{r + \iota} \mu(S) \le \sigma(\partial S)$. -/
theorem subset_strictBall_edgeBoundaryMeasure_ge {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {δ ι R₀ : ℝ} (hP : HasPropertyP b hb δ ι R₀)
    (ξ : X) {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ R₀) {S : Finset X}
    (hS : ∀ x ∈ S, ((supportGraph b hb).dist ξ x : ℝ) < r) :
    δ / (r + ι) * vertexMeasure b S ≤ edgeBoundaryMeasure b S := by
  classical
  rcases (hasPropertyP_iff b hb δ ι R₀).mp hP with
    ⟨-, hι, -, -, -, ⟨q, -, -, hqlip, hqlap⟩, -⟩
  have hrι : 0 < r + ι := by linarith
  have hgreen := sum_meanLaplacian_mul_weightedDegree_of_locallyFinite hb hfin (q ξ) S
    fun x _ ↦ (hP.weightedDegree_pos x).ne'
  have hlhs : δ * vertexMeasure b S ≤ ∑ x ∈ S, meanLaplacian b (q ξ) x * weightedDegree b x := by
    rw [vertexMeasure_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right
      (hqlap ξ x (mem_strictBall_iff.mpr ((hS x hx).trans_le hr))) (weightedDegree_nonneg hb x)
  have hrhs : (∑ x ∈ S, ∑' y, if y ∈ S then 0 else (q ξ y - q ξ x) * b x y) ≤
      (r + ι) * edgeBoundaryMeasure b S := by
    rw [edgeBoundaryMeasure_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hxR : x ∈ strictBall (supportGraph b hb) ξ R₀ :=
      mem_strictBall_iff.mpr ((hS x hx).trans_le hr)
    have hb0_off : ∀ y ∉ (hfin.finite x).toFinset, b x y = 0 := fun y hy ↦ by
      by_contra hne; exact hy ((hfin.finite x).mem_toFinset.mpr hne)
    have hsum1 : Summable (fun y ↦ if y ∈ S then 0 else (q ξ y - q ξ x) * b x y) :=
      summable_of_ne_finset_zero (s := (hfin.finite x).toFinset) fun y hy ↦ by simp [hb0_off y hy]
    have hsum2 : Summable (fun y ↦ if y ∈ S then 0 else b x y) :=
      summable_of_ne_finset_zero (s := (hfin.finite x).toFinset) fun y hy ↦ by simp [hb0_off y hy]
    rw [← tsum_mul_left]
    refine hsum1.tsum_le_tsum (fun y ↦ ?_) (hsum2.mul_left (r + ι))
    by_cases hyS : y ∈ S
    · simp [hyS]
    · simp only [hyS, ↓reduceIte]
      by_cases hb0 : b x y = 0
      · simp [hb0]
      · have hadj := (supportGraph_adj b hb x y).mpr (lt_of_le_of_ne (hb.nonneg x y) (Ne.symm hb0))
        have hlip : q ξ y - q ξ x ≤ r + ι := by
          linarith [(le_abs_self _).trans (hqlip ξ x y hxR hadj), hS x hx]
        exact mul_le_mul_of_nonneg_right hlip (hb.nonneg x y)
  have hcomb := (hlhs.trans_eq hgreen).trans hrhs
  rw [div_mul_eq_mul_div, div_le_iff₀ hrι]
  linarith

/-- **Ball boundary lower bound under Property $P$**: for every $0 < r \le R_0$,
$\frac{\delta}{r + \iota} \mu(B_r(\xi)) \le \sigma(\partial B_r(\xi))$. -/
theorem ball_edgeBoundaryMeasure_ge {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {δ ι R₀ : ℝ} (hP : HasPropertyP b hb δ ι R₀)
    (ξ : X) {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ R₀) :
    δ / (r + ι) * vertexMeasure b (strictBallFinset hb hfin hP.1 ξ r) ≤
      edgeBoundaryMeasure b (strictBallFinset hb hfin hP.1 ξ r) :=
  subset_strictBall_edgeBoundaryMeasure_ge hb hfin hP ξ hr₀ hr
    fun _ hx ↦ mem_strictBallFinset_iff.mp hx

/-- **One-step ball volume growth under Property $P$**: for every $0 < r \le R_0$,
$(1 + \frac{\delta \nu_{R_0 + 1}}{r + \iota}) \mu(B_r(\xi)) \le \mu(B_{r + 1}(\xi))$. -/
theorem ball_vertexMeasure_add_one_ge {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {δ ι R₀ : ℝ} (hP : HasPropertyP b hb δ ι R₀)
    (ξ : X) {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ R₀) :
    (1 + δ * relIsoDim b hb (R₀ + 1) / (r + ι)) *
        vertexMeasure b (strictBallFinset hb hfin hP.1 ξ r) ≤
      vertexMeasure b (strictBallFinset hb hfin hP.1 ξ (r + 1)) := by
  classical
  let B₀ := strictBallFinset hb hfin hP.1 ξ r
  let B₁ := strictBallFinset hb hfin hP.1 ξ (r + 1)
  let ν := relIsoDim b hb (R₀ + 1)
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hP.one_le_relIsoDim_succ
  have hshell : edgeBoundaryMeasure b B₀ ≤ (vertexMeasure b B₁ - vertexMeasure b B₀) / ν := by
    rw [edgeBoundaryMeasure_strictBallFinset hb hfin hP.1 ξ r,
      ← vertexMeasure_sdiff b (strictBallFinset_mono (by linarith : r ≤ r + 1)),
      vertexMeasure_def, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rcases Finset.mem_sdiff.mp hy with ⟨hy1, hy0⟩
    have hy_mem : y ∈ strictBall (supportGraph b hb) ξ (R₀ + 1) :=
      mem_strictBall_iff.mpr ((mem_strictBallFinset_iff.mp hy1).trans_le (by linarith))
    have hy_ne : y ≠ ξ := fun h ↦ hy0 (h ▸ self_mem_strictBallFinset hb hfin hP.1 ξ hr₀)
    rw [← div_eq_mul_inv]
    exact inwardWeight_le_weightedDegree_div_relIsoDim hb hP.1 hy_mem hy_ne
  have hmul := (le_div_iff₀ hν_pos).mp
    ((ball_edgeBoundaryMeasure_ge hb hfin hP ξ hr₀ hr).trans hshell)
  have halg : δ * ν / (r + ι) * vertexMeasure b B₀ =
      δ / (r + ι) * vertexMeasure b B₀ * ν := by ring
  linarith

private lemma rpow_div_le_prod_one_add_div {ι n : ℝ} (hι : 0 < ι) (hn : 0 < n) :
    ∀ {m : ℕ}, 1 ≤ m →
      (((m : ℝ) + ι + n) / (1 + ι + n)) ^ n ≤
        ∏ j ∈ Finset.Ico 1 m, (1 + n / ((j : ℝ) + ι)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show (((1 : ℕ) : ℝ) + ι + n) / (1 + ι + n) = 1 by push_cast; exact div_self (by linarith),
      Real.one_rpow, Finset.Ico_self, Finset.prod_empty]
  | succ m hm ih =>
    rw [Finset.prod_Ico_succ_top hm]
    have hy : 0 < (m : ℝ) + ι := by positivity
    have hstep : ((((m + 1 : ℕ) : ℝ) + ι + n) / ((m : ℝ) + ι + n)) ^ n ≤
        1 + n / ((m : ℝ) + ι) := by
      have heq : (((m + 1 : ℕ) : ℝ) + ι + n) / ((m : ℝ) + ι + n) =
          1 + 1 / (((m : ℝ) + ι) + n) := by
        push_cast; field_simp [(show (m : ℝ) + ι + n ≠ 0 by positivity)]; ring
      rw [heq]
      exact (one_add_inv_rpow_le_exp hy hn).trans (exp_div_add_le_one_add_div hy hn)
    have htel : (((m : ℝ) + ι + n) / (1 + ι + n)) *
        ((((m + 1 : ℕ) : ℝ) + ι + n) / ((m : ℝ) + ι + n)) =
        (((m + 1 : ℕ) : ℝ) + ι + n) / (1 + ι + n) := by
      field_simp [(show (m : ℝ) + ι + n ≠ 0 by positivity), (show 1 + ι + n ≠ 0 by positivity)]
    calc ((((m + 1 : ℕ) : ℝ) + ι + n) / (1 + ι + n)) ^ n
        = (((m : ℝ) + ι + n) / (1 + ι + n)) ^ n *
            ((((m + 1 : ℕ) : ℝ) + ι + n) / ((m : ℝ) + ι + n)) ^ n := by
          rw [← htel, Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (∏ j ∈ Finset.Ico 1 m, (1 + n / ((j : ℝ) + ι))) * (1 + n / ((m : ℝ) + ι)) :=
          mul_le_mul ih hstep (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma finset_Icc_sub_one_eq_Ico {m : ℕ} (hm : 1 ≤ m) :
    Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

/-- **Iterated product lower bound on ball volume under Property $P$**: for every
$1 \le r \le R_0 + 1$,
$\deg_b(\xi) \prod_{j = 1}^{\lfloor r \rfloor - 1} (1 + \frac{\delta \nu_{R_0 + 1}}{j + \iota})
\le \mu(B_r(\xi))$. -/
theorem ball_vertexMeasure_ge_prod {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {δ ι R₀ : ℝ} (hP : HasPropertyP b hb δ ι R₀)
    (ξ : X) {r : ℝ} (hr₁ : 1 ≤ r) (hr : r ≤ R₀ + 1) :
    weightedDegree b ξ *
        (∏ j ∈ Finset.Icc 1 (⌊r⌋₊ - 1),
          (1 + δ * relIsoDim b hb (R₀ + 1) / ((j : ℝ) + ι))) ≤
      vertexMeasure b (strictBallFinset hb hfin hP.1 ξ r) := by
  rcases (hasPropertyP_iff b hb δ ι R₀).mp hP with ⟨-, hι, hδ, -, -, -, -⟩
  have hν_pos : 0 < relIsoDim b hb (R₀ + 1) := lt_of_lt_of_le zero_lt_one hP.one_le_relIsoDim_succ
  have hnat : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ R₀ + 1 →
      weightedDegree b ξ *
          (∏ j ∈ Finset.Ico 1 k, (1 + δ * relIsoDim b hb (R₀ + 1) / ((j : ℝ) + ι))) ≤
        vertexMeasure b (strictBallFinset hb hfin hP.1 ξ k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [Finset.Ico_self, Finset.prod_empty, mul_one,
        strictBallFinset_eq_singleton_of_le_one hb hfin hP.1 ξ (by norm_num) (by norm_num),
        vertexMeasure_singleton]
    | succ k hk ih =>
      intro hkR
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
      have hk_le : (k : ℝ) ≤ R₀ := by
        have hkR' : (k : ℝ) + 1 ≤ R₀ + 1 := by exact_mod_cast hkR
        linarith
      have hstep := ball_vertexMeasure_add_one_ge hb hfin hP ξ hk_pos hk_le
      rw [Finset.prod_Ico_succ_top hk, ← mul_assoc, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by
        push_cast; rfl]
      exact (mul_le_mul_of_nonneg_right (ih (by linarith)) (by positivity)).trans
        ((mul_comm _ _).trans_le hstep)
  have hm1 : 1 ≤ ⌊r⌋₊ := (Nat.one_le_floor_iff r).mpr hr₁
  have hmr : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
  rw [finset_Icc_sub_one_eq_Ico hm1]
  exact (hnat ⌊r⌋₊ hm1 (hmr.trans hr)).trans (vertexMeasure_mono hb (strictBallFinset_mono hmr))

/-- **Polynomial ball volume growth under Property $P$**: for every $1 \le r \le R_0 + 1$, setting
$n := \delta \nu_{R_0 + 1}$,
$\deg_b(\xi) \bigl(\frac{\lfloor r \rfloor + \iota + n}{1 + \iota + n}\bigr)^n \le
\mu(B_r(\xi))$. -/
theorem ball_vertexMeasure_ge_rpow {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {δ ι R₀ : ℝ} (hP : HasPropertyP b hb δ ι R₀)
    (ξ : X) {r : ℝ} (hr₁ : 1 ≤ r) (hr : r ≤ R₀ + 1) :
    weightedDegree b ξ *
        (((⌊r⌋₊ : ℝ) + ι + δ * relIsoDim b hb (R₀ + 1)) /
          (1 + ι + δ * relIsoDim b hb (R₀ + 1))) ^ (δ * relIsoDim b hb (R₀ + 1)) ≤
      vertexMeasure b (strictBallFinset hb hfin hP.1 ξ r) := by
  rcases (hasPropertyP_iff b hb δ ι R₀).mp hP with ⟨-, hι, -, -, -, -, hdim⟩
  have hm1 : 1 ≤ ⌊r⌋₊ := (Nat.one_le_floor_iff r).mpr hr₁
  have hprod := rpow_div_le_prod_one_add_div (lt_of_lt_of_le zero_lt_one hι)
    (lt_of_lt_of_le zero_lt_one hdim) hm1
  rw [← finset_Icc_sub_one_eq_Ico hm1] at hprod
  exact (mul_le_mul_of_nonneg_left hprod (weightedDegree_nonneg hb ξ)).trans
    (ball_vertexMeasure_ge_prod hb hfin hP ξ hr₁ hr)

/-- **Ball isoperimetric inequality under Property $P$**: for every $0 < r \le R_0$, with effective
dimension $n := \delta \nu_{R_0 + 1}$,
$\frac{\delta}{1 + \iota + n} \deg_b(\xi)^{1 / n} \mu(B_r(\xi))^{1 - 1 / n} \le
\sigma(\partial B_r(\xi))$. -/
theorem ball_isoperimetric_ineq {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {δ ι R₀ : ℝ} (hP : HasPropertyP b hb δ ι R₀)
    (ξ : X) {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ R₀) :
    δ / (1 + ι + δ * relIsoDim b hb (R₀ + 1)) *
        (weightedDegree b ξ) ^ (1 / (δ * relIsoDim b hb (R₀ + 1))) *
        (vertexMeasure b (strictBallFinset hb hfin hP.1 ξ r)) ^
          (1 - 1 / (δ * relIsoDim b hb (R₀ + 1))) ≤
      edgeBoundaryMeasure b (strictBallFinset hb hfin hP.1 ξ r) := by
  let n := δ * relIsoDim b hb (R₀ + 1)
  let B := strictBallFinset hb hfin hP.1 ξ r
  let d := weightedDegree b ξ
  let V := vertexMeasure b B
  rcases (hasPropertyP_iff b hb δ ι R₀).mp hP with ⟨-, hι, hδ, -, -, -, hn1⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hν1 : 1 ≤ relIsoDim b hb (R₀ + 1) := hP.one_le_relIsoDim_succ
  have hd_pos : 0 < d := hP.weightedDegree_pos ξ
  by_cases hr1 : r ≤ 1
  · have hB : B = {ξ} := strictBallFinset_eq_singleton_of_le_one hb hfin hP.1 ξ hr₀ hr1
    have hV : V = d := by simp [V, B, hB, d]
    have hrpow : d ^ (1 / n) * d ^ (1 - 1 / n) = d := by
      rw [← Real.rpow_add hd_pos, add_sub_cancel, Real.rpow_one]
    have hδ_le : δ ≤ n := by
      calc δ = δ * 1 := (mul_one δ).symm
        _ ≤ n := mul_le_mul_of_nonneg_left hν1 hδ.le
    have hfrac : δ / (1 + ι + n) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    change δ / (1 + ι + n) * d ^ (1 / n) * V ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b B
    rw [hV, mul_assoc, hrpow, hB, edgeBoundaryMeasure_singleton hb ξ]
    exact (mul_le_mul_of_nonneg_right hfrac hd_pos.le).trans_eq (one_mul d)
  · push Not at hr1
    have hV_pos : 0 < V := hd_pos.trans_le <| by
      simpa [V, d] using vertexMeasure_mono hb
        (Finset.singleton_subset_iff.mpr (self_mem_strictBallFinset hb hfin hP.1 ξ hr₀))
    have hvol := ball_vertexMeasure_ge_rpow hb hfin hP ξ hr1.le (by linarith : r ≤ R₀ + 1)
    change d * (((⌊r⌋₊ : ℝ) + ι + n) / (1 + ι + n)) ^ n ≤ V at hvol
    change 1 ≤ n at hn1
    have hlt_fl : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
    have hr_le_m : (r + ι) / (1 + ι + n) ≤ ((⌊r⌋₊ : ℝ) + ι + n) / (1 + ι + n) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hrpow_le : ((r + ι) / (1 + ι + n)) ^ n ≤ V / d :=
      (Real.rpow_le_rpow (by positivity) hr_le_m hn_pos.le).trans
        ((le_div_iff₀ hd_pos).mpr (by linarith))
    have hroot : (r + ι) / (1 + ι + n) ≤ V ^ (1 / n) / d ^ (1 / n) := by
      have h1 := Real.rpow_le_rpow (by positivity) hrpow_le (by positivity : 0 ≤ 1 / n)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hn_pos.ne', Real.rpow_one,
        Real.div_rpow hV_pos.le hd_pos.le] at h1
    have hcross : (r + ι) * d ^ (1 / n) ≤ V ^ (1 / n) * (1 + ι + n) :=
      (div_le_div_iff₀ (by linarith : 0 < 1 + ι + n) (by positivity : 0 < d ^ (1 / n))).mp hroot
    have hmulV : (r + ι) * d ^ (1 / n) * V ^ (1 - 1 / n) ≤ V * (1 + ι + n) := by
      have hVV : V ^ (1 / n) * V ^ (1 - 1 / n) = V := by
        rw [← Real.rpow_add hV_pos, add_sub_cancel, Real.rpow_one]
      calc (r + ι) * d ^ (1 / n) * V ^ (1 - 1 / n)
          ≤ V ^ (1 / n) * (1 + ι + n) * V ^ (1 - 1 / n) :=
            mul_le_mul_of_nonneg_right hcross (Real.rpow_nonneg hV_pos.le (1 - 1 / n))
        _ = (V ^ (1 / n) * V ^ (1 - 1 / n)) * (1 + ι + n) := by ring
        _ = V * (1 + ι + n) := by rw [hVV]
    have hstep : δ / (1 + ι + n) * d ^ (1 / n) * V ^ (1 - 1 / n) ≤ δ / (r + ι) * V := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (by linarith : 0 < 1 + ι + n) (by linarith : 0 < r + ι)]
      calc δ * d ^ (1 / n) * V ^ (1 - 1 / n) * (r + ι)
          = δ * ((r + ι) * d ^ (1 / n) * V ^ (1 - 1 / n)) := by ring
        _ ≤ δ * (V * (1 + ι + n)) := mul_le_mul_of_nonneg_left hmulV hδ.le
        _ = δ * V * (1 + ι + n) := by ring
    exact hstep.trans (ball_edgeBoundaryMeasure_ge hb hfin hP ξ hr₀ hr)

end BallIsoperimetry

end WeightedGraph
