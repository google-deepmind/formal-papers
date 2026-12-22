/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.BallGrowth

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases

/-!
# Vitali $3r$-Covering and Small-Volume Subset Isoperimetry under Property $P$

This module proves the Chung–Grigor'yan–Yau small-volume subset isoperimetric inequality via
relative ball volume growth and finite Vitali $3r$-coverings on locally finite weighted graphs
$(X, b)$, together with positive and negative sharpness benchmarks on $K_3$.

## Main declarations

- **Vitali covering and small-volume threshold**: `WeightedGraph.vitali_covering_strictBallFinset`,
  `WeightedGraph.subsetIsoThreshold`, `WeightedGraph.lt_subsetIsoThreshold_of_pos`.
- **Chung–Grigor'yan–Yau small-volume subset isoperimetry**:
  `WeightedGraph.subset_isoperimetric_of_hasPropertyP`,
  `WeightedGraph.subset_isoperimetric_of_hasPropertyP_of_one_lt`,
  `WeightedGraph.edge_lower_le_weightedDegree`, `WeightedGraph.edge_lower_le_vertex_lower`,
  `WeightedGraph.subset_isoperimetric_of_hasPropertyP_edge_lower`,
  `WeightedGraph.subsetIsoThreshold_lt_vertexMeasure_univ`.
- **Complete-graph $K_3$ benchmarks and sharpness witnesses**:
  `WeightedGraph.subset_isoperimetric_singleton_completeGraph_fin3`,
  `WeightedGraph.edgeBoundaryMeasure_univ_lt_completeGraph_fin3`,
  `WeightedGraph.not_edge_lower_le_arbitrary_vertex_lower_completeGraph_fin3`.

## References

* Stefano Nardulli, Francesco G. Russo, *Two bounds on the noncommuting graph*, arXiv:1502.01287
  (2015) (source licensed under CC BY 3.0).
-/

public section

namespace WeightedGraph

/-! ### Finite Vitali $3r$-Covering and Small-Volume Subset Isoperimetry -/

section SubsetIsoperimetry

variable {X : Type*}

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

private lemma exp_neg_two_mul_le_one_sub {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) :
    Real.exp (-2 * θ) ≤ 1 - θ := by
  have h1θ : 1 + θ ≤ Real.exp θ := by linarith [Real.add_one_le_exp θ]
  have hsq : (1 + θ) ^ 2 ≤ Real.exp (2 * θ) := by
    calc (1 + θ) ^ 2 ≤ (Real.exp θ) ^ 2 := pow_le_pow_left₀ (by linarith) h1θ 2
      _ = Real.exp (2 * θ) := by rw [sq, ← Real.exp_add, two_mul]
  have hpoly : 1 ≤ (1 - θ) * (1 + θ) ^ 2 := by
    have hq : 0 ≤ 1 - θ - θ ^ 2 := by nlinarith
    calc (1 : ℝ) ≤ 1 + θ * (1 - θ - θ ^ 2) := le_add_of_nonneg_right (mul_nonneg hθ₀ hq)
      _ = (1 - θ) * (1 + θ) ^ 2 := by ring
  have hmul : 1 ≤ (1 - θ) * Real.exp (2 * θ) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hsq (by linarith))
  calc Real.exp (-2 * θ) = 1 * Real.exp (-2 * θ) := (one_mul _).symm
    _ ≤ ((1 - θ) * Real.exp (2 * θ)) * Real.exp (-2 * θ) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = 1 - θ := by
        rw [mul_assoc, ← Real.exp_add, show 2 * θ + -2 * θ = 0 by ring, Real.exp_zero, mul_one]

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

private lemma strictBall_triple_of_inter_nonempty {G : SimpleGraph X} (hG : G.Connected)
    {x₁ x₂ y : X} {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (hinter : (strictBall G x₁ j₁ ∩ strictBall G x₂ j₂).Nonempty)
    (hy : y ∈ strictBall G x₁ j₁) :
    y ∈ strictBall G x₂ ((3 * j₂ : ℕ) : ℝ) := by
  rcases hinter with ⟨w, hw1, hw2⟩
  rw [mem_strictBall_iff] at hw1 hw2 hy ⊢
  have hd1 : G.dist x₁ w < j₁ := Nat.cast_lt.mp hw1
  have hd2 : G.dist x₂ w < j₂ := Nat.cast_lt.mp hw2
  have hdy : G.dist x₁ y < j₁ := Nat.cast_lt.mp hy
  have htri1 : G.dist x₂ x₁ ≤ G.dist x₂ w + G.dist x₁ w := by
    rw [← SimpleGraph.dist_comm (G := G) (u := w) (v := x₁)]
    exact hG.dist_triangle
  have htri2 : G.dist x₂ y ≤ G.dist x₂ x₁ + G.dist x₁ y := hG.dist_triangle
  exact Nat.cast_lt.mpr (by omega)

/-- **Finite Vitali $3r$-covering lemma for strict geodesic balls**: given a finite vertex subset
$S \subseteq \Omega$ and positive integer radii $j : X \to \mathbb{N}$ ($j(x) \ge 1$ on $\Omega$),
there exists $T \subseteq S$ such that the balls $\{B_{j(x)}(x)\}_{x \in T}$ are pairwise disjoint
and $S \subseteq \bigcup_{x \in T} B_{3 j(x)}(x)$. -/
theorem vitali_covering_strictBallFinset [DecidableEq X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    {Ω S : Finset X} {rad : X → ℕ} (hS : S ⊆ Ω) (hrad : ∀ x ∈ Ω, 1 ≤ rad x) :
    ∃ T ⊆ S,
      (T : Set X).PairwiseDisjoint (fun x ↦ strictBallFinset hb hfin hconn x (rad x : ℝ)) ∧
      S ⊆ T.biUnion (fun x ↦ strictBallFinset hb hfin hconn x ((3 * rad x : ℕ) : ℝ)) := by
  let B : X → ℕ → Finset X := fun x k ↦ strictBallFinset hb hfin hconn x (k : ℝ)
  suffices hmain : ∀ n : ℕ, ∀ S' : Finset X, S'.card = n → S' ⊆ Ω →
      ∃ T ⊆ S', (T : Set X).PairwiseDisjoint (fun x ↦ B x (rad x)) ∧
        S' ⊆ T.biUnion (fun x ↦ B x (3 * rad x)) from
    hmain S.card S rfl hS
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S' hcard hS'
    by_cases hne : S'.Nonempty
    · obtain ⟨x₀, hx₀S, hx₀_max⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne.image rad))
      have hle_max : ∀ y ∈ S', rad y ≤ rad x₀ := fun y hy ↦
        hx₀_max ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem rad hy)
      let S'' := S'.filter (fun y ↦ Disjoint (B y (rad y)) (B x₀ (rad x₀)))
      have hS''_sub : S'' ⊆ S' := Finset.filter_subset _ S'
      have hx₀_mem_B : x₀ ∈ B x₀ (rad x₀) :=
        self_mem_strictBallFinset hb hfin hconn x₀
          (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hrad x₀ (hS' hx₀S))))
      have hx₀_not : x₀ ∉ S'' := fun hmem ↦
        Finset.disjoint_left.mp (Finset.mem_filter.mp hmem).2 hx₀_mem_B hx₀_mem_B
      have hcard_lt : S''.card < n := hcard ▸
        Finset.card_lt_card ⟨hS''_sub, fun hsub ↦ hx₀_not (hsub hx₀S)⟩
      obtain ⟨T', hT'_sub, hT'_disj, hT'_cov⟩ :=
        ih S''.card hcard_lt S'' rfl (hS''_sub.trans hS')
      refine ⟨insert x₀ T', Finset.insert_subset hx₀S (hT'_sub.trans hS''_sub), ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hT'_disj, fun y hy _ ↦ ((Finset.mem_filter.mp (hT'_sub hy)).2).symm⟩
      · intro y hy
        by_cases hdisj : Disjoint (B y (rad y)) (B x₀ (rad x₀))
        · obtain ⟨z, hzT, hyz⟩ := Finset.mem_biUnion.mp
            (hT'_cov (Finset.mem_filter.mpr ⟨hy, hdisj⟩))
          exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_insert_of_mem hzT, hyz⟩
        · obtain ⟨w, hwy, hwx₀⟩ := Finset.not_disjoint_iff.mp hdisj
          have hy1 : 1 ≤ rad y := hrad y (hS' hy)
          have hmem3 := strictBall_triple_of_inter_nonempty hconn (hle_max y hy)
            ⟨w, mem_strictBallFinset_iff.mp hwy, mem_strictBallFinset_iff.mp hwx₀⟩
            (self_mem_strictBall _ y (Nat.cast_pos.mpr (by omega)))
          exact Finset.mem_biUnion.mpr
            ⟨x₀, Finset.mem_insert_self x₀ T', mem_strictBallFinset_iff.mpr hmem3⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, Finset.Subset.refl _, by simp, Finset.Subset.refl _⟩

/-- The small-volume threshold
$v_0 = \max\bigl(\frac{3}{2}\omega, \frac{1}{2} e^{-n} \omega
(\frac{\lfloor R_0 \rfloor + 1 + \iota + n}{1 + \iota + n})^n\bigr)$
with $n := \delta \nu_{R_0 + 1}$ in the Chung–Grigor'yan–Yau subset isoperimetric theorem. -/
@[expose]
noncomputable def subsetIsoThreshold (b : X → X → ℝ) (hb : IsGraphWeight b)
    (δ ι R₀ ω : ℝ) : ℝ :=
  max (3 / 2 * ω)
    (1 / 2 * Real.exp (-(δ * relIsoDim b hb (R₀ + 1))) * ω *
      ((((⌊R₀⌋₊ + 1 : ℕ) : ℝ) + ι + δ * relIsoDim b hb (R₀ + 1)) /
        (1 + ι + δ * relIsoDim b hb (R₀ + 1))) ^ (δ * relIsoDim b hb (R₀ + 1)))

lemma subsetIsoThreshold_def (b : X → X → ℝ) (hb : IsGraphWeight b) (δ ι R₀ ω : ℝ) :
    subsetIsoThreshold b hb δ ι R₀ ω =
      max (3 / 2 * ω)
        (1 / 2 * Real.exp (-(δ * relIsoDim b hb (R₀ + 1))) * ω *
          ((((⌊R₀⌋₊ + 1 : ℕ) : ℝ) + ι + δ * relIsoDim b hb (R₀ + 1)) /
            (1 + ι + δ * relIsoDim b hb (R₀ + 1))) ^ (δ * relIsoDim b hb (R₀ + 1))) := rfl

/-- For $\omega > 0$, the small-volume threshold strictly exceeds $\omega$. -/
theorem lt_subsetIsoThreshold_of_pos (b : X → X → ℝ) (hb : IsGraphWeight b)
    (δ ι R₀ : ℝ) {ω : ℝ} (hω : 0 < ω) :
    ω < subsetIsoThreshold b hb δ ι R₀ ω := by
  rw [subsetIsoThreshold_def]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

private lemma relative_inter_growth [DecidableEq X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {δ ι R₀ : ℝ} (hP : HasPropertyP b hb δ ι R₀)
    (Ω : Finset X) (x : X) {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ R₀) :
    (1 + δ * relIsoDim b hb (R₀ + 1) / (r + ι)) *
        vertexMeasure b (Ω ∩ strictBallFinset hb hfin hP.1 x r) ≤
      vertexMeasure b (Ω ∩ strictBallFinset hb hfin hP.1 x (r + 1)) +
        relIsoDim b hb (R₀ + 1) *
          ∑ z ∈ Ω ∩ strictBallFinset hb hfin hP.1 x r,
            ∑' y, if y ∈ Ω then 0 else b z y := by
  let B₀ := strictBallFinset hb hfin hP.1 x r
  let B₁ := strictBallFinset hb hfin hP.1 x (r + 1)
  let S₀ := Ω ∩ B₀
  let ν := relIsoDim b hb (R₀ + 1)
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hP.one_le_relIsoDim_succ
  have hgreen := subset_strictBall_edgeBoundaryMeasure_ge hb hfin hP x hr₀ hr
    (S := S₀) fun z hz ↦ mem_strictBallFinset_iff.mp (Finset.mem_inter.mp hz).2
  have hsplit : edgeBoundaryMeasure b S₀ =
      (∑ z ∈ S₀, ∑' y, if y ∈ Ω then 0 else b z y) +
        ∑ z ∈ S₀, ∑ y ∈ Ω ∩ (B₁ \ B₀), b z y := by
    rw [edgeBoundaryMeasure_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzB₀ := mem_strictBallFinset_iff.mp (Finset.mem_inter.mp hz).2
    let f₁ : X → ℝ := fun y ↦ if y ∈ Ω then 0 else b z y
    let f₂ : X → ℝ := fun y ↦ if y ∈ Ω ∧ y ∉ B₀ then b z y else 0
    have hf₁ : Summable f₁ := Summable.of_nonneg_of_le
      (fun y ↦ by dsimp [f₁]; split_ifs <;> [exact le_rfl; exact hb.nonneg z y])
      (fun y ↦ by dsimp [f₁]; split_ifs <;> [exact hb.nonneg z y; exact le_rfl]) (hb.summable z)
    have hf₂ : Summable f₂ := summable_of_ne_finset_zero (s := Ω) fun y hy ↦ by simp [f₂, hy]
    have hfeq : (fun y ↦ if y ∈ S₀ then 0 else b z y) = fun y ↦ f₁ y + f₂ y := by
      ext y; dsimp only [f₁, f₂, S₀]
      by_cases hyΩ : y ∈ Ω <;> by_cases hyB : y ∈ B₀ <;> simp [hyΩ, hyB]
    rw [hfeq, hf₁.tsum_add hf₂]; congr 1
    rw [tsum_eq_sum (s := Ω ∩ (B₁ \ B₀))]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      rcases Finset.mem_inter.mp hy with ⟨hyΩ, hy_diff⟩
      simp [f₂, hyΩ, (Finset.mem_sdiff.mp hy_diff).2]
    · intro y hy
      dsimp only [f₂]
      split_ifs with hcond
      · have hge : r + 1 ≤ ((supportGraph b hb).dist x y : ℝ) := not_lt.mp fun hlt ↦
          hy (Finset.mem_inter.mpr ⟨hcond.1,
            Finset.mem_sdiff.mpr ⟨mem_strictBallFinset_iff.mpr hlt, hcond.2⟩⟩)
        by_contra hbne
        have hadj := (supportGraph_adj b hb z y).mpr (lt_of_le_of_ne (hb.nonneg z y) (Ne.symm hbne))
        linarith [(abs_le.mp (abs_dist_sub_dist_le_one_of_adj hP.1 x hadj)).2]
      · rfl
  have hshell : ∑ z ∈ S₀, ∑ y ∈ Ω ∩ (B₁ \ B₀), b z y ≤
      (vertexMeasure b (Ω ∩ B₁) - vertexMeasure b S₀) / ν := by
    rw [Finset.sum_comm]
    have hsdiff : Ω ∩ (B₁ \ B₀) = (Ω ∩ B₁) \ S₀ := by
      ext y; simp only [S₀, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hsub_inter : S₀ ⊆ Ω ∩ B₁ :=
      Finset.inter_subset_inter_left (strictBallFinset_mono (by linarith : r ≤ r + 1))
    rw [← vertexMeasure_sdiff b hsub_inter, ← hsdiff, vertexMeasure_def,
      div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rcases Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2 with ⟨hy1, hy0⟩
    have hle_B₀ : ∑ z ∈ S₀, b z y ≤ ∑ z ∈ B₀, b y z := by
      rw [Finset.sum_congr rfl fun z _ ↦ hb.symm z y]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun z _ _ ↦ hb.nonneg y z
    have hin := sum_strictBall_toFinset_eq_inwardWeight hb
      (finite_strictBall_supportGraph hb hfin hP.1 x r)
      (fun h ↦ hy0 (mem_strictBallFinset_iff.mpr h)) (mem_strictBallFinset_iff.mp hy1)
    have hy_mem : y ∈ strictBall (supportGraph b hb) x (R₀ + 1) :=
      mem_strictBall_iff.mpr ((mem_strictBallFinset_iff.mp hy1).trans_le (by linarith))
    have hy_ne : y ≠ x := fun h ↦ hy0 (h ▸ self_mem_strictBallFinset hb hfin hP.1 x hr₀)
    rw [← div_eq_mul_inv]
    exact (hle_B₀.trans_eq hin).trans
      (inwardWeight_le_weightedDegree_div_relIsoDim hb hP.1 hy_mem hy_ne)
  have hcomb : δ / (r + ι) * vertexMeasure b S₀ ≤
      (∑ z ∈ S₀, ∑' y, if y ∈ Ω then 0 else b z y) +
        (vertexMeasure b (Ω ∩ B₁) - vertexMeasure b S₀) / ν := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb hν_pos.le
  rw [mul_add, mul_div_cancel₀ _ hν_pos.ne',
    show ν * (δ / (r + ι) * vertexMeasure b S₀) = δ * ν / (r + ι) * vertexMeasure b S₀ by ring]
    at hmul
  linarith

private lemma prod_Ico_triple_le_exp {ι n : ℝ} (hι : 0 < ι) (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j) :
    ∏ i ∈ Finset.Ico j (3 * j), (1 + n / ((i : ℝ) + ι)) ≤ Real.exp (3 / 2 * n) := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hj)
  have hp : ∏ i ∈ Finset.Ico j (3 * j), (1 + n / ((i : ℝ) + ι)) ≤
      ∏ i ∈ Finset.Ico j (3 * j), Real.exp (n / ((i : ℝ) + ι)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun i _ ↦ by linarith [Real.add_one_le_exp (n / ((i : ℝ) + ι))]
  have hprod_exp : ∏ i ∈ Finset.Ico j (3 * j), (1 + n / ((i : ℝ) + ι)) ≤
      Real.exp (n * ∑ i ∈ Finset.Ico j (3 * j), 1 / ((i : ℝ) + ι)) := by
    refine hp.trans_eq ?_
    rw [← Real.exp_sum, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_one_div _ _)
  rw [← Finset.sum_Ico_consecutive _ (by omega : j ≤ 2 * j) (by omega : 2 * j ≤ 3 * j)]
    at hprod_exp
  have h1 : ∑ i ∈ Finset.Ico j (2 * j), 1 / ((i : ℝ) + ι) ≤ 1 := by
    calc ∑ i ∈ Finset.Ico j (2 * j), 1 / ((i : ℝ) + ι)
        ≤ ∑ _i ∈ Finset.Ico j (2 * j), 1 / (j : ℝ) := Finset.sum_le_sum fun i hi ↦
          one_div_le_one_div_of_le hj_pos
            (by linarith [show (j : ℝ) ≤ (i : ℝ) from Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1])
      _ = 1 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            show 2 * j - j = j by omega, mul_one_div_cancel hj_pos.ne']
  have h2 : ∑ i ∈ Finset.Ico (2 * j) (3 * j), 1 / ((i : ℝ) + ι) ≤ 1 / 2 := by
    calc ∑ i ∈ Finset.Ico (2 * j) (3 * j), 1 / ((i : ℝ) + ι)
        ≤ ∑ _i ∈ Finset.Ico (2 * j) (3 * j), 1 / (2 * (j : ℝ)) := Finset.sum_le_sum fun i hi ↦ by
          have hij : ((2 * j : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1
          push_cast at hij
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 1 / 2 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 3 * j - 2 * j = j by omega]
          field_simp [hj_pos.ne']
  exact hprod_exp.trans (Real.exp_le_exp.mpr (by nlinarith))

private lemma sum_biUnion_le_of_nonneg [DecidableEq X] {ι' : Type*} (T : Finset ι')
    (F : ι' → Finset X) {w : X → ℝ} (hw : ∀ z, 0 ≤ w z) :
    ∑ z ∈ T.biUnion F, w z ≤ ∑ x ∈ T, ∑ z ∈ F x, w z := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ z ∈ F a ∪ s.biUnion F, w z ≤ ∑ z ∈ F a, w z + ∑ z ∈ s.biUnion F, w z := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun z _ ↦ hw z)
    linarith

private lemma subset_iso_small_case {b : X → X → ℝ} (hb : IsGraphWeight b)
    {n D ω : ℝ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hω_pos : 0 < ω)
    (hω : ∀ x : X, ω ≤ weightedDegree b x) {Ω : Finset X} (hΩ_ne : Ω.Nonempty)
    (hsmall : vertexMeasure b Ω ≤ 3 / 2 * ω) :
    ω ^ (1 / n) / D * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hcard1 : Ω.card = 1 := by
    by_contra hne1
    have hpos_c : 0 < Ω.card := Finset.card_pos.mpr hΩ_ne
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Ω.card)
    have h2ω : 2 * ω ≤ vertexMeasure b Ω := by
      calc 2 * ω ≤ weightedDegree b x + weightedDegree b y := by linarith [hω x, hω y]
        _ = vertexMeasure b {x, y} := by rw [vertexMeasure_def, Finset.sum_pair hxy]
        _ ≤ vertexMeasure b Ω := vertexMeasure_mono hb
            (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    linarith
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
  have hdeg_pos : 0 < weightedDegree b x := hω_pos.trans_le (hω x)
  rw [vertexMeasure_singleton, edgeBoundaryMeasure_singleton hb x]
  have hrpow : ω ^ (1 / n) * (weightedDegree b x) ^ (1 - 1 / n) ≤ weightedDegree b x := by
    calc ω ^ (1 / n) * (weightedDegree b x) ^ (1 - 1 / n)
        ≤ (weightedDegree b x) ^ (1 / n) * (weightedDegree b x) ^ (1 - 1 / n) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hω_pos.le (hω x) (by positivity))
            (Real.rpow_nonneg hdeg_pos.le (1 - 1 / n))
      _ = weightedDegree b x := by rw [← Real.rpow_add hdeg_pos, add_sub_cancel, Real.rpow_one]
  calc ω ^ (1 / n) / D * (weightedDegree b x) ^ (1 - 1 / n)
      = (ω ^ (1 / n) * (weightedDegree b x) ^ (1 - 1 / n)) / D := by ring
    _ ≤ weightedDegree b x / 1 := div_le_div₀ hdeg_pos.le hrpow zero_lt_one hD
    _ = weightedDegree b x := div_one _

private lemma exists_scale_R_of_large_volume {ι n ω V : ℝ} {M : ℕ}
    (hι : 1 ≤ ι) (hn : 1 ≤ n) (hω_pos : 0 < ω) (hsmall : 3 / 2 * ω < V)
    (hV_M : V ≤ 1 / 2 * Real.exp (-n) * ω * (((M : ℝ) + ι + n) / (1 + ι + n)) ^ n) :
    ∃ R : ℕ, 3 ≤ R ∧ R ≤ M ∧
      V ≤ 1 / 2 * Real.exp (-n) * ω * (((R : ℝ) + ι + n) / (1 + ι + n)) ^ n ∧
      ω ^ (1 / n) / (2 * Real.exp 1 * (1 + ι + n)) * V ^ (1 - 1 / n) ≤ V / ((R : ℝ) + ι) := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hV_pos : 0 < V := by linarith
  let g : ℕ → ℝ := fun j ↦ 1 / 2 * Real.exp (-n) * ω * (((j : ℝ) + ι + n) / (1 + ι + n)) ^ n
  have hg_le2 : ∀ j : ℕ, j ≤ 2 → g j < V := fun j hj ↦ by
    have hj_cast : (j : ℝ) ≤ 2 := Nat.cast_le.mpr hj
    have hden : 0 < 1 + ι + n := by linarith
    have hfrac : ((j : ℝ) + ι + n) / (1 + ι + n) ≤ 1 + 1 / ((1 + ι) + n) := by
      calc ((j : ℝ) + ι + n) / (1 + ι + n)
          ≤ (2 + ι + n) / (1 + ι + n) := div_le_div_of_nonneg_right (by linarith) hden.le
        _ = 1 + 1 / ((1 + ι) + n) := by field_simp [hden.ne']; ring
    have hrpow_e : (((j : ℝ) + ι + n) / (1 + ι + n)) ^ n ≤ Real.exp 1 :=
      (Real.rpow_le_rpow (by positivity) hfrac hn_pos.le).trans
        ((one_add_inv_rpow_le_exp (by linarith) hn_pos).trans
          (Real.exp_le_exp.mpr ((div_le_one (by linarith)).mpr (by linarith))))
    have hexp_le : Real.exp (-n) * Real.exp 1 ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hgj : g j ≤ 1 / 2 * ω := by
      calc g j ≤ 1 / 2 * Real.exp (-n) * ω * Real.exp 1 :=
            mul_le_mul_of_nonneg_left hrpow_e (by positivity)
        _ = 1 / 2 * ω * (Real.exp (-n) * Real.exp 1) := by ring
        _ ≤ 1 / 2 * ω * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 1 / 2 * ω := mul_one _
    linarith
  have hex_R : ∃ k : ℕ, V ≤ g k := ⟨M, hV_M⟩
  let R : ℕ := Nat.find hex_R
  have hR_spec : V ≤ g R := Nat.find_spec hex_R
  have hR_le_M : R ≤ M := Nat.find_min' hex_R hV_M
  have hR_ge3 : 3 ≤ R := by by_contra hlt3; exact not_lt_of_ge hR_spec (hg_le2 R (by omega))
  have hR_min : g (R - 1) < V := not_le.mp (Nat.find_min hex_R (by omega : R - 1 < R))
  refine ⟨R, hR_ge3, hR_le_M, hR_spec, ?_⟩
  have hsub_cast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
  have h1 : 1 / 2 * Real.exp (-n) * ω * (((R : ℝ) + ι) / (1 + ι + n)) ^ n ≤ V :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith) (by linarith)) hn_pos.le)
      (by positivity)).trans hR_min.le
  have h2 : (((R : ℝ) + ι) / (1 + ι + n)) ^ n ≤ 2 * Real.exp n * V / ω := by
    rw [le_div_iff₀ hω_pos]
    have hexp_cancel : Real.exp n * Real.exp (-n) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (((R : ℝ) + ι) / (1 + ι + n)) ^ n * ω
        = (Real.exp n * Real.exp (-n)) *
            ((((R : ℝ) + ι) / (1 + ι + n)) ^ n * ω) := by rw [hexp_cancel, one_mul]
      _ = 2 * Real.exp n *
            (1 / 2 * Real.exp (-n) * ω * (((R : ℝ) + ι) / (1 + ι + n)) ^ n) := by ring
      _ ≤ 2 * Real.exp n * V := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hroot := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 1 / n)
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hn_pos.ne', Real.rpow_one,
    Real.div_rpow (by positivity) hω_pos.le, Real.mul_rpow (by positivity) hV_pos.le,
    Real.mul_rpow (by norm_num) (Real.exp_pos n).le,
    show (Real.exp n) ^ (1 / n) = Real.exp 1 by
      rw [Real.rpow_def_of_pos (Real.exp_pos n), Real.log_exp, mul_one_div_cancel hn_pos.ne']]
    at hroot
  have h2pow : (2 : ℝ) ^ (1 / n) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hn_pos).mpr hn)).trans_eq
      (Real.rpow_one 2)
  have h3 : ((R : ℝ) + ι) / (1 + ι + n) ≤ (2 * Real.exp 1 * V ^ (1 / n)) / ω ^ (1 / n) :=
    hroot.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2pow (Real.exp_pos 1).le) (by positivity)) (by positivity))
  have hcross : ((R : ℝ) + ι) * ω ^ (1 / n) ≤ 2 * Real.exp 1 * V ^ (1 / n) * (1 + ι + n) :=
    (div_le_div_iff₀ (by linarith : 0 < 1 + ι + n) (by positivity : 0 < ω ^ (1 / n))).mp h3
  have hmulV : ((R : ℝ) + ι) * ω ^ (1 / n) * V ^ (1 - 1 / n) ≤
      2 * Real.exp 1 * (1 + ι + n) * V := by
    have hVV : V ^ (1 / n) * V ^ (1 - 1 / n) = V := by
      rw [← Real.rpow_add hV_pos, add_sub_cancel, Real.rpow_one]
    calc ((R : ℝ) + ι) * ω ^ (1 / n) * V ^ (1 - 1 / n)
        ≤ 2 * Real.exp 1 * V ^ (1 / n) * (1 + ι + n) * V ^ (1 - 1 / n) :=
          mul_le_mul_of_nonneg_right hcross (Real.rpow_nonneg hV_pos.le (1 - 1 / n))
      _ = 2 * Real.exp 1 * (1 + ι + n) * (V ^ (1 / n) * V ^ (1 - 1 / n)) := by ring
      _ = 2 * Real.exp 1 * (1 + ι + n) * V := by rw [hVV]
  rw [le_div_iff₀ (by positivity : 0 < (R : ℝ) + ι), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < 2 * Real.exp 1 * (1 + ι + n))]
  linarith

private lemma tildePhi_gt_rpow {ι n ω : ℝ} {R : ℕ}
    (hι : 1 ≤ ι) (hn_pos : 0 < n) (hω_pos : 0 < ω) (hR : 1 ≤ R) :
    1 / 2 * Real.exp (-n) * ω * (((R : ℝ) + ι + n) / (1 + ι + n)) ^ n <
      1 / 2 * ω * ∏ i ∈ Finset.Ico 1 R, (1 + n / ((i : ℝ) + ι) - n / (2 * ((R : ℝ) + ι))) := by
  let a : ℕ → ℝ := fun i ↦ 1 + n / ((i : ℝ) + ι) - n / (2 * ((R : ℝ) + ι))
  let θ : ℕ → ℝ := fun i ↦ (n / (2 * ((R : ℝ) + ι))) / (1 + n / ((i : ℝ) + ι))
  have ha_eq : ∀ i : ℕ, a i = (1 + n / ((i : ℝ) + ι)) * (1 - θ i) := fun i ↦ by
    dsimp only [a, θ]; field_simp [(show 1 + n / ((i : ℝ) + ι) ≠ 0 by positivity)]
  have hθ_bounds : ∀ i ∈ Finset.Ico 1 R,
      0 ≤ θ i ∧ θ i ≤ 1 / 2 ∧ θ i ≤ n / (2 * ((R : ℝ) + ι)) := fun i hi ↦ by
    have hiR : (i : ℝ) + ι ≤ (R : ℝ) + ι := by
      linarith [show (i : ℝ) ≤ (R : ℝ) from Nat.cast_le.mpr (Finset.mem_Ico.mp hi).2.le]
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have hle_div := div_le_div_of_nonneg_left hn_pos.le (by positivity) hiR
      have hhalf : n / (2 * ((R : ℝ) + ι)) = 1 / 2 * (n / ((R : ℝ) + ι)) := by field_simp
      linarith
    · have hpos_div : 0 ≤ n / ((i : ℝ) + ι) := by positivity
      exact div_le_self (by positivity) (by linarith)
  have hle_prod : ∏ _i ∈ Finset.Ico 1 R, Real.exp (-(n / ((R : ℝ) + ι))) ≤
      ∏ i ∈ Finset.Ico 1 R, (1 - θ i) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦ ?_
    rcases hθ_bounds i hi with ⟨h0, h12, htop⟩
    have h2top : 2 * θ i ≤ n / ((R : ℝ) + ι) := by
      have h := mul_le_mul_of_nonneg_left htop (by norm_num : (0 : ℝ) ≤ 2)
      rwa [show 2 * (n / (2 * ((R : ℝ) + ι))) = n / ((R : ℝ) + ι) by field_simp] at h
    exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_two_mul_le_one_sub h0 h12)
  have hstrict_exp : Real.exp (-n) <
      ∏ _i ∈ Finset.Ico 1 R, Real.exp (-(n / ((R : ℝ) + ι))) := by
    rw [← Real.exp_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    refine Real.exp_lt_exp.mpr ?_
    have hlt_R : ((R - 1 : ℕ) : ℝ) < (R : ℝ) + ι := by
      linarith [show ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) from Nat.cast_le.mpr (Nat.sub_le R 1)]
    have hdiv_lt : ((R - 1 : ℕ) : ℝ) / ((R : ℝ) + ι) < 1 := (div_lt_one (by positivity)).mpr hlt_R
    have hmul_lt : ((R - 1 : ℕ) : ℝ) * (n / ((R : ℝ) + ι)) < n := by
      calc ((R - 1 : ℕ) : ℝ) * (n / ((R : ℝ) + ι))
          = (((R - 1 : ℕ) : ℝ) / ((R : ℝ) + ι)) * n := by ring
        _ < 1 * n := mul_lt_mul_of_pos_right hdiv_lt hn_pos
        _ = n := one_mul n
    linarith
  have hprod_θ : Real.exp (-n) < ∏ i ∈ Finset.Ico 1 R, (1 - θ i) := hstrict_exp.trans_le hle_prod
  have hφ_split : ∏ i ∈ Finset.Ico 1 R, a i =
      (∏ i ∈ Finset.Ico 1 R, (1 + n / ((i : ℝ) + ι))) * ∏ i ∈ Finset.Ico 1 R, (1 - θ i) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ ha_eq i
  have hφ_rpow := rpow_div_le_prod_one_add_div (lt_of_lt_of_le zero_lt_one hι) hn_pos hR
  have hprod_strict : Real.exp (-n) * (((R : ℝ) + ι + n) / (1 + ι + n)) ^ n <
      ∏ i ∈ Finset.Ico 1 R, a i := by
    rw [hφ_split]
    calc Real.exp (-n) * (((R : ℝ) + ι + n) / (1 + ι + n)) ^ n
        ≤ Real.exp (-n) * ∏ i ∈ Finset.Ico 1 R, (1 + n / ((i : ℝ) + ι)) :=
          mul_le_mul_of_nonneg_left hφ_rpow (Real.exp_pos _).le
      _ < (∏ i ∈ Finset.Ico 1 R, (1 - θ i)) * ∏ i ∈ Finset.Ico 1 R, (1 + n / ((i : ℝ) + ι)) :=
          mul_lt_mul_of_pos_right hprod_θ (Finset.prod_pos fun _ _ ↦ by positivity)
      _ = (∏ i ∈ Finset.Ico 1 R, (1 + n / ((i : ℝ) + ι))) * ∏ i ∈ Finset.Ico 1 R, (1 - θ i) :=
          mul_comm _ _
  calc 1 / 2 * Real.exp (-n) * ω * (((R : ℝ) + ι + n) / (1 + ι + n)) ^ n
      = 1 / 2 * ω * (Real.exp (-n) * (((R : ℝ) + ι + n) / (1 + ι + n)) ^ n) := by ring
    _ < 1 / 2 * ω * ∏ i ∈ Finset.Ico 1 R, a i :=
        mul_lt_mul_of_pos_left hprod_strict (by positivity)

private lemma prod_Ico_mono_right {f : ℕ → ℝ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ∀ i, 1 ≤ f i) :
    ∏ i ∈ Finset.Ico a b, f i ≤ ∏ i ∈ Finset.Ico a c, f i := by
  rw [← Finset.prod_Ico_consecutive f hab hbc]
  have h1 : 1 ≤ ∏ i ∈ Finset.Ico b c, f i :=
    Finset.prod_const_one.symm.trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ hf i)
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (hf i)) h1

private lemma exists_good_radius_on_subset [DecidableEq X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) {δ ι R₀ ω : ℝ}
    (hP : HasPropertyP b hb δ ι R₀)
    (hω_pos : 0 < ω) (hω : ∀ x : X, ω ≤ weightedDegree b x) (Ω : Finset X)
    {R : ℕ} (hR_ge3 : 3 ≤ R) (hR_le_M : R ≤ ⌊R₀⌋₊ + 1)
    (hR_spec : vertexMeasure b Ω ≤
      1 / 2 * Real.exp (-(δ * relIsoDim b hb (R₀ + 1))) * ω *
        (((R : ℝ) + ι + δ * relIsoDim b hb (R₀ + 1)) /
          (1 + ι + δ * relIsoDim b hb (R₀ + 1))) ^ (δ * relIsoDim b hb (R₀ + 1))) :
    ∃ rad : X → ℕ,
      (∀ x ∈ Ω, 1 ≤ rad x) ∧
      (∀ x ∈ Ω,
        δ * relIsoDim b hb (R₀ + 1) / (2 * ((R : ℝ) + ι)) *
            vertexMeasure b (Ω ∩ strictBallFinset hb hfin hP.1 x (rad x : ℝ)) ≤
          relIsoDim b hb (R₀ + 1) *
            ∑ z ∈ Ω ∩ strictBallFinset hb hfin hP.1 x (rad x : ℝ),
              ∑' y, if y ∈ Ω then 0 else b z y) ∧
      (∀ x ∈ Ω,
        vertexMeasure b (Ω ∩ strictBallFinset hb hfin hP.1 x ((3 * rad x : ℕ) : ℝ)) ≤
          Real.exp (3 / 2 * (δ * relIsoDim b hb (R₀ + 1))) *
            vertexMeasure b (Ω ∩ strictBallFinset hb hfin hP.1 x (rad x : ℝ))) := by
  rcases (hasPropertyP_iff b hb δ ι R₀).mp hP with ⟨-, hι, -, hR₀, -, -, hn⟩
  let ν := relIsoDim b hb (R₀ + 1)
  let n := δ * ν
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  let u : X → ℝ → ℝ := fun x r ↦ vertexMeasure b (Ω ∩ strictBallFinset hb hfin hP.1 x r)
  let s : X → ℝ → ℝ := fun x r ↦
    ∑ z ∈ Ω ∩ strictBallFinset hb hfin hP.1 x r, ∑' y, if y ∈ Ω then 0 else b z y
  let a : ℕ → ℝ := fun i ↦ 1 + n / ((i : ℝ) + ι) - n / (2 * ((R : ℝ) + ι))
  let φ_tilde : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.Ico 1 k, a i
  have ha_pos : ∀ i < R, 0 < a i := fun i hi ↦ by
    have hiR : (i : ℝ) + ι ≤ (R : ℝ) + ι := by
      linarith [show (i : ℝ) ≤ (R : ℝ) from Nat.cast_le.mpr hi.le]
    have hdiv : n / (2 * ((R : ℝ) + ι)) < n / ((i : ℝ) + ι) :=
      div_lt_div_of_pos_left hn_pos (by positivity) (by linarith)
    dsimp only [a]; linarith
  have hV_lt_φR : vertexMeasure b Ω < 1 / 2 * ω * φ_tilde R :=
    hR_spec.trans_lt (tildePhi_gt_rpow hι hn_pos hω_pos (by omega))
  let cand : X → Finset ℕ := fun x ↦
    (Finset.Icc 1 (R - 1)).filter (fun k ↦ 1 / 2 * ω * φ_tilde k ≤ u x (k : ℝ))
  have hcand_ne : ∀ x ∈ Ω, (cand x).Nonempty := fun x hx ↦ by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
    have hφ1 : φ_tilde 1 = 1 := by simp [φ_tilde]
    have hu1 : u x (1 : ℝ) = weightedDegree b x := by
      dsimp only [u]
      rw [strictBallFinset_eq_singleton_of_le_one hb hfin hP.1 x zero_lt_one le_rfl,
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hx), vertexMeasure_singleton]
    rw [hφ1, mul_one, Nat.cast_one, hu1]
    linarith [hω x]
  let rad : X → ℕ := fun x ↦ if hx : x ∈ Ω then (cand x).max' (hcand_ne x hx) else 1
  have hrad_mem : ∀ x ∈ Ω, rad x ∈ cand x := fun x hx ↦ by
    simp only [rad, hx, ↓reduceDIte]; exact Finset.max'_mem (cand x) (hcand_ne x hx)
  have hrad_ge1 : ∀ x ∈ Ω, 1 ≤ rad x := fun x hx ↦
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hrad_mem x hx)).1).1
  have hrad_lt_R : ∀ x ∈ Ω, rad x ≤ R - 1 := fun x hx ↦
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hrad_mem x hx)).1).2
  have hrad_low : ∀ x ∈ Ω, 1 / 2 * ω * φ_tilde (rad x) ≤ u x (rad x : ℝ) := fun x hx ↦
    (Finset.mem_filter.mp (hrad_mem x hx)).2
  have hrad_above : ∀ x ∈ Ω, ∀ k : ℕ, rad x < k → k ≤ R →
      u x (k : ℝ) ≤ 1 / 2 * ω * φ_tilde k := fun x hx k hjk hkR ↦ by
    by_cases hk_lt : k ≤ R - 1
    · by_contra hgt; push Not at hgt
      have hj1 : 1 ≤ rad x := hrad_ge1 x hx
      have hk_in : k ∈ cand x :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk_lt⟩, hgt.le⟩
      have hle_max : k ≤ rad x := by
        simp only [rad, hx, ↓reduceDIte]; exact Finset.le_max' (cand x) k hk_in
      omega
    · obtain rfl : k = R := by omega
      exact (vertexMeasure_mono hb Finset.inter_subset_left).trans hV_lt_φR.le
  refine ⟨rad, hrad_ge1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hj1 := hrad_ge1 x hx
    have hjR := hrad_lt_R x hx
    have hjR₀ : (rad x : ℝ) ≤ R₀ :=
      (Nat.cast_le.mpr (by omega : rad x ≤ ⌊R₀⌋₊)).trans (Nat.floor_le hR₀.le)
    have hrel := relative_inter_growth hb hfin hP Ω x (Nat.cast_pos.mpr (by omega)) hjR₀
    change (1 + n / ((rad x : ℝ) + ι)) * u x (rad x : ℝ) ≤
      u x ((rad x : ℝ) + 1) + ν * s x (rad x : ℝ) at hrel
    have hup := hrad_above x hx (rad x + 1) (by omega) (by omega)
    dsimp only [φ_tilde] at hup
    rw [Finset.prod_Ico_succ_top hj1 a] at hup
    have hu_succ : u x ((rad x : ℝ) + 1) ≤ a (rad x) * u x (rad x : ℝ) := by
      rw [show (rad x : ℝ) + 1 = ((rad x + 1 : ℕ) : ℝ) by push_cast; rfl]
      exact (by linarith : u x ((rad x + 1 : ℕ) : ℝ) ≤
        (1 / 2 * ω * φ_tilde (rad x)) * a (rad x)).trans
        ((mul_le_mul_of_nonneg_right (hrad_low x hx) (ha_pos (rad x) (by omega)).le).trans_eq
          (mul_comm _ _))
    have hexp_a : a (rad x) * u x (rad x : ℝ) =
        (1 + n / ((rad x : ℝ) + ι)) * u x (rad x : ℝ) -
          n / (2 * ((R : ℝ) + ι)) * u x (rad x : ℝ) := by dsimp only [a]; ring
    change n / (2 * ((R : ℝ) + ι)) * u x (rad x : ℝ) ≤ ν * s x (rad x : ℝ)
    linarith
  · let j := rad x
    have hj1 := hrad_ge1 x hx
    have hjR := hrad_lt_R x hx
    let K : ℕ := min (3 * j) R
    have hjK : j ≤ K := le_min (by omega) (by omega)
    have hu_le_K : u x ((3 * j : ℕ) : ℝ) ≤ 1 / 2 * ω * φ_tilde K := by
      by_cases h3R : 3 * j ≤ R
      · rw [show K = 3 * j from min_eq_left h3R]; exact hrad_above x hx (3 * j) (by omega) h3R
      · rw [show K = R from min_eq_right (by omega)]
        exact (vertexMeasure_mono hb Finset.inter_subset_left).trans hV_lt_φR.le
    have hφ_K : φ_tilde K = φ_tilde j * ∏ i ∈ Finset.Ico j K, a i :=
      (Finset.prod_Ico_consecutive a hj1 hjK).symm
    have h1 : ∏ i ∈ Finset.Ico j K, a i ≤ ∏ i ∈ Finset.Ico j K, (1 + n / ((i : ℝ) + ι)) :=
      Finset.prod_le_prod₀
        (fun i hi ↦ (ha_pos i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (min_le_right _ _))).le)
        fun i _ ↦ by dsimp only [a]; linarith [show 0 ≤ n / (2 * ((R : ℝ) + ι)) by positivity]
    have h2 : ∏ i ∈ Finset.Ico j K, (1 + n / ((i : ℝ) + ι)) ≤
        ∏ i ∈ Finset.Ico j (3 * j), (1 + n / ((i : ℝ) + ι)) :=
      prod_Ico_mono_right hjK (min_le_left _ _) fun i ↦ by
        linarith [show 0 ≤ n / ((i : ℝ) + ι) by positivity]
    have hprod_K : ∏ i ∈ Finset.Ico j K, a i ≤ Real.exp (3 / 2 * n) :=
      (h1.trans h2).trans (prod_Ico_triple_le_exp (lt_of_lt_of_le zero_lt_one hι) hn_pos hj1)
    change u x ((3 * j : ℕ) : ℝ) ≤ Real.exp (3 / 2 * n) * u x (j : ℝ)
    calc u x ((3 * j : ℕ) : ℝ)
        ≤ (∏ i ∈ Finset.Ico j K, a i) * (1 / 2 * ω * φ_tilde j) := by linarith [hφ_K ▸ hu_le_K]
      _ ≤ Real.exp (3 / 2 * n) * u x (j : ℝ) :=
          mul_le_mul hprod_K (hrad_low x hx) (by
            have : 0 < φ_tilde j := Finset.prod_pos fun i hi ↦
              ha_pos i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (by omega))
            positivity) (Real.exp_pos _).le

/-- **Chung–Grigor'yan–Yau small-volume subset isoperimetric inequality**: under Property
$P(\delta, \iota, R_0)$ (so $n := \delta \nu_{R_0 + 1} \ge 1$) and uniform degree lower bound
$\deg_b(x) \ge \omega > 0$, every nonempty finite vertex set $\Omega \subseteq X$ with
$\mu(\Omega) \le v_0$ satisfies
$\frac{\omega^{1 / n}}{4^{n + 3} \nu_{R_0 + 1} \iota e^{2 n}} \mu(\Omega)^{1 - 1 / n}
\le \sigma(\partial \Omega)$. -/
theorem subset_isoperimetric_of_hasPropertyP {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) {δ ι R₀ ω : ℝ}
    (hP : HasPropertyP b hb δ ι R₀)
    (hω_pos : 0 < ω) (hω : ∀ x : X, ω ≤ weightedDegree b x)
    {Ω : Finset X} (hΩ_ne : Ω.Nonempty)
    (hΩ : vertexMeasure b Ω ≤ subsetIsoThreshold b hb δ ι R₀ ω) :
    ω ^ (1 / (δ * relIsoDim b hb (R₀ + 1))) /
        (4 ^ (δ * relIsoDim b hb (R₀ + 1) + 3) * relIsoDim b hb (R₀ + 1) * ι *
          Real.exp (2 * (δ * relIsoDim b hb (R₀ + 1)))) *
        (vertexMeasure b Ω) ^ (1 - 1 / (δ * relIsoDim b hb (R₀ + 1))) ≤
      edgeBoundaryMeasure b Ω := by
  classical
  let ν := relIsoDim b hb (R₀ + 1)
  let n := δ * ν
  let D := (4 : ℝ) ^ (n + 3) * ν * ι * Real.exp (2 * n)
  rcases (hasPropertyP_iff b hb δ ι R₀).mp hP with ⟨-, hι, -, -, -, -, hn⟩
  have hν1 : 1 ≤ ν := hP.one_le_relIsoDim_succ
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν1
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hD_ge_one : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by linarith)) hν1) hι)
    (Real.one_le_exp (by linarith))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge_one
  change ω ^ (1 / n) / D * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω
  by_cases hsmall : vertexMeasure b Ω ≤ 3 / 2 * ω
  · exact subset_iso_small_case hb hn hD_ge_one hω_pos hω hΩ_ne hsmall
  · push Not at hsmall
    let V := vertexMeasure b Ω
    have hV_pos : 0 < V := by linarith
    have hV_M : V ≤ 1 / 2 * Real.exp (-n) * ω *
        (((((⌊R₀⌋₊ + 1 : ℕ) : ℝ) + ι + n) / (1 + ι + n))) ^ n := by
      rw [subsetIsoThreshold_def] at hΩ
      rcases max_choice (3 / 2 * ω)
          (1 / 2 * Real.exp (-n) * ω * (((((⌊R₀⌋₊ + 1 : ℕ) : ℝ) + ι + n) / (1 + ι + n))) ^ n)
        with hm | hm <;> [linarith [hm ▸ hΩ]; exact hm ▸ hΩ]
    obtain ⟨R, hR_ge3, hR_le_M, hR_spec, hR_rpow⟩ :=
      exists_scale_R_of_large_volume hι hn hω_pos hsmall hV_M
    obtain ⟨rad, hrad_ge1, hpoint_s, hpoint_u⟩ :=
      exists_good_radius_on_subset hb hfin hP hω_pos hω Ω hR_ge3 hR_le_M hR_spec
    let u : X → ℝ → ℝ := fun x r ↦ vertexMeasure b (Ω ∩ strictBallFinset hb hfin hP.1 x r)
    let s : X → ℝ → ℝ := fun x r ↦
      ∑ z ∈ Ω ∩ strictBallFinset hb hfin hP.1 x r, ∑' y, if y ∈ Ω then 0 else b z y
    obtain ⟨T, hT_sub, hT_disj, hT_cov⟩ :=
      vitali_covering_strictBallFinset hb hfin hP.1 (Finset.Subset.refl Ω) hrad_ge1
    have hsum_s_le : ∑ x ∈ T, s x (rad x : ℝ) ≤ edgeBoundaryMeasure b Ω := by
      let F : X → Finset X := fun x ↦ Ω ∩ strictBallFinset hb hfin hP.1 x (rad x : ℝ)
      have hF_disj : (T : Set X).PairwiseDisjoint F := fun x hx y hy hxy ↦
        (hT_disj hx hy hxy).mono Finset.inter_subset_right Finset.inter_subset_right
      change ∑ x ∈ T, ∑ z ∈ F x, (∑' y, if y ∈ Ω then 0 else b z y) ≤ edgeBoundaryMeasure b Ω
      rw [← Finset.sum_biUnion hF_disj, edgeBoundaryMeasure_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
        fun z _ _ ↦ tsum_nonneg fun y ↦ by split_ifs <;> [exact le_rfl; exact hb.nonneg z y]
    have hV_le_sum : V ≤ Real.exp (3 / 2 * n) * ∑ x ∈ T, u x (rad x : ℝ) := by
      let G₃ : X → Finset X := fun x ↦
        Ω ∩ strictBallFinset hb hfin hP.1 x ((3 * rad x : ℕ) : ℝ)
      have hΩ_sub : Ω ⊆ T.biUnion G₃ := fun y hy ↦ by
        obtain ⟨x, hxT, hyx⟩ := Finset.mem_biUnion.mp (hT_cov hy)
        exact Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_inter.mpr ⟨hy, hyx⟩⟩
      calc V ≤ vertexMeasure b (T.biUnion G₃) := vertexMeasure_mono hb hΩ_sub
        _ ≤ ∑ x ∈ T, u x ((3 * rad x : ℕ) : ℝ) :=
            sum_biUnion_le_of_nonneg T G₃ (weightedDegree_nonneg hb)
        _ ≤ ∑ x ∈ T, Real.exp (3 / 2 * n) * u x (rad x : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ hpoint_u x (hT_sub hx)
        _ = Real.exp (3 / 2 * n) * ∑ x ∈ T, u x (rad x : ℝ) := (Finset.mul_sum _ _ _).symm
    have hsum_u_s : n / (2 * ((R : ℝ) + ι)) * ∑ x ∈ T, u x (rad x : ℝ) ≤
        ν * edgeBoundaryMeasure b Ω := by
      calc n / (2 * ((R : ℝ) + ι)) * ∑ x ∈ T, u x (rad x : ℝ)
          = ∑ x ∈ T, n / (2 * ((R : ℝ) + ι)) * u x (rad x : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ T, ν * s x (rad x : ℝ) := Finset.sum_le_sum fun x hx ↦ hpoint_s x (hT_sub hx)
        _ = ν * ∑ x ∈ T, s x (rad x : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ ν * edgeBoundaryMeasure b Ω := mul_le_mul_of_nonneg_left hsum_s_le hν_pos.le
    have hσ_mid : n / (2 * ν * ((R : ℝ) + ι) * Real.exp (3 / 2 * n)) * V ≤
        edgeBoundaryMeasure b Ω := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hV_le_sum hn_pos.le
      have h2 := mul_le_mul_of_nonneg_left hsum_u_s
        (by positivity : 0 ≤ 2 * ((R : ℝ) + ι) * Real.exp (3 / 2 * n))
      have hl : 2 * ((R : ℝ) + ι) * Real.exp (3 / 2 * n) *
          (n / (2 * ((R : ℝ) + ι)) * ∑ x ∈ T, u x (rad x : ℝ)) =
          n * (Real.exp (3 / 2 * n) * ∑ x ∈ T, u x (rad x : ℝ)) := by
        field_simp [(show (R : ℝ) + ι ≠ 0 by positivity)]
      calc n * V ≤ n * (Real.exp (3 / 2 * n) * ∑ x ∈ T, u x (rad x : ℝ)) := h1
        _ ≤ 2 * ((R : ℝ) + ι) * Real.exp (3 / 2 * n) * (ν * edgeBoundaryMeasure b Ω) := hl ▸ h2
        _ = edgeBoundaryMeasure b Ω * (2 * ν * ((R : ℝ) + ι) * Real.exp (3 / 2 * n)) := by ring
    have hσ_sub : (n * ω ^ (1 / n)) /
        (4 * Real.exp 1 * (1 + ι + n) * ν * Real.exp (3 / 2 * n)) * V ^ (1 - 1 / n) ≤
        n / (2 * ν * ((R : ℝ) + ι) * Real.exp (3 / 2 * n)) * V := by
      have hmul := mul_le_mul_of_nonneg_left hR_rpow
        (by positivity : 0 ≤ n / (2 * ν * Real.exp (3 / 2 * n)))
      have hl : n / (2 * ν * Real.exp (3 / 2 * n)) *
          (ω ^ (1 / n) / (2 * Real.exp 1 * (1 + ι + n)) * V ^ (1 - 1 / n)) =
          (n * ω ^ (1 / n)) / (4 * Real.exp 1 * (1 + ι + n) * ν * Real.exp (3 / 2 * n)) *
            V ^ (1 - 1 / n) := by
        field_simp [hν_pos.ne', (show 1 + ι + n ≠ 0 by positivity)]; ring
      have hr : n / (2 * ν * Real.exp (3 / 2 * n)) * (V / ((R : ℝ) + ι)) =
          n / (2 * ν * ((R : ℝ) + ι) * Real.exp (3 / 2 * n)) * V := by
        field_simp [hν_pos.ne', (show (R : ℝ) + ι ≠ 0 by positivity)]
      rwa [hl, hr] at hmul
    have hconst_le : ω ^ (1 / n) / D ≤
        (n * ω ^ (1 / n)) / (4 * Real.exp 1 * (1 + ι + n) * ν * Real.exp (3 / 2 * n)) := by
      have hexp_half : Real.exp (1 / 2) ≤ 2 := by
        have h := exp_div_add_le_one_add_div zero_lt_one zero_lt_one
        norm_num at h
        exact h
      have hexp1_le4 : Real.exp 1 ≤ 4 := by
        rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (1 / 2)]
      have h4_256 : (256 : ℝ) ≤ (4 : ℝ) ^ (n + 3) :=
        (by norm_num : (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ)).trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have h12 : 4 * Real.exp 1 * 3 ≤ (4 : ℝ) ^ (n + 3) := by linarith
      have hexp_mono : Real.exp (3 / 2 * n) ≤ Real.exp (2 * n) :=
        Real.exp_le_exp.mpr (by linarith)
      have hlin_n : 1 + ι + n ≤ 3 * n * ι := by nlinarith
      have hden_cmp : 4 * Real.exp 1 * (1 + ι + n) * ν * Real.exp (3 / 2 * n) ≤ n * D := by
        calc 4 * Real.exp 1 * (1 + ι + n) * ν * Real.exp (3 / 2 * n)
            ≤ 4 * Real.exp 1 * (3 * n * ι) * ν * Real.exp (3 / 2 * n) := by
              have hc : 0 ≤ 4 * Real.exp 1 * ν * Real.exp (3 / 2 * n) := by positivity
              nlinarith
          _ = (4 * Real.exp 1 * 3) * Real.exp (3 / 2 * n) * (n * ν * ι) := by ring
          _ ≤ (4 : ℝ) ^ (n + 3) * Real.exp (2 * n) * (n * ν * ι) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h12 hexp_mono (Real.exp_pos _).le (by positivity)) (by positivity)
          _ = n * D := by dsimp only [D]; ring
      rw [div_le_div_iff₀ hD_pos (by positivity)]
      calc ω ^ (1 / n) * (4 * Real.exp 1 * (1 + ι + n) * ν * Real.exp (3 / 2 * n))
          ≤ ω ^ (1 / n) * (n * D) := mul_le_mul_of_nonneg_left hden_cmp (by positivity)
        _ = n * ω ^ (1 / n) * D := by ring
    exact ((mul_le_mul_of_nonneg_right hconst_le
      (Real.rpow_nonneg hV_pos.le (1 - 1 / n))).trans hσ_sub).trans hσ_mid

/-- When $n := \delta \nu_{R_0 + 1} > 1$ (so $0^{1 - 1 / n} = 0$),
`subset_isoperimetric_of_hasPropertyP` holds for every finite subset $\Omega \subseteq X$
(including $\Omega = \emptyset$) with $\mu(\Omega) \le v_0$. -/
theorem subset_isoperimetric_of_hasPropertyP_of_one_lt {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) {δ ι R₀ ω : ℝ}
    (hP : HasPropertyP b hb δ ι R₀) (hn : 1 < δ * relIsoDim b hb (R₀ + 1))
    (hω_pos : 0 < ω) (hω : ∀ x : X, ω ≤ weightedDegree b x)
    (Ω : Finset X) (hΩ : vertexMeasure b Ω ≤ subsetIsoThreshold b hb δ ι R₀ ω) :
    ω ^ (1 / (δ * relIsoDim b hb (R₀ + 1))) /
        (4 ^ (δ * relIsoDim b hb (R₀ + 1) + 3) * relIsoDim b hb (R₀ + 1) * ι *
          Real.exp (2 * (δ * relIsoDim b hb (R₀ + 1)))) *
        (vertexMeasure b Ω) ^ (1 - 1 / (δ * relIsoDim b hb (R₀ + 1))) ≤
      edgeBoundaryMeasure b Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · have hn_pos : 0 < δ * relIsoDim b hb (R₀ + 1) := zero_lt_one.trans hn
    have hexp_ne : 1 - 1 / (δ * relIsoDim b hb (R₀ + 1)) ≠ 0 := by
      linarith [(div_lt_one hn_pos).mpr hn]
    rw [vertexMeasure_empty, Real.zero_rpow hexp_ne, mul_zero, edgeBoundaryMeasure_empty]
  · exact subset_isoperimetric_of_hasPropertyP hb hfin hP hω_pos hω hΩ_ne hΩ

/-- Under Property $P(\delta, \iota, R_0)$, any uniform edge-weight lower bound
$b(x, y) \ge \omega'$ along edges of the support graph implies $\deg_b(x) \ge \omega'$ at every
vertex $x \in X$. -/
theorem edge_lower_le_weightedDegree {b : X → X → ℝ} (hb : IsGraphWeight b)
    {δ ι R₀ ω' : ℝ} (hP : HasPropertyP b hb δ ι R₀)
    (hω' : ∀ x y : X, (supportGraph b hb).Adj x y → ω' ≤ b x y) (x : X) :
    ω' ≤ weightedDegree b x := by
  classical
  obtain ⟨u, v, huv⟩ := hP.nontrivial
  obtain ⟨z, hzx⟩ : ∃ z : X, z ≠ x :=
    if hxu : u = x then ⟨v, fun hvx ↦ huv (hxu.trans hvx.symm)⟩ else ⟨u, hxu⟩
  obtain ⟨p⟩ := hP.1 x z
  cases p with
  | nil => exact (hzx rfl).elim
  | @cons _ y _ hadj _ =>
    rw [weightedDegree_def]
    exact (hω' x y hadj).trans ((hb.summable x).le_tsum y fun w _ ↦ hb.nonneg x w)

/-- Under Property $P(\delta, \iota, R_0)$, if $\omega = \inf_{x \in X} \deg_b(x)$ and
$b(x, y) \ge \omega'$ whenever $x \sim y$ in $G_b$, then $\omega' \le \omega$. -/
theorem edge_lower_le_vertex_lower {b : X → X → ℝ} (hb : IsGraphWeight b)
    {δ ι R₀ ω ω' : ℝ} (hP : HasPropertyP b hb δ ι R₀)
    (hω : IsGLB (Set.range (weightedDegree b)) ω)
    (hω' : ∀ x y : X, (supportGraph b hb).Adj x y → ω' ≤ b x y) :
    ω' ≤ ω := by
  refine hω.2 ?_; rintro _ ⟨x, rfl⟩; exact edge_lower_le_weightedDegree hb hP hω' x

/-- **Small-volume subset isoperimetric inequality with edge-weight lower bound**: under Property
$P(\delta, \iota, R_0)$ (so $n := \delta \nu_{R_0 + 1} \ge 1$), $\omega = \inf_{x \in X} \deg_b(x)$,
and $b(x, y) \ge \omega' > 0$ on edges of $G_b$, every nonempty finite subset $\Omega \subseteq X$
with $\mu(\Omega) \le v_0$ satisfies
$\frac{\omega' \omega^{1 / n - 1}}{4^{n + 3} \nu_{R_0 + 1} \iota e^{2 n}} \mu(\Omega)^{1 - 1 / n}
\le \sigma(\partial \Omega)$. -/
theorem subset_isoperimetric_of_hasPropertyP_edge_lower {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) {δ ι R₀ ω ω' : ℝ}
    (hP : HasPropertyP b hb δ ι R₀)
    (hω : IsGLB (Set.range (weightedDegree b)) ω)
    (hω'_pos : 0 < ω') (hω' : ∀ x y : X, (supportGraph b hb).Adj x y → ω' ≤ b x y)
    {Ω : Finset X} (hΩ_ne : Ω.Nonempty)
    (hΩ : vertexMeasure b Ω ≤ subsetIsoThreshold b hb δ ι R₀ ω) :
    ω' * ω ^ (1 / (δ * relIsoDim b hb (R₀ + 1)) - 1) /
        (4 ^ (δ * relIsoDim b hb (R₀ + 1) + 3) * relIsoDim b hb (R₀ + 1) * ι *
          Real.exp (2 * (δ * relIsoDim b hb (R₀ + 1)))) *
        (vertexMeasure b Ω) ^ (1 - 1 / (δ * relIsoDim b hb (R₀ + 1))) ≤
      edgeBoundaryMeasure b Ω := by
  have hle : ω' ≤ ω := edge_lower_le_vertex_lower hb hP hω hω'
  have hω_pos : 0 < ω := hω'_pos.trans_le hle
  have hbase := subset_isoperimetric_of_hasPropertyP hb hfin hP hω_pos
    (fun x ↦ hω.1 ⟨x, rfl⟩) hΩ_ne hΩ
  let n := δ * relIsoDim b hb (R₀ + 1)
  let D := (4 : ℝ) ^ (n + 3) * relIsoDim b hb (R₀ + 1) * ι * Real.exp (2 * n)
  have hnum : ω' * ω ^ (1 / n - 1) ≤ ω ^ (1 / n) := by
    calc ω' * ω ^ (1 / n - 1)
        ≤ ω ^ (1 : ℝ) * ω ^ (1 / n - 1) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hω_pos.le (1 / n - 1))
      _ = ω ^ (1 / n) := by rw [← Real.rpow_add hω_pos, show 1 + (1 / n - 1) = 1 / n by ring]
  have hι : 1 ≤ ι := ((hasPropertyP_iff b hb δ ι R₀).mp hP).2.1
  have hν : 1 ≤ relIsoDim b hb (R₀ + 1) := hP.one_le_relIsoDim_succ
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ D))
    (Real.rpow_nonneg (vertexMeasure_nonneg hb Ω) (1 - 1 / n))).trans hbase

/-- **Optimality of the small-volume restriction on finite graphs**: on any finite weighted graph
satisfying Property $P(\delta, \iota, R_0)$ with $\deg_b(x) \ge \omega > 0$, the threshold $v_0$ is
strictly smaller than the total vertex measure $\mu(X)$. -/
theorem subsetIsoThreshold_lt_vertexMeasure_univ [Fintype X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) {δ ι R₀ ω : ℝ}
    (hP : HasPropertyP b hb δ ι R₀) (hω_pos : 0 < ω) (hω : ∀ x : X, ω ≤ weightedDegree b x) :
    subsetIsoThreshold b hb δ ι R₀ ω < vertexMeasure b Finset.univ := by
  classical
  rcases (hasPropertyP_iff b hb δ ι R₀).mp hP with ⟨-, hι, -, hR₀, -, -, hn1⟩
  obtain ⟨x, y, hxy⟩ := hP.nontrivial
  have hbranch1 : 3 / 2 * ω < vertexMeasure b Finset.univ := by
    have h2ω : 2 * ω ≤ vertexMeasure b Finset.univ := by
      calc 2 * ω ≤ weightedDegree b x + weightedDegree b y := by linarith [hω x, hω y]
        _ = vertexMeasure b {x, y} := by rw [vertexMeasure_def, Finset.sum_pair hxy]
        _ ≤ vertexMeasure b Finset.univ := vertexMeasure_mono hb (Finset.subset_univ _)
    linarith
  let n := δ * relIsoDim b hb (R₀ + 1)
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hball := ball_vertexMeasure_ge_rpow hb hfin hP x (r := R₀ + 1) (by linarith) le_rfl
  rw [Nat.floor_add_one hR₀.le] at hball
  have hω_ball : ω * ((((⌊R₀⌋₊ + 1 : ℕ) : ℝ) + ι + n) / (1 + ι + n)) ^ n ≤
      vertexMeasure b Finset.univ :=
    (mul_le_mul_of_nonneg_right (hω x) (by positivity)).trans
      (hball.trans (vertexMeasure_mono hb (Finset.subset_univ _)))
  have hcoef_lt : 1 / 2 * Real.exp (-n) < 1 := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -n ≤ 0)]
  have hbranch2 : 1 / 2 * Real.exp (-n) * ω *
      ((((⌊R₀⌋₊ + 1 : ℕ) : ℝ) + ι + n) / (1 + ι + n)) ^ n < vertexMeasure b Finset.univ := by
    calc 1 / 2 * Real.exp (-n) * ω * ((((⌊R₀⌋₊ + 1 : ℕ) : ℝ) + ι + n) / (1 + ι + n)) ^ n
        = (1 / 2 * Real.exp (-n)) *
            (ω * ((((⌊R₀⌋₊ + 1 : ℕ) : ℝ) + ι + n) / (1 + ι + n)) ^ n) := by ring
      _ < 1 * (ω * ((((⌊R₀⌋₊ + 1 : ℕ) : ℝ) + ι + n) / (1 + ι + n)) ^ n) :=
          mul_lt_mul_of_pos_right hcoef_lt (by positivity)
      _ ≤ vertexMeasure b Finset.univ := by rwa [one_mul]
  rw [subsetIsoThreshold_def]
  exact max_lt hbranch1 hbranch2

end SubsetIsoperimetry

/-! ### Concrete Benchmarks and Sharpness Witnesses on $K_3$ -/

section CompleteGraphBenchmarks

private lemma relIsoDim_two_completeGraph_fin3 :
    relIsoDim (simpleGraphWeight (⊤ : SimpleGraph (Fin 3)))
      (isGraphWeight_simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) (1 + 1) = 2 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hdeg : ∀ x : Fin 3, G.degree x = 2 := fun x ↦ by fin_cases x <;> decide
  rw [show (1 : ℝ) + 1 = 2 by norm_num, relIsoDim_two_simpleGraphWeight G SimpleGraph.connected_top]
  have hset : {q : ℝ | ∃ x : Fin 3, q = (G.degree x : ℝ)} = {2} := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ by simp [hx, hdeg x], fun hq ↦ ⟨0, by simp [hq, hdeg 0]⟩⟩
  rw [hset, csInf_singleton]

/-- **Positive benchmark on $K_3$**: for `⊤ : SimpleGraph (Fin 3)` with unit weight, parameters
$(\delta, \iota, R_0) = (1, 1, 1)$, and minimum degree $\omega = 2$, the singleton $\{0\}$ lies
below `subsetIsoThreshold` and satisfies the Chung–Grigor'yan–Yau small-volume isoperimetric
inequality. -/
theorem subset_isoperimetric_singleton_completeGraph_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let b := simpleGraphWeight G
    let hb := isGraphWeight_simpleGraphWeight G
    let n := 1 * relIsoDim b hb (1 + 1)
    vertexMeasure b ({0} : Finset (Fin 3)) ≤ subsetIsoThreshold b hb 1 1 1 2 ∧
      (2 : ℝ) ^ (1 / n) / (4 ^ (n + 3) * relIsoDim b hb (1 + 1) * 1 * Real.exp (2 * n)) *
          (vertexMeasure b ({0} : Finset (Fin 3))) ^ (1 - 1 / n) ≤
        edgeBoundaryMeasure b ({0} : Finset (Fin 3)) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let b := simpleGraphWeight G
  let hb := isGraphWeight_simpleGraphWeight G
  have hdeg : ∀ x : Fin 3, weightedDegree b x = 2 := fun x ↦ by
    rw [weightedDegree_simpleGraphWeight]
    have hd : G.degree x = 2 := by fin_cases x <;> decide
    simp [hd]
  have hle_thresh : vertexMeasure b ({0} : Finset (Fin 3)) ≤ subsetIsoThreshold b hb 1 1 1 2 := by
    rw [vertexMeasure_singleton, hdeg 0, subsetIsoThreshold_def]
    exact le_trans (by norm_num : (2 : ℝ) ≤ 3 / 2 * 2) (le_max_left _ _)
  exact ⟨hle_thresh, subset_isoperimetric_of_hasPropertyP hb
    (isLocallyFiniteWeight_simpleGraphWeight G) hasPropertyP_completeGraph_fin3
    (by norm_num) (fun x ↦ (hdeg x).ge) (Finset.singleton_nonempty 0) hle_thresh⟩

/-- **Sharpness of the small-volume restriction on $K_3$**: at $\Omega = \mathrm{Fin}\,3$,
`subsetIsoThreshold` is strictly exceeded and $\sigma(\partial \Omega) = 0$ strictly violates the
positive small-volume isoperimetric lower bound. -/
theorem edgeBoundaryMeasure_univ_lt_completeGraph_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let b := simpleGraphWeight G
    let hb := isGraphWeight_simpleGraphWeight G
    let n := 1 * relIsoDim b hb (1 + 1)
    subsetIsoThreshold b hb 1 1 1 2 < vertexMeasure b (Finset.univ : Finset (Fin 3)) ∧
      edgeBoundaryMeasure b (Finset.univ : Finset (Fin 3)) = 0 ∧
      edgeBoundaryMeasure b (Finset.univ : Finset (Fin 3)) <
        (2 : ℝ) ^ (1 / n) / (4 ^ (n + 3) * relIsoDim b hb (1 + 1) * 1 * Real.exp (2 * n)) *
          (vertexMeasure b (Finset.univ : Finset (Fin 3))) ^ (1 - 1 / n) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let b := simpleGraphWeight G
  let hb := isGraphWeight_simpleGraphWeight G
  have hdeg : ∀ x : Fin 3, weightedDegree b x = 2 := fun x ↦ by
    rw [weightedDegree_simpleGraphWeight]
    have hd : G.degree x = 2 := by fin_cases x <;> decide
    simp [hd]
  have hlt := subsetIsoThreshold_lt_vertexMeasure_univ hb
    (isLocallyFiniteWeight_simpleGraphWeight G) hasPropertyP_completeGraph_fin3
    (by norm_num : (0 : ℝ) < 2) (fun x ↦ (hdeg x).ge)
  have hσ : edgeBoundaryMeasure b (Finset.univ : Finset (Fin 3)) = 0 := edgeBoundaryMeasure_univ b
  have hμ_pos : 0 < vertexMeasure b (Finset.univ : Finset (Fin 3)) :=
    vertexMeasure_pos_of_nonempty hb hasPropertyP_completeGraph_fin3.1 Finset.univ_nonempty
  refine ⟨hlt, hσ, ?_⟩
  rw [hσ, relIsoDim_two_completeGraph_fin3]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity))
    (Real.rpow_pos_of_pos hμ_pos _)

/-- **Sharpness of `IsGLB` in `edge_lower_le_vertex_lower` on $K_3$**: on `⊤ : SimpleGraph (Fin 3)`
with unit weight, $\omega = \frac{1}{2} > 0$ satisfies $\deg_b(x) = 2 \ge \omega$ everywhere and
$\omega' = 1 > 0$ satisfies $b(x, y) = 1 \ge \omega'$ on all edges, yet $\omega' > \omega$. -/
theorem not_edge_lower_le_arbitrary_vertex_lower_completeGraph_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let b := simpleGraphWeight G
    let hb := isGraphWeight_simpleGraphWeight G
    (∀ x : Fin 3, (1 / 2 : ℝ) ≤ weightedDegree b x) ∧
      (∀ x y : Fin 3, (supportGraph b hb).Adj x y → (1 : ℝ) ≤ b x y) ∧
      ¬ ((1 : ℝ) ≤ 1 / 2) := by
  let G : SimpleGraph (Fin 3) := ⊤
  refine ⟨fun x ↦ ?_, fun x y hadj ↦ ?_, by norm_num⟩
  · rw [weightedDegree_simpleGraphWeight]
    have hd : G.degree x = 2 := by fin_cases x <;> decide
    rw [hd]; norm_num
  · rw [supportGraph_simpleGraphWeight] at hadj
    rw [simpleGraphWeight_of_adj hadj]

end CompleteGraphBenchmarks

end WeightedGraph
