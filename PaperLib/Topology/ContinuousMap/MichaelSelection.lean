/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.PartitionOfUnity

/-!
# Lower Semicontinuous Set-Valued Maps and Michael's Continuous Selection Theorem

This module develops lower semicontinuous set-valued maps (correspondences) between topological
spaces and proves **Michael's Continuous Selection Theorem** for compact Hausdorff domains and real
Banach codomains (E. Michael, *Continuous selections. I*, Ann. of Math. 63(2) (1956), 361–382,
Theorem 3.2'') under standard Lean axioms: every lower semicontinuous correspondence
$F : S \to \mathcal{P}(X)$ from a compact Hausdorff space $S$ into a real Banach space $X$ with
nonempty closed convex values admits a continuous selection $h \in C(S, X)$ satisfying
$h(s) \in F(s)$ for all $s \in S$.

## Main definitions

- `SetValuedMap.IsLowerSemicontinuous`, `SetValuedMap.isLowerSemicontinuous_def`,
  `SetValuedMap.isLowerSemicontinuous_iff`: lower semicontinuity of a set-valued map
  $F : S \to \mathcal{P}(X)$, characterized by openness of lower inverses
  $\{s \in S \mid F(s) \cap U \neq \emptyset\}$ for open $U \subseteq X$.

## Main results

- `SetValuedMap.isLowerSemicontinuous_iff_nhds`, `SetValuedMap.isLowerSemicontinuous_iff_isClosed`,
  `SetValuedMap.isLowerSemicontinuous_const`, `SetValuedMap.isLowerSemicontinuous_singleton`,
  `SetValuedMap.IsLowerSemicontinuous.comp`, `SetValuedMap.IsLowerSemicontinuous.iUnion`,
  `SetValuedMap.isLowerSemicontinuous_iff_metric`,
  `SetValuedMap.IsLowerSemicontinuous.inter_open_graph`,
  `SetValuedMap.IsLowerSemicontinuous.inter_ball`: neighborhood, closed-set, and metric
  characterizations and permanence under precomposition, arbitrary unions, and open-ball
  intersections around continuous maps.
- `SetValuedMap.exists_continuous_approx_of_compactSpace`,
  `SetValuedMap.exists_continuous_approx_of_isLowerSemicontinuous`: existence of continuous
  $\varepsilon$-selections on compact Hausdorff spaces via subordinate partitions of unity and
  convex combinations.
- `SetValuedMap.exists_continuous_selection_of_compactSpace`,
  `SetValuedMap.exists_continuous_selection_eq_of_compactSpace`: Michael's continuous selection
  theorem for nonempty closed convex-valued lower semicontinuous correspondences from compact
  Hausdorff spaces into real Banach spaces, together with prescribed-value extension at a point.
- `SetValuedMap.isLowerSemicontinuous_Icc_shift`,
  `SetValuedMap.exists_continuous_selection_Icc_shift`,
  `SetValuedMap.isLowerSemicontinuous_endpointJump`,
  `SetValuedMap.not_exists_continuous_selection_endpointJump`: concrete interval witness and a
  non-convex closed-valued lower semicontinuous counterexample showing sharpness of the convexity
  hypothesis.

## References

- E. Michael, *Continuous selections. I*, Ann. of Math. (2) **63** (1956), 361–382,
  doi:10.2307/1969615.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, New York, 2003,
  doi:10.1007/978-0-387-21593-8.
- R. Engelking, *General Topology*, Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4.
-/

public section

open Filter Set Topology

namespace SetValuedMap

section Topological

variable {S S' X : Type*} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace X]

/-- A set-valued map $F : S \to \mathcal{P}(X)$ between topological spaces is *lower
semicontinuous* if for every open subset $U \subseteq X$, the lower inverse
$\{s \in S \mid F(s) \cap U \neq \emptyset\}$ is open in $S$. -/
@[expose]
def IsLowerSemicontinuous (F : S → Set X) : Prop :=
  ∀ U : Set X, IsOpen U → IsOpen {s | (F s ∩ U).Nonempty}

/-- Definitional unfolding of `SetValuedMap.IsLowerSemicontinuous`. -/
lemma isLowerSemicontinuous_def (F : S → Set X) :
    IsLowerSemicontinuous F = ∀ U : Set X, IsOpen U → IsOpen {s | (F s ∩ U).Nonempty} :=
  rfl

/-- Characterization of `SetValuedMap.IsLowerSemicontinuous`. -/
lemma isLowerSemicontinuous_iff {F : S → Set X} :
    IsLowerSemicontinuous F ↔ ∀ U : Set X, IsOpen U → IsOpen {s | (F s ∩ U).Nonempty} :=
  Iff.rfl

/-- A set-valued map $F : S \to \mathcal{P}(X)$ is lower semicontinuous if and only if for every
$s \in S$, every $x \in F(s)$, and every open neighborhood $U$ of $x$, we have
$F(s') \cap U \neq \emptyset$ for all $s'$ sufficiently close to $s$. -/
theorem isLowerSemicontinuous_iff_nhds {F : S → Set X} :
    IsLowerSemicontinuous F ↔
      ∀ (s : S), ∀ x ∈ F s, ∀ U : Set X, IsOpen U → x ∈ U →
        ∀ᶠ s' in 𝓝 s, (F s' ∩ U).Nonempty := by
  constructor
  · intro hF s x hx U hU hxU
    exact (hF U hU).mem_nhds ⟨x, hx, hxU⟩
  · intro h U hU
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨x, hx, hxU⟩
    exact h s x hx U hU hxU

/-- A set-valued map $F : S \to \mathcal{P}(X)$ is lower semicontinuous if and only if for every
closed subset $Z \subseteq X$, the upper inverse $\{s \in S \mid F(s) \subseteq Z\}$ is closed in
$S$. -/
theorem isLowerSemicontinuous_iff_isClosed {F : S → Set X} :
    IsLowerSemicontinuous F ↔ ∀ Z : Set X, IsClosed Z → IsClosed {s | F s ⊆ Z} := by
  have hcompl : ∀ Z : Set X, {s | (F s ∩ Zᶜ).Nonempty} = {s | F s ⊆ Z}ᶜ := by
    intro Z
    ext s
    simp [Set.Nonempty, Set.subset_def]
  constructor
  · intro hF Z hZ
    rw [← isOpen_compl_iff, ← hcompl Z]
    exact hF Zᶜ hZ.isOpen_compl
  · intro h U hU
    have hZ : IsClosed Uᶜ := hU.isClosed_compl
    have heq : {s | (F s ∩ U).Nonempty} = {s | F s ⊆ Uᶜ}ᶜ := by
      simpa [compl_compl] using hcompl Uᶜ
    rw [heq]
    exact (h Uᶜ hZ).isOpen_compl

/-- Every constant set-valued map $s \mapsto A$ is lower semicontinuous. -/
theorem isLowerSemicontinuous_const (A : Set X) :
    IsLowerSemicontinuous (fun _ : S ↦ A) := by
  intro U _
  by_cases hA : (A ∩ U).Nonempty
  · simp [hA]
  · simp [hA]

/-- The singleton correspondence $s \mapsto \{f(s)\}$ induced by a continuous map $f : S \to X$
is lower semicontinuous. -/
theorem isLowerSemicontinuous_singleton {f : S → X} (hf : Continuous f) :
    IsLowerSemicontinuous (fun s ↦ {f s}) := by
  intro U hU
  have heq : {s | ({f s} ∩ U).Nonempty} = f ⁻¹' U := by
    ext s
    simp
  rw [heq]
  exact hU.preimage hf

/-- Precomposing a lower semicontinuous set-valued map $F : S \to \mathcal{P}(X)$ with a
continuous map $g : S' \to S$ yields a lower semicontinuous set-valued map. -/
theorem IsLowerSemicontinuous.comp {F : S → Set X} (hF : IsLowerSemicontinuous F)
    {g : S' → S} (hg : Continuous g) :
    IsLowerSemicontinuous (fun s' ↦ F (g s')) := by
  intro U hU
  have heq : {s' | (F (g s') ∩ U).Nonempty} = g ⁻¹' {s | (F s ∩ U).Nonempty} := rfl
  rw [heq]
  exact (hF U hU).preimage hg

/-- The pointwise union $s \mapsto \bigcup_{i \in \iota} F_i(s)$ of any family of lower
semicontinuous set-valued maps is lower semicontinuous. -/
theorem IsLowerSemicontinuous.iUnion {ι : Sort*} {F : ι → S → Set X}
    (hF : ∀ i, IsLowerSemicontinuous (F i)) :
    IsLowerSemicontinuous (fun s ↦ ⋃ i, F i s) := by
  intro U hU
  have heq : {s | ((⋃ i, F i s) ∩ U).Nonempty} = ⋃ i, {s | (F i s ∩ U).Nonempty} := by
    ext s
    simp [Set.iUnion_inter, Set.nonempty_iUnion]
  rw [heq]
  exact isOpen_iUnion fun i ↦ hF i U hU

/-- Intersecting a lower semicontinuous set-valued map $F : S \to \mathcal{P}(X)$ with a
set-valued map $G : S \to \mathcal{P}(X)$ whose graph $\{(s, x) \mid x \in G(s)\}$ is open in
$S \times X$ preserves lower semicontinuity. -/
theorem IsLowerSemicontinuous.inter_open_graph {F G : S → Set X}
    (hF : IsLowerSemicontinuous F) (hG : IsOpen {p : S × X | p.2 ∈ G p.1}) :
    IsLowerSemicontinuous (fun s ↦ F s ∩ G s) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro s₀ ⟨x₀, ⟨hx₀F, hx₀G⟩, hx₀U⟩
  have hopen : IsOpen ({p : S × X | p.2 ∈ G p.1} ∩ (Set.univ ×ˢ U)) :=
    hG.inter (isOpen_univ.prod hU)
  rcases isOpen_prod_iff.mp hopen s₀ x₀ ⟨hx₀G, mem_univ _, hx₀U⟩ with
    ⟨V, W, hV, hW, hs₀V, hx₀W, hVW⟩
  have hFW : IsOpen {s | (F s ∩ W).Nonempty} := hF W hW
  have hs₀FW : s₀ ∈ {s | (F s ∩ W).Nonempty} := ⟨x₀, hx₀F, hx₀W⟩
  filter_upwards [(hV.inter hFW).mem_nhds ⟨hs₀V, hs₀FW⟩] with s ⟨hsV, x, hxF, hxW⟩
  have hxGU : (s, x) ∈ {p : S × X | p.2 ∈ G p.1} ∩ (Set.univ ×ˢ U) :=
    hVW (mk_mem_prod hsV hxW)
  exact ⟨x, ⟨hxF, hxGU.1⟩, hxGU.2.2⟩

end Topological

section Metric

variable {S X : Type*} [TopologicalSpace S] [PseudoMetricSpace X]

/-- In a pseudometric space, a set-valued map $F : S \to \mathcal{P}(X)$ is lower semicontinuous
if and only if for every $s \in S$, every $x \in F(s)$, and every $\varepsilon > 0$, we have
$F(s') \cap B(x, \varepsilon) \neq \emptyset$ for all $s'$ in a neighborhood of $s$. -/
theorem isLowerSemicontinuous_iff_metric {F : S → Set X} :
    IsLowerSemicontinuous F ↔
      ∀ (s : S), ∀ x ∈ F s, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, (F s' ∩ Metric.ball x ε).Nonempty := by
  rw [isLowerSemicontinuous_iff_nhds]
  constructor
  · intro h s x hx ε hε
    exact h s x hx (Metric.ball x ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
  · intro h s x hx U hU hxU
    rcases Metric.isOpen_iff.mp hU x hxU with ⟨ε, hε, hball⟩
    exact (h s x hx ε hε).mono fun s' hs' ↦ hs'.mono (Set.inter_subset_inter_right _ hball)

/-- If $F : S \to \mathcal{P}(X)$ is lower semicontinuous and $h \in C(S, X)$ is continuous,
then the open-ball intersection $s \mapsto F(s) \cap B(h(s), r)$ is lower semicontinuous for
every radius $r \in \mathbb{R}$. -/
theorem IsLowerSemicontinuous.inter_ball {F : S → Set X}
    (hF : IsLowerSemicontinuous F) (h : C(S, X)) (r : ℝ) :
    IsLowerSemicontinuous (fun s ↦ F s ∩ Metric.ball (h s) r) := by
  refine hF.inter_open_graph ?_
  have hcont : Continuous (fun p : S × X ↦ dist p.2 (h p.1)) :=
    continuous_snd.dist (h.continuous.comp continuous_fst)
  exact isOpen_lt hcont continuous_const

end Metric

section Approximation

variable {S X : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Continuous $\varepsilon$-selection theorem (Michael's approximation lemma)**: if $S$ is a
compact Hausdorff space, $X$ is a real normed space, and $F : S \to \mathcal{P}(X)$ has convex
values and admits local constant $\varepsilon$-approximations around every point of $S$ for
$\varepsilon > 0$, then there exists a global continuous map $h \in C(S, X)$ such that
$F(s) \cap B(h(s), \varepsilon) \neq \emptyset$ for all $s \in S$. -/
theorem exists_continuous_approx_of_compactSpace {F : S → Set X}
    (hconv : ∀ s, Convex ℝ (F s)) {ε : ℝ}
    (hloc : ∀ s, ∃ U, IsOpen U ∧ s ∈ U ∧ ∃ x : X, ∀ s' ∈ U, (F s' ∩ Metric.ball x ε).Nonempty) :
    ∃ h : C(S, X), ∀ s, (F s ∩ Metric.ball (h s) ε).Nonempty := by
  classical
  -- Step 1: Build a partition of unity subordinate to the local constant approximation cover.
  choose U hU_open hsU x hxU using hloc
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate
    isClosed_univ U hU_open (fun s _ ↦ mem_iUnion.mpr ⟨s, hsU s⟩)
  let h : C(S, X) :=
    ⟨fun s ↦ ∑ᶠ i : S, ρ i s • x i, ρ.continuous_finsum_smul fun _ _ _ ↦ continuousAt_const⟩
  refine ⟨h, fun s ↦ ?_⟩
  -- Step 2: Select a witness `y i ∈ F s ∩ ball (x i) ε` for each active coordinate `i ∈ I`.
  let I : Finset S := ρ.finsupport s
  have hsum_one : ∑ i ∈ I, ρ i s = 1 := ρ.sum_finsupport (mem_univ s)
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp hI_empty, Finset.sum_empty] at hsum_one
    exact zero_ne_one hsum_one
  have hs_mem_U : ∀ i ∈ I, s ∈ U i := by
    intro i hi
    have hsupp : s ∈ Function.support (ρ i) := (ρ.mem_finsupport s).mp hi
    exact hρ_sub i (subset_closure hsupp)
  have hy_ex : ∀ i : S, s ∈ U i → ∃ y, y ∈ F s ∩ Metric.ball (x i) ε :=
    fun i hi ↦ hxU i s hi
  let y : S → X := fun i ↦ if hi : s ∈ U i then (hy_ex i hi).choose else 0
  have hy_mem : ∀ i ∈ I, y i ∈ F s := by
    intro i hi
    have hsi : s ∈ U i := hs_mem_U i hi
    simpa [y, hsi] using (hy_ex i hsi).choose_spec.1
  have hy_dist : ∀ i ∈ I, ‖y i - x i‖ < ε := by
    intro i hi
    have hsi : s ∈ U i := hs_mem_U i hi
    have hb : y i ∈ Metric.ball (x i) ε := by
      simpa [y, hsi] using (hy_ex i hsi).choose_spec.2
    simpa [dist_eq_norm] using hb
  -- Step 3: Average the witnesses via `ρ` into `F s` and bound `‖z - h s‖ < ε`.
  let z : X := ∑ i ∈ I, ρ i s • y i
  refine ⟨z, (hconv s).sum_mem (fun i _ ↦ ρ.nonneg i s) hsum_one hy_mem, ?_⟩
  have hh_eq : h s = ∑ i ∈ I, ρ i s • x i :=
    (ρ.sum_finsupport_smul_eq_finsum (fun i _ ↦ x i)).symm
  have hdiff : z - h s = ∑ i ∈ I, ρ i s • (y i - x i) := by
    rw [hh_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub]
  have hnorm_le : ‖z - h s‖ ≤ ∑ i ∈ I, ρ i s * ‖y i - x i‖ := by
    rw [hdiff]
    refine (norm_sum_le I _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg i s)]
  have hnorm_lt : ∑ i ∈ I, ρ i s * ‖y i - x i‖ < ∑ i ∈ I, ρ i s * ε := by
    refine Finset.sum_lt_sum_of_nonempty hI_ne fun i hi ↦ ?_
    have hρ_pos : 0 < ρ i s :=
      lt_of_le_of_ne (ρ.nonneg i s) (Ne.symm ((ρ.mem_finsupport s).mp hi))
    exact mul_lt_mul_of_pos_left (hy_dist i hi) hρ_pos
  have hsum_eps : ∑ i ∈ I, ρ i s * ε = ε := by
    rw [← Finset.sum_mul, hsum_one, one_mul]
  rw [Metric.mem_ball, dist_eq_norm]
  linarith

/-- Every lower semicontinuous correspondence $F : S \to \mathcal{P}(X)$ from a compact Hausdorff
space $S$ into a real normed space $X$ with nonempty convex values admits a continuous
$\varepsilon$-selection for every $\varepsilon > 0$. -/
theorem exists_continuous_approx_of_isLowerSemicontinuous {F : S → Set X}
    (hne : ∀ s, (F s).Nonempty) (hconv : ∀ s, Convex ℝ (F s))
    (hF : IsLowerSemicontinuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C(S, X), ∀ s, (F s ∩ Metric.ball (h s) ε).Nonempty := by
  refine exists_continuous_approx_of_compactSpace hconv fun s ↦ ?_
  rcases hne s with ⟨x, hx⟩
  refine ⟨{s' | (F s' ∩ Metric.ball x ε).Nonempty}, hF _ Metric.isOpen_ball, ?_, x, fun _ hs' ↦ hs'⟩
  exact ⟨x, hx, Metric.mem_ball_self hε⟩

end Approximation

section Selection

variable {S X : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Michael's Continuous Selection Theorem**: if $S$ is a compact Hausdorff space, $X$ is a
real Banach space, and $F : S \to \mathcal{P}(X)$ is a lower semicontinuous correspondence with
nonempty closed convex values, then there exists a continuous selection $h \in C(S, X)$ such that
$h(s) \in F(s)$ for all $s \in S$. -/
theorem exists_continuous_selection_of_compactSpace {F : S → Set X}
    (hne : ∀ s, (F s).Nonempty) (hclosed : ∀ s, IsClosed (F s))
    (hconv : ∀ s, Convex ℝ (F s)) (hF : IsLowerSemicontinuous F) :
    ∃ h : C(S, X), ∀ s, h s ∈ F s := by
  -- Step 1: Construct an inductive sequence of `2^(-(n+1))`-approximations with `2^(-n)` steps.
  have h0 : ∃ h₀ : C(S, X), ∀ s, (F s ∩ Metric.ball (h₀ s) ((1 / 2 : ℝ) ^ 1)).Nonempty :=
    exists_continuous_approx_of_isLowerSemicontinuous hne hconv hF (by norm_num)
  have hstep : ∀ (n : ℕ) (hn : C(S, X)),
      (∀ s, (F s ∩ Metric.ball (hn s) ((1 / 2 : ℝ) ^ (n + 1))).Nonempty) →
      ∃ hn1 : C(S, X),
        (∀ s, (F s ∩ Metric.ball (hn1 s) ((1 / 2 : ℝ) ^ (n + 2))).Nonempty) ∧
        ∀ s, dist (hn1 s) (hn s) ≤ (1 / 2 : ℝ) ^ n := by
    intro n hn ihn
    let Fn : S → Set X := fun s ↦ F s ∩ Metric.ball (hn s) ((1 / 2 : ℝ) ^ (n + 1))
    have hFn_conv : ∀ s, Convex ℝ (Fn s) :=
      fun s ↦ (hconv s).inter (convex_ball (hn s) _)
    have hFn_lsc : IsLowerSemicontinuous Fn := hF.inter_ball hn _
    obtain ⟨hn1, ihn1⟩ := exists_continuous_approx_of_isLowerSemicontinuous
      ihn hFn_conv hFn_lsc (ε := (1 / 2 : ℝ) ^ (n + 2)) (by positivity)
    refine ⟨hn1, fun s ↦ ?_, fun s ↦ ?_⟩
    · rcases ihn1 s with ⟨y, ⟨hyF, _⟩, hyball⟩
      exact ⟨y, hyF, hyball⟩
    · rcases ihn1 s with ⟨y, ⟨_, hyball_n⟩, hyball_n1⟩
      rw [Metric.mem_ball] at hyball_n hyball_n1
      have htri : dist (hn1 s) (hn s) ≤ dist (hn1 s) y + dist y (hn s) := dist_triangle _ _ _
      have hpow : (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
        have h1 : (1 / 2 : ℝ) ^ (n + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
        have h2 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
        have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith
      linarith [dist_comm y (hn1 s)]
  let pair : ∀ n : ℕ, { hn : C(S, X) //
      ∀ s, (F s ∩ Metric.ball (hn s) ((1 / 2 : ℝ) ^ (n + 1))).Nonempty } :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩ fun n p ↦
      ⟨(hstep n p.val p.property).choose, (hstep n p.val p.property).choose_spec.1⟩
  let seq : ℕ → C(S, X) := fun n ↦ (pair n).val
  have hseq_mem : ∀ (n : ℕ) (s : S),
      (F s ∩ Metric.ball (seq n s) ((1 / 2 : ℝ) ^ (n + 1))).Nonempty :=
    fun n ↦ (pair n).property
  have hseq_dist : ∀ (n : ℕ) (s : S), dist (seq (n + 1) s) (seq n s) ≤ (1 / 2 : ℝ) ^ n :=
    fun n ↦ (hstep n (pair n).val (pair n).property).choose_spec.2
  -- Step 2: Obtain a uniform limit `b` in the complete space `BoundedContinuousFunction S X`.
  have hdist_step : ∀ n : ℕ, dist (seq (n + 1)) (seq n) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    exact (ContinuousMap.dist_le (by positivity)).mpr fun s ↦ hseq_dist n s
  let bseq : ℕ → BoundedContinuousFunction S X :=
    fun n ↦ BoundedContinuousFunction.mkOfCompact (seq n)
  have hb_cauchy : CauchySeq bseq := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n ↦ ?_
    rw [one_mul, dist_comm]
    exact hdist_step n
  obtain ⟨b, hb_lim⟩ := cauchySeq_tendsto_of_complete hb_cauchy
  -- Step 3: Pass to the limit pointwise using witnesses in the closed fibers `F s`.
  refine ⟨b.toContinuousMap, fun s ↦ ?_⟩
  have hpt_lim : Tendsto (fun n ↦ seq n s) atTop (𝓝 (b.toContinuousMap s)) := by
    rw [Metric.tendsto_nhds] at hb_lim ⊢
    intro ε hε
    exact (hb_lim ε hε).mono fun n hn ↦
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := bseq n) (g := b) s) hn
  let y : ℕ → X := fun n ↦ (hseq_mem n s).choose
  have hyF : ∀ n, y n ∈ F s := fun n ↦ (hseq_mem n s).choose_spec.1
  have hy_dist : ∀ n, dist (y n) (seq n s) < (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ Metric.mem_ball.mp (hseq_mem n s).choose_spec.2
  have hy_lim : Tendsto y atTop (𝓝 (b.toContinuousMap s)) := by
    rw [Metric.tendsto_nhds] at hpt_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [hpt_lim (ε / 2) (half_pos hε), eventually_ge_atTop N] with n hn_pt hn_ge
    have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ_of_le hn_ge)
    have h1 : dist (y n) (seq n s) < ε / 2 := lt_of_lt_of_le (hy_dist n) (hpow_le.trans hN.le)
    linarith [dist_triangle (y n) (seq n s) (b.toContinuousMap s)]
  exact (hclosed s).isSeqClosed hyF hy_lim

/-- **Prescribed-value extension corollary**: under the hypotheses of Michael's selection theorem,
for any point $s_0 \in S$ and any element $x_0 \in F(s_0)$, there exists a continuous selection
$h \in C(S, X)$ of $F$ satisfying $h(s_0) = x_0$. -/
theorem exists_continuous_selection_eq_of_compactSpace {F : S → Set X}
    (hne : ∀ s, (F s).Nonempty) (hclosed : ∀ s, IsClosed (F s))
    (hconv : ∀ s, Convex ℝ (F s)) (hF : IsLowerSemicontinuous F)
    {s₀ : S} {x₀ : X} (hx₀ : x₀ ∈ F s₀) :
    ∃ h : C(S, X), (∀ s, h s ∈ F s) ∧ h s₀ = x₀ := by
  classical
  let F' : S → Set X := fun s ↦ if s = s₀ then {x₀} else F s
  have hne' : ∀ s, (F' s).Nonempty := by
    intro s
    by_cases hs : s = s₀
    · simp [F', hs]
    · simp [F', hs, hne s]
  have hclosed' : ∀ s, IsClosed (F' s) := by
    intro s
    by_cases hs : s = s₀
    · simp [F', hs]
    · simp [F', hs, hclosed s]
  have hconv' : ∀ s, Convex ℝ (F' s) := by
    intro s
    by_cases hs : s = s₀
    · simp [F', hs, convex_singleton]
    · simp [F', hs, hconv s]
  have hF' : IsLowerSemicontinuous F' := by
    intro U hU
    by_cases hx₀U : x₀ ∈ U
    · have heq : {s | (F' s ∩ U).Nonempty} = {s | (F s ∩ U).Nonempty} := by
        ext s
        by_cases hs : s = s₀
        · subst hs
          constructor
          · intro _
            exact ⟨x₀, hx₀, hx₀U⟩
          · intro _
            exact ⟨x₀, by simp [F'], hx₀U⟩
        · simp [F', hs]
      rw [heq]
      exact hF U hU
    · have heq : {s | (F' s ∩ U).Nonempty} = {s | (F s ∩ U).Nonempty} \ {s₀} := by
        ext s
        by_cases hs : s = s₀
        · subst hs
          simp [F', hx₀U]
        · simp [F', hs]
      rw [heq]
      exact (hF U hU).sdiff isClosed_singleton
  obtain ⟨h, hh⟩ := exists_continuous_selection_of_compactSpace hne' hclosed' hconv' hF'
  refine ⟨h, fun s ↦ ?_, ?_⟩
  · have hhs := hh s
    by_cases hs : s = s₀
    · subst hs
      simp only [F', ↓reduceIte, mem_singleton_iff] at hhs
      rwa [hhs]
    · simpa [F', hs] using hhs
  · have hhs₀ := hh s₀
    simpa [F'] using hhs₀

end Selection

section Examples

/-- The interval correspondence $t \mapsto [t, t + 1]$ on $[0, 1]$ is lower semicontinuous. -/
theorem isLowerSemicontinuous_Icc_shift :
    IsLowerSemicontinuous (fun t : Set.Icc (0 : ℝ) 1 ↦ Set.Icc t.val (t.val + 1)) := by
  rw [isLowerSemicontinuous_iff_metric]
  intro t₀ x hx ε hε
  rcases hx with ⟨ht₀x, hxt₀⟩
  have hopen : IsOpen ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Metric.ball t₀.val ε) :=
    Metric.isOpen_ball.preimage continuous_subtypeVal
  filter_upwards [hopen.mem_nhds (Metric.mem_ball_self hε)] with t ht
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  by_cases h1 : x < t.val
  · refine ⟨t.val, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · by_cases h2 : t.val + 1 < x
    · refine ⟨t.val + 1, ⟨by linarith, le_rfl⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    · refine ⟨x, ⟨not_lt.mp h1, not_lt.mp h2⟩, Metric.mem_ball_self hε⟩

/-- Concrete positive witness for Michael's selection theorem: the interval correspondence
$t \mapsto [t, t + 1]$ on $[0, 1]$ admits a continuous selection. -/
theorem exists_continuous_selection_Icc_shift :
    ∃ h : C(Set.Icc (0 : ℝ) 1, ℝ), ∀ t : Set.Icc (0 : ℝ) 1, h t ∈ Set.Icc t.val (t.val + 1) :=
  exists_continuous_selection_of_compactSpace
    (fun t ↦ ⟨t.val, Set.left_mem_Icc.mpr (by linarith)⟩)
    (fun _ ↦ isClosed_Icc)
    (fun _ ↦ convex_Icc _ _)
    isLowerSemicontinuous_Icc_shift

/-- The non-convex correspondence $F : [0, 1] \to \mathcal{P}(\mathbb{R})$ defined by
$F(0) = \{0\}$, $F(1) = \{1\}$, and $F(t) = \{0, 1\}$ for $t \in (0, 1)$ is lower
semicontinuous. -/
theorem isLowerSemicontinuous_endpointJump :
    IsLowerSemicontinuous
      (fun t : Set.Icc (0 : ℝ) 1 ↦
        if t.val = 0 then ({0} : Set ℝ) else if t.val = 1 then {1} else {0, 1}) := by
  intro U _
  by_cases h0 : (0 : ℝ) ∈ U <;> by_cases h1 : (1 : ℝ) ∈ U
  · have heq : {t : Set.Icc (0 : ℝ) 1 |
        ((if t.val = 0 then ({0} : Set ℝ) else if t.val = 1 then {1} else {0, 1}) ∩
          U).Nonempty} = Set.univ := by
      ext t
      rw [mem_ofPred_eq, iff_true_intro (mem_univ t), iff_true]
      split_ifs with ht0 ht1
      · exact ⟨0, mem_singleton 0, h0⟩
      · exact ⟨1, mem_singleton 1, h1⟩
      · exact ⟨0, mem_insert 0 {1}, h0⟩
    rw [heq]
    exact isOpen_univ
  · have heq : {t : Set.Icc (0 : ℝ) 1 |
        ((if t.val = 0 then ({0} : Set ℝ) else if t.val = 1 then {1} else {0, 1}) ∩
          U).Nonempty} = ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' {1})ᶜ := by
      ext t
      rw [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_singleton_iff]
      split_ifs with ht0 ht1
      · exact ⟨fun _ ↦ by linarith, fun _ ↦ ⟨0, mem_singleton 0, h0⟩⟩
      · refine ⟨fun ⟨x, hx1, hxU⟩ ↦ False.elim ?_, fun hne ↦ absurd ht1 hne⟩
        rw [mem_singleton_iff] at hx1
        exact h1 (hx1 ▸ hxU)
      · exact ⟨fun _ ↦ ht1, fun _ ↦ ⟨0, mem_insert 0 {1}, h0⟩⟩
    rw [heq]
    exact (isClosed_singleton.preimage continuous_subtypeVal).isOpen_compl
  · have heq : {t : Set.Icc (0 : ℝ) 1 |
        ((if t.val = 0 then ({0} : Set ℝ) else if t.val = 1 then {1} else {0, 1}) ∩
          U).Nonempty} = ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' {0})ᶜ := by
      ext t
      rw [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_singleton_iff]
      split_ifs with ht0 ht1
      · refine ⟨fun ⟨x, hx0, hxU⟩ ↦ False.elim ?_, fun hne ↦ absurd ht0 hne⟩
        rw [mem_singleton_iff] at hx0
        exact h0 (hx0 ▸ hxU)
      · exact ⟨fun _ ↦ ht0, fun _ ↦ ⟨1, mem_singleton 1, h1⟩⟩
      · exact ⟨fun _ ↦ ht0, fun _ ↦ ⟨1, mem_insert_of_mem 0 (mem_singleton 1), h1⟩⟩
    rw [heq]
    exact (isClosed_singleton.preimage continuous_subtypeVal).isOpen_compl
  · have heq : {t : Set.Icc (0 : ℝ) 1 |
        ((if t.val = 0 then ({0} : Set ℝ) else if t.val = 1 then {1} else {0, 1}) ∩
          U).Nonempty} = ∅ := by
      ext t
      rw [mem_ofPred_eq, iff_false_intro (notMem_empty t), iff_false]
      split_ifs with ht0 ht1
      · rintro ⟨x, hx0, hxU⟩
        rw [mem_singleton_iff] at hx0
        exact h0 (hx0 ▸ hxU)
      · rintro ⟨x, hx1, hxU⟩
        rw [mem_singleton_iff] at hx1
        exact h1 (hx1 ▸ hxU)
      · rintro ⟨x, hx01, hxU⟩
        rcases mem_insert_iff.mp hx01 with rfl | hx1
        · exact h0 hxU
        · rw [mem_singleton_iff] at hx1
          exact h1 (hx1 ▸ hxU)
    rw [heq]
    exact isOpen_empty

/-- **Sharpness counterexample without convexity**: the lower semicontinuous correspondence
$F : [0, 1] \to \mathcal{P}(\mathbb{R})$ with $F(0) = \{0\}$, $F(1) = \{1\}$, and
$F(t) = \{0, 1\}$ for $t \in (0, 1)$ has nonempty closed values, yet admits no continuous
selection $h \in C([0, 1], \mathbb{R})$ by connectedness of $[0, 1]$. -/
theorem not_exists_continuous_selection_endpointJump :
    ¬ ∃ h : C(Set.Icc (0 : ℝ) 1, ℝ), ∀ t : Set.Icc (0 : ℝ) 1,
      h t ∈ if t.val = 0 then ({0} : Set ℝ) else if t.val = 1 then {1} else {0, 1} := by
  rintro ⟨h, hh⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have ht₀ : h t₀ = 0 := by
    have h0 := hh t₀
    simpa [t₀] using h0
  have ht₁ : h t₁ = 1 := by
    have h1 := hh t₁
    simpa [t₁] using h1
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (isConnected_Icc zero_le_one).isPreconnected
  have hmem : (1 / 2 : ℝ) ∈ Set.range h :=
    (isPreconnected_range h.continuous).ordConnected.out ⟨t₀, ht₀⟩ ⟨t₁, ht₁⟩
      ⟨by norm_num, by norm_num⟩
  rcases hmem with ⟨t, ht⟩
  have hht := hh t
  split_ifs at hht with ht0 ht1
  · rw [ht, mem_singleton_iff] at hht
    norm_num at hht
  · rw [ht, mem_singleton_iff] at hht
    norm_num at hht
  · rw [ht, mem_insert_iff, mem_singleton_iff] at hht
    norm_num at hht

end Examples

end SetValuedMap
