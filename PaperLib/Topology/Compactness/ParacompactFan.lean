/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Compactness.Paracompact

import PaperLib.Topology.Compactness.CountablyParacompact

/-!
# The Metric Fan and van Douwen's Characterization of Local Compactness

This module defines the canonical *metric fan* `TopologicalSpace.MetricFan` (the countably infinite
bouquet of convergent sequences sharing a common non-isolated apex `top`, equipped with the standard
post-office metric), establishes its neighborhood basis, convergence, non-local-compactness, and
explicit homeomorphism `TopologicalSpace.metricFanHomeomorphLpOne` onto the canonical subspace of
`lp (fun _ : ℕ ↦ ℝ) 1`, and proves van Douwen's characterization of local compactness for
first-countable paracompact Hausdorff spaces
(`TopologicalSpace.locallyCompactSpace_iff_not_exists_isClosedEmbedding_metricFan`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `TopologicalSpace.MetricFan`, `TopologicalSpace.MetricFan.radius`,
  `TopologicalSpace.MetricFan.instMetricSpace`: the metric fan type, its radius weight, and its
  canonical post-office metric space structure.
- `TopologicalSpace.MetricFan.topNhds`: basic open neighborhoods around the apex `top`.
- `TopologicalSpace.metricFanLpOneSet`, `TopologicalSpace.metricFanHomeomorphLpOne`: canonical
  image of `MetricFan` inside `lp (fun _ : ℕ ↦ ℝ) 1` and the explicit homeomorphism onto it.

## Main results

- `TopologicalSpace.MetricFan.isOpen_singleton_branch`,
  `TopologicalSpace.MetricFan.not_isOpen_singleton_top`,
  `TopologicalSpace.MetricFan.topNhds_eq_ball`,
  `TopologicalSpace.MetricFan.hasAntitoneBasis_nhds_top`,
  `TopologicalSpace.MetricFan.tendsto_branch_top`: topological, neighborhood-basis, and
  convergence properties of `MetricFan`.
- `TopologicalSpace.not_weaklyLocallyCompactSpace_metricFan`,
  `TopologicalSpace.not_locallyCompactSpace_metricFan`: non-local-compactness of `MetricFan`.
- `TopologicalSpace.locallyCompactSpace_iff_not_exists_isClosedEmbedding_metricFan`,
  `TopologicalSpace.exists_isClosedEmbedding_metricFan_self`,
  `TopologicalSpace.not_exists_isClosedEmbedding_metricFan_real`: **van Douwen's characterization**
  of local compactness for first-countable paracompact Hausdorff spaces and positive/negative
  witnesses.

## References

- E. K. van Douwen, *The Integers and Topology*, in *Handbook of Set-Theoretic Topology*
  (K. Kunen and J. E. Vaughan, eds.), North-Holland, Amsterdam, 1984, pp. 111–167,
  doi:10.1016/b978-0-444-86580-9.50006-9.
- S. P. Franklin, *Spaces in which sequences suffice*, Fund. Math. 57 (1965), no. 1, 107–115,
  doi:10.4064/fm-57-1-107-115.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 978-3-88538-006-1.
- A. V. Arkhangel'skii, *Topological Function Spaces*, Kluwer Academic Publishers, Dordrecht,
  1992, doi:10.1007/978-94-011-2598-7.
* Arkady Leiderman, Vladimir Uspenskij, *Is the free locally convex space $L(X)$ nuclear?*,
  arXiv:2106.13413 (2021) (source licensed under CC BY 4.0).

## Tags

metric fan, sequential fan, local compactness, paracompact space, van Douwen characterization
-/

public section

open Filter Function Set Topology

namespace TopologicalSpace

/-! ### 1. The Metric Fan and its $\ell^1$ embedding -/

/-- The *metric fan* $M$: a countably infinite family of sequences `(branch a b)_{b : ℕ}`
converging to a single non-isolated apex `top`. -/
inductive MetricFan : Type
  | top : MetricFan
  | branch (a b : ℕ) : MetricFan
  deriving DecidableEq

namespace MetricFan

instance instInhabited : Inhabited MetricFan := ⟨top⟩

instance instNontrivial : Nontrivial MetricFan :=
  ⟨⟨top, branch 0 0, nofun⟩⟩

instance instInfinite : Infinite MetricFan :=
  Infinite.of_injective (fun n ↦ branch n 0) fun _ _ h ↦ by cases h; rfl

instance instCountable : Countable MetricFan := by
  let f : MetricFan → Option (ℕ × ℕ)
    | top => none
    | branch a b => some (a, b)
  refine Function.Injective.countable (f := f) fun x y h ↦ ?_
  cases x <;> cases y <;> simp_all [f]

/-- Radius weight of a point in `MetricFan`: $0$ at `top` and $(b + 1)^{-1}$ at `branch a b`. -/
@[expose] noncomputable def radius : MetricFan → ℝ
  | .top => 0
  | .branch _ b => 1 / ((b : ℝ) + 1)

/-- The radius weight at the apex `top` is `0`. -/
@[simp]
lemma radius_top : radius top = 0 := rfl

/-- The radius weight at a branch point `branch a b` is `1 / (b + 1)`. -/
@[simp]
lemma radius_branch (a b : ℕ) : radius (branch a b) = 1 / ((b : ℝ) + 1) := rfl

private lemma radius_nonneg (x : MetricFan) : 0 ≤ radius x := by
  cases x with
  | top => exact le_rfl
  | branch _ b => simp only [radius_branch]; positivity

private lemma radius_eq_zero_iff {x : MetricFan} : radius x = 0 ↔ x = top := by
  cases x with
  | top => simp
  | branch a b =>
    have hpos : (0 : ℝ) < 1 / ((b : ℝ) + 1) := by positivity
    simpa [radius_branch] using hpos.ne'

private lemma nat_lt_of_one_div_succ_lt {n b : ℕ}
    (h : 1 / ((b : ℝ) + 1) < 1 / ((n : ℝ) + 1)) : n < b := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos' : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hnat : (n : ℝ) + 1 < (b : ℝ) + 1 := (one_div_lt_one_div hpos' hpos).mp h
  exact_mod_cast (by linarith : (n : ℝ) < (b : ℝ))

/-- The canonical post-office `MetricSpace` on `MetricFan`: `dist top (branch a b) = 1 / (b + 1)`
and distinct branches have `dist (branch a₁ b₁) (branch a₂ b₂) = 1 / (b₁ + 1) + 1 / (b₂ + 1)`. -/
noncomputable instance instMetricSpace : MetricSpace MetricFan where
  dist x y := if x = y then 0 else radius x + radius y
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := fun h1 ↦ h h1.symm
      simp only [h, h', ↓reduceIte, add_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      split_ifs <;> linarith [radius_nonneg x, radius_nonneg y]
    · by_cases hxy : x = y
      · subst hxy; simp
      · by_cases hyz : y = z
        · subst hyz; simp
        · simp only [hxz, hxy, hyz, ↓reduceIte]
          linarith [radius_nonneg y]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    have hx : radius x = 0 := le_antisymm (by linarith [radius_nonneg y]) (radius_nonneg x)
    have hy : radius y = 0 := le_antisymm (by linarith [radius_nonneg x]) (radius_nonneg y)
    exact hne ((radius_eq_zero_iff.mp hx).trans (radius_eq_zero_iff.mp hy).symm)

/-- Distance from the apex `top` to a branch point `branch a b`. -/
@[simp, grind =]
theorem dist_top_branch (a b : ℕ) : dist top (branch a b) = 1 / ((b : ℝ) + 1) := by
  change (if top = branch a b then (0 : ℝ) else radius top + radius (branch a b)) = _
  simp

/-- Distance from a branch point `branch a b` to the apex `top`. -/
@[simp, grind =]
theorem dist_branch_top (a b : ℕ) : dist (branch a b) top = 1 / ((b : ℝ) + 1) := by
  rw [dist_comm, dist_top_branch]

/-- Distance between two branch points `branch a₁ b₁` and `branch a₂ b₂`. -/
@[simp, grind =]
theorem dist_branch_branch (a₁ b₁ a₂ b₂ : ℕ) :
    dist (branch a₁ b₁) (branch a₂ b₂) =
      if (a₁, b₁) = (a₂, b₂) then 0 else 1 / ((b₁ : ℝ) + 1) + 1 / ((b₂ : ℝ) + 1) := by
  change (if branch a₁ b₁ = branch a₂ b₂ then (0 : ℝ) else
    radius (branch a₁ b₁) + radius (branch a₂ b₂)) = _
  split_ifs with h1 h2 h2
  · rfl
  · cases h1; exact False.elim (h2 rfl)
  · rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩; exact False.elim (h1 rfl)
  · simp

/-- Every branch point `branch a b` of `MetricFan` is isolated. -/
theorem isOpen_singleton_branch (a b : ℕ) : IsOpen ({branch a b} : Set MetricFan) := by
  have heq : ({branch a b} : Set MetricFan) = Metric.ball (branch a b) (1 / ((b : ℝ) + 1)) := by
    ext y
    rw [mem_singleton_iff, Metric.mem_ball, dist_comm]
    cases y with
    | top =>
      rw [dist_branch_top]
      refine ⟨nofun, fun h ↦ False.elim (lt_irrefl _ h)⟩
    | branch a' b' =>
      rw [dist_branch_branch]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · cases h
        simp only [↓reduceIte, one_div, inv_pos]
        exact Nat.cast_add_one_pos b
      · split_ifs at h with heq'
        · rcases Prod.ext_iff.mp heq' with ⟨rfl, rfl⟩; rfl
        · have hpos : 0 < 1 / ((b' : ℝ) + 1) := by positivity
          linarith
  rw [heq]
  exact Metric.isOpen_ball

/-- The apex `top` of `MetricFan` is not isolated. -/
theorem not_isOpen_singleton_top : ¬ IsOpen ({top} : Set MetricFan) := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen top rfl
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt hε
  have hmem : branch 0 b ∈ Metric.ball top ε := by
    rw [Metric.mem_ball, dist_comm, dist_top_branch]
    exact hb
  exact MetricFan.noConfusion (mem_singleton_iff.mp (hball hmem))

/-- The $n$-th basic neighborhood $U_n = \{\mathrm{top}\} \cup \{\mathrm{branch}\,a\,b \mid n < b\}$
around `top` in `MetricFan`. -/
@[expose] def topNhds (n : ℕ) : Set MetricFan :=
  {top} ∪ {x : MetricFan | ∃ a b : ℕ, n < b ∧ branch a b = x}

/-- Definitional unfolding of `topNhds`. -/
lemma topNhds_def (n : ℕ) :
    topNhds n = {top} ∪ {x : MetricFan | ∃ a b : ℕ, n < b ∧ branch a b = x} := rfl

/-- Membership characterization for `topNhds n`. -/
@[simp, grind =]
theorem mem_topNhds_iff {n : ℕ} {x : MetricFan} :
    x ∈ topNhds n ↔ x = top ∨ ∃ a b : ℕ, n < b ∧ branch a b = x := by
  simp [topNhds]

/-- Each basic neighborhood `topNhds n` coincides with the open ball of radius `(n + 1)⁻¹`
around `top`. -/
theorem topNhds_eq_ball (n : ℕ) :
    topNhds n = Metric.ball top (1 / ((n : ℝ) + 1)) := by
  ext x
  rw [mem_topNhds_iff, Metric.mem_ball, dist_comm]
  cases x with
  | top =>
    simp only [dist_self, true_or, true_iff]
    positivity
  | branch a b =>
    rw [dist_top_branch]
    simp only [reduceCtorEq, branch.injEq, false_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨a', b', hnb, rfl, rfl⟩
      exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hnb)
    · intro hlt
      exact ⟨a, b, nat_lt_of_one_div_succ_lt hlt, rfl, rfl⟩

/-- Each basic set `topNhds n` is open in `MetricFan`. -/
theorem isOpen_topNhds (n : ℕ) : IsOpen (topNhds n) := by
  rw [topNhds_eq_ball]
  exact Metric.isOpen_ball

/-- The basic neighborhoods `topNhds n` are antitone in `n`. -/
theorem antitone_topNhds : Antitone topNhds := by
  intro m n hmn x hx
  rcases mem_topNhds_iff.mp hx with rfl | ⟨a, b, hnb, rfl⟩
  · exact mem_topNhds_iff.mpr (Or.inl rfl)
  · exact mem_topNhds_iff.mpr (Or.inr ⟨a, b, lt_of_le_of_lt hmn hnb, rfl⟩)

/-- The sets `topNhds n = {top} ∪ {branch a b | n < b}` form a neighborhood basis of `𝓝 top`. -/
theorem hasBasis_nhds_top : (𝓝 top).HasBasis (fun _ : ℕ ↦ True) topNhds := by
  refine ⟨fun s ↦ ?_⟩
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hs⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, trivial, ?_⟩
    rw [topNhds_eq_ball]
    exact (Metric.ball_subset_ball hn.le).trans hs
  · rintro ⟨n, -, hn⟩
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    rwa [← topNhds_eq_ball]

/-- The sets `topNhds n` form an antitone countable neighborhood basis of `𝓝 top`. -/
theorem hasAntitoneBasis_nhds_top : (𝓝 top).HasAntitoneBasis topNhds :=
  ⟨hasBasis_nhds_top, antitone_topNhds⟩

/-- Every branch sequence `fun b ↦ branch a b` converges to `top` in `MetricFan`. -/
theorem tendsto_branch_top (a : ℕ) : Tendsto (branch a) atTop (𝓝 top) := by
  rw [hasBasis_nhds_top.tendsto_right_iff]
  intro n _
  filter_upwards [Filter.eventually_gt_atTop n] with b hnb
  exact mem_topNhds_iff.mpr (Or.inr ⟨a, b, hnb, rfl⟩)

end MetricFan

/-- `MetricFan` is not weakly locally compact. -/
theorem not_weaklyLocallyCompactSpace_metricFan : ¬ WeaklyLocallyCompactSpace MetricFan := by
  intro hlc
  obtain ⟨K, hKc, hK_nhds⟩ := exists_compact_mem_nhds MetricFan.top
  obtain ⟨n, -, hnK⟩ := MetricFan.hasBasis_nhds_top.mem_iff.mp hK_nhds
  let S : Set MetricFan := Set.range (fun a : ℕ ↦ MetricFan.branch a (n + 1))
  have hSK : S ⊆ K := by
    rintro _ ⟨a, rfl⟩
    exact hnK (MetricFan.mem_topNhds_iff.mpr (Or.inr ⟨a, n + 1, Nat.lt_succ_self n, rfl⟩))
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hxS
    cases x with
    | top =>
      refine Filter.mem_of_superset
        ((MetricFan.isOpen_topNhds (n + 1)).mem_nhds (MetricFan.mem_topNhds_iff.mpr (Or.inl rfl)))
        fun y hy ⟨a, hya⟩ ↦ ?_
      rcases MetricFan.mem_topNhds_iff.mp hy with hy_top | ⟨a', b', hb', rfl⟩
      · exact MetricFan.noConfusion (hya.trans hy_top)
      · cases hya; omega
    | branch a b =>
      exact Filter.mem_of_superset ((MetricFan.isOpen_singleton_branch a b).mem_nhds rfl)
        fun y hy hyS ↦ hxS (mem_singleton_iff.mp hy ▸ hyS)
  have hS_comp : IsCompact S := hKc.of_isClosed_subset hS_closed hSK
  obtain ⟨t, ht⟩ := hS_comp.elim_finite_subcover
    (fun a : ℕ ↦ ({MetricFan.branch a (n + 1)} : Set MetricFan))
    (fun a ↦ MetricFan.isOpen_singleton_branch a (n + 1))
    (fun _ ⟨a, ha⟩ ↦ mem_iUnion.mpr ⟨a, ha ▸ rfl⟩)
  have huniv : (Set.univ : Set ℕ) ⊆ (t : Set ℕ) := fun a _ ↦ by
    obtain ⟨a', ha't, ha'eq⟩ := mem_iUnion₂.mp (ht ⟨a, rfl⟩)
    cases mem_singleton_iff.mp ha'eq
    exact ha't
  exact infinite_univ (t.finite_toSet.subset huniv)

/-- `MetricFan` is not locally compact. -/
theorem not_locallyCompactSpace_metricFan : ¬ LocallyCompactSpace MetricFan :=
  fun _ ↦ not_weaklyLocallyCompactSpace_metricFan inferInstance

/-- The canonical image of the metric fan inside $\ell^1(\mathbb{N})$:
$\{0\} \cup \{(k + 1)^{-1} e_n \mid n, k \in \mathbb{N}\}$. -/
@[expose] noncomputable def metricFanLpOneSet : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
  {0} ∪ {(1 / (k + 1 : ℝ)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 | (n : ℕ) (k : ℕ)}

/-- Definitional unfolding of `metricFanLpOneSet`. -/
lemma metricFanLpOneSet_def :
    metricFanLpOneSet =
      {0} ∪ {(1 / (k + 1 : ℝ)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 | (n : ℕ) (k : ℕ)} :=
  rfl

/-- Membership characterization for `metricFanLpOneSet`. -/
@[simp, grind =]
theorem mem_metricFanLpOneSet_iff {x : lp (fun _ : ℕ ↦ ℝ) 1} :
    x ∈ metricFanLpOneSet ↔
      x = 0 ∨ ∃ n k : ℕ, (1 / ((k : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 = x := by
  simp [metricFanLpOneSet]

private lemma norm_lpOne_branch (a b : ℕ) :
    ‖(1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1‖ = 1 / ((b : ℝ) + 1) := by
  rw [norm_smul, lp.norm_single one_pos, Real.norm_eq_abs, abs_of_pos (by positivity),
    norm_one, mul_one]

private lemma one_div_mul_add_two_le_one_div (b : ℕ) :
    1 / (((b : ℝ) + 1) * ((b : ℝ) + 2)) ≤ 1 / ((b : ℝ) + 1) := by
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hb1 : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
  nlinarith

private lemma one_div_mul_add_two_le_abs_sub {b b' : ℕ} (hb : b' ≠ b) :
    1 / (((b : ℝ) + 1) * ((b : ℝ) + 2)) ≤ |1 / ((b' : ℝ) + 1) - 1 / ((b : ℝ) + 1)| := by
  rcases Nat.lt_or_gt_of_ne hb with hlt | hgt
  · have hle : (b' : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    have hsub_pos : 0 ≤ 1 / ((b' : ℝ) + 1) - 1 / ((b : ℝ) + 1) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [abs_of_nonneg hsub_pos]
    have hb_pos_nat : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by omega
    have h1 : 1 / (((b : ℝ) + 1) * ((b : ℝ) + 2)) ≤ 1 / (((b : ℝ) + 1) * (b : ℝ)) := by
      have hb_pos : 0 < (b : ℝ) := by exact_mod_cast hb_pos_nat
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    have h2 : 1 / (((b : ℝ) + 1) * (b : ℝ)) ≤ 1 / ((b' : ℝ) + 1) - 1 / ((b : ℝ) + 1) := by
      have h3 : 1 / (b : ℝ) - 1 / ((b : ℝ) + 1) ≤ 1 / ((b' : ℝ) + 1) - 1 / ((b : ℝ) + 1) :=
        sub_le_sub_right (one_div_le_one_div_of_le (by positivity) hle) _
      have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos_nat.ne'
      have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
      have heq : 1 / (((b : ℝ) + 1) * (b : ℝ)) = 1 / (b : ℝ) - 1 / ((b : ℝ) + 1) := by
        field_simp; ring
      linarith
    exact h1.trans h2
  · have hle : (b : ℝ) + 2 ≤ (b' : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hgt)
    have hsub_neg : 1 / ((b' : ℝ) + 1) - 1 / ((b : ℝ) + 1) ≤ 0 := by
      rw [sub_nonpos]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [abs_of_nonpos hsub_neg, neg_sub]
    have h1 : 1 / ((b : ℝ) + 1) - 1 / ((b : ℝ) + 2) ≤ 1 / ((b : ℝ) + 1) - 1 / ((b' : ℝ) + 1) :=
      sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hle) _
    have heq : 1 / (((b : ℝ) + 1) * ((b : ℝ) + 2)) = 1 / ((b : ℝ) + 1) - 1 / ((b : ℝ) + 2) := by
      have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
      have hb2 : (b : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    linarith

private lemma metricFanLpOne_eq_of_norm_sub_lt {y z : metricFanLpOneSet} {a b : ℕ}
    (hyab : (1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1 = y.val)
    (hdist : ‖z.val - y.val‖ < 1 / (((b : ℝ) + 1) * ((b : ℝ) + 2))) : z = y := Subtype.ext <| by
  rcases mem_metricFanLpOneSet_iff.mp z.property with hz0 | ⟨a', b', hz_eq⟩
  · have hnorm : ‖z.val - y.val‖ = 1 / ((b : ℝ) + 1) := by
      rw [hz0, zero_sub, norm_neg, ← hyab]
      exact norm_lpOne_branch a b
    linarith [one_div_mul_add_two_le_one_div b]
  · by_cases ha : a' = a
    · subst ha
      by_cases hb : b' = b
      · subst hb; rw [← hz_eq, ← hyab]
      · have hcoord : ‖(z.val - y.val) a'‖ ≤ ‖z.val - y.val‖ :=
          lp.norm_apply_le_norm one_ne_zero (z.val - y.val) a'
        have hval : ‖(z.val - y.val) a'‖ = |1 / ((b' : ℝ) + 1) - 1 / ((b : ℝ) + 1)| := by
          rw [FunLike.coe_sub, Pi.sub_apply, ← hz_eq, ← hyab]
          simp [lp.single_apply]
        linarith [one_div_mul_add_two_le_abs_sub hb]
    · have hcoord : ‖(z.val - y.val) a‖ ≤ ‖z.val - y.val‖ :=
        lp.norm_apply_le_norm one_ne_zero (z.val - y.val) a
      have hval : ‖(z.val - y.val) a‖ = 1 / ((b : ℝ) + 1) := by
        rw [FunLike.coe_sub, Pi.sub_apply, ← hz_eq, ← hyab, FunLike.coe_smul, FunLike.coe_smul,
          Pi.smul_apply, Pi.smul_apply, lp.single_apply_ne 1 a' 1 (Ne.symm ha),
          lp.single_apply_self, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_sub,
          norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [one_div_mul_add_two_le_one_div b]

private lemma metricFanLpOne_bijective :
    Bijective (fun x : MetricFan ↦ (match x with
      | .top => ⟨0, mem_metricFanLpOneSet_iff.mpr (Or.inl rfl)⟩
      | .branch a b =>
        ⟨(1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1,
          mem_metricFanLpOneSet_iff.mpr (Or.inr ⟨a, b, rfl⟩)⟩ : metricFanLpOneSet)) := by
  refine ⟨fun x y hxy ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hval : (match x with
        | .top => (0 : lp (fun _ : ℕ ↦ ℝ) 1)
        | .branch a b => (1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1) =
        (match y with
        | .top => 0
        | .branch a b => (1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1) := by
      cases x <;> cases y <;> exact congrArg Subtype.val hxy
    cases x with
    | top =>
      cases y with
      | top => rfl
      | branch a b =>
        have hnorm := congrArg norm hval
        rw [norm_zero, norm_lpOne_branch] at hnorm
        exact False.elim ((by positivity : (0 : ℝ) < 1 / ((b : ℝ) + 1)).ne' hnorm.symm)
    | branch a₁ b₁ =>
      cases y with
      | top =>
        have hnorm := congrArg norm hval
        rw [norm_zero, norm_lpOne_branch] at hnorm
        exact False.elim ((by positivity : (0 : ℝ) < 1 / ((b₁ : ℝ) + 1)).ne' hnorm)
      | branch a₂ b₂ =>
        have ha : a₁ = a₂ := by
          by_contra hne
          have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f a₁) hval
          simp only [FunLike.coe_smul, Pi.smul_apply, lp.single_apply,
            Pi.single_eq_same, smul_eq_mul, mul_one, Pi.single_eq_of_ne hne, mul_zero] at hcoord
          exact (by positivity : (0 : ℝ) < 1 / ((b₁ : ℝ) + 1)).ne' hcoord
        subst ha
        have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f a₁) hval
        simp only [FunLike.coe_smul, Pi.smul_apply, lp.single_apply,
          Pi.single_eq_same, smul_eq_mul, mul_one] at hcoord
        have hb : (b₁ : ℝ) + 1 = (b₂ : ℝ) + 1 := by
          simpa using congrArg (fun t : ℝ ↦ t⁻¹) hcoord
        have : b₁ = b₂ := by exact_mod_cast (by linarith : (b₁ : ℝ) = (b₂ : ℝ))
        subst this
        rfl
  · rcases mem_metricFanLpOneSet_iff.mp hy with rfl | ⟨n, k, rfl⟩
    · exact ⟨.top, rfl⟩
    · exact ⟨.branch n k, rfl⟩

private lemma continuous_metricFanLpOne_toFun :
    Continuous (fun x : MetricFan ↦ (match x with
      | .top => ⟨0, mem_metricFanLpOneSet_iff.mpr (Or.inl rfl)⟩
      | .branch a b =>
        ⟨(1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1,
          mem_metricFanLpOneSet_iff.mpr (Or.inr ⟨a, b, rfl⟩)⟩ : metricFanLpOneSet)) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | top =>
    rw [ContinuousAt, nhds_subtype, tendsto_comap_iff, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨1 / ((n : ℝ) + 1), by positivity, fun {y} hy ↦ ?_⟩
    have hy' : y ∈ MetricFan.topNhds n := by
      rw [MetricFan.topNhds_eq_ball, Metric.mem_ball]
      exact hy
    rcases MetricFan.mem_topNhds_iff.mp hy' with rfl | ⟨a, b, hnb, rfl⟩
    · simpa using hε
    · change dist ((1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1) 0 < ε
      rw [dist_zero_right, norm_lpOne_branch]
      exact lt_trans
        (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hnb)) hn
  | branch a b =>
    refine (continuousAt_const (y := ⟨(1 / ((b : ℝ) + 1)) •
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1,
        mem_metricFanLpOneSet_iff.mpr (Or.inr ⟨a, b, rfl⟩)⟩)).congr
      (Filter.eventually_of_mem ((MetricFan.isOpen_singleton_branch a b).mem_nhds rfl)
        fun y hy ↦ ?_)
    rw [mem_singleton_iff.mp hy]

private lemma continuous_metricFanLpOne_invFun :
    Continuous (Equiv.ofBijective (fun x : MetricFan ↦ (match x with
      | .top => ⟨0, mem_metricFanLpOneSet_iff.mpr (Or.inl rfl)⟩
      | .branch a b =>
        ⟨(1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1,
          mem_metricFanLpOneSet_iff.mpr (Or.inr ⟨a, b, rfl⟩)⟩ : metricFanLpOneSet))
      metricFanLpOne_bijective).symm := by
  let eqv := Equiv.ofBijective (fun x : MetricFan ↦ (match x with
      | .top => ⟨0, mem_metricFanLpOneSet_iff.mpr (Or.inl rfl)⟩
      | .branch a b =>
        ⟨(1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1,
          mem_metricFanLpOneSet_iff.mpr (Or.inr ⟨a, b, rfl⟩)⟩ : metricFanLpOneSet))
      metricFanLpOne_bijective
  change Continuous eqv.symm
  rw [continuous_iff_continuousAt]
  intro y
  rcases mem_metricFanLpOneSet_iff.mp y.property with hy0 | ⟨a, b, hyab⟩
  · have htop : eqv.symm y = .top := eqv.symm_apply_eq.mpr (Subtype.ext hy0)
    rw [ContinuousAt, htop, MetricFan.hasBasis_nhds_top.tendsto_right_iff]
    intro n _
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds y (by positivity :
      (0 : ℝ) < 1 / ((n : ℝ) + 1))) fun z hz ↦ ?_
    have hznorm : ‖z.val‖ < 1 / ((n : ℝ) + 1) := by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, hy0] using hz
    rcases mem_metricFanLpOneSet_iff.mp z.property with hz0 | ⟨a', b', hz_eq⟩
    · have hzt : eqv.symm z = .top := eqv.symm_apply_eq.mpr (Subtype.ext hz0)
      rw [hzt]
      exact MetricFan.mem_topNhds_iff.mpr (Or.inl rfl)
    · have hz_br : eqv.symm z = .branch a' b' := eqv.symm_apply_eq.mpr (Subtype.ext hz_eq.symm)
      rw [hz_br]
      have hnorm_eq : ‖z.val‖ = 1 / ((b' : ℝ) + 1) := by
        rw [← hz_eq]
        exact norm_lpOne_branch a' b'
      rw [hnorm_eq] at hznorm
      exact MetricFan.mem_topNhds_iff.mpr
        (Or.inr ⟨a', b', MetricFan.nat_lt_of_one_div_succ_lt hznorm, rfl⟩)
  · have hr_pos : (0 : ℝ) < 1 / (((b : ℝ) + 1) * ((b : ℝ) + 2)) := by positivity
    refine (continuousAt_const (y := eqv.symm y)).congr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds y hr_pos) fun z hz ↦ ?_)
    have hdist : ‖z.val - y.val‖ < 1 / (((b : ℝ) + 1) * ((b : ℝ) + 2)) := by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hz
    rw [metricFanLpOne_eq_of_norm_sub_lt hyab hdist]

/-- Explicit homeomorphism from `MetricFan` onto the canonical subspace
`{0} ∪ { (1 / (k + 1 : ℝ)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 | n k : ℕ }`
of `lp (fun _ : ℕ ↦ ℝ) 1`. -/
@[expose] noncomputable def metricFanHomeomorphLpOne : MetricFan ≃ₜ metricFanLpOneSet :=
  let toSub : MetricFan → metricFanLpOneSet := fun x ↦ match x with
    | .top => ⟨0, mem_metricFanLpOneSet_iff.mpr (Or.inl rfl)⟩
    | .branch a b =>
      ⟨(1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1,
        mem_metricFanLpOneSet_iff.mpr (Or.inr ⟨a, b, rfl⟩)⟩
  let eqv : MetricFan ≃ metricFanLpOneSet :=
    Equiv.ofBijective toSub (by exact metricFanLpOne_bijective)
  { toFun := toSub
    invFun := eqv.symm
    left_inv := eqv.left_inv
    right_inv := eqv.right_inv
    continuous_toFun := by exact continuous_metricFanLpOne_toFun
    continuous_invFun := by exact continuous_metricFanLpOne_invFun }

/-- `metricFanHomeomorphLpOne` maps the apex `MetricFan.top` to `0`. -/
@[simp]
theorem metricFanHomeomorphLpOne_apply_top :
    (metricFanHomeomorphLpOne MetricFan.top).val = 0 := rfl

/-- `metricFanHomeomorphLpOne` maps `MetricFan.branch a b` to `(b + 1)⁻¹ • e_a`. -/
@[simp]
theorem metricFanHomeomorphLpOne_apply_branch (a b : ℕ) :
    (metricFanHomeomorphLpOne (MetricFan.branch a b)).val =
      (1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1 := rfl

/-- `metricFanHomeomorphLpOne.symm` maps `0` to the apex `MetricFan.top`. -/
@[simp]
theorem metricFanHomeomorphLpOne_symm_apply_zero :
    metricFanHomeomorphLpOne.symm ⟨0, mem_metricFanLpOneSet_iff.mpr (Or.inl rfl)⟩ =
      MetricFan.top :=
  metricFanHomeomorphLpOne.symm_apply_eq.mpr rfl

/-- `metricFanHomeomorphLpOne.symm` maps `(b + 1)⁻¹ • e_a` to `MetricFan.branch a b`. -/
theorem metricFanHomeomorphLpOne_symm_apply_branch (a b : ℕ) :
    metricFanHomeomorphLpOne.symm
        ⟨(1 / ((b : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 a 1,
          mem_metricFanLpOneSet_iff.mpr (Or.inr ⟨a, b, rfl⟩)⟩ =
      MetricFan.branch a b :=
  metricFanHomeomorphLpOne.symm_apply_eq.mpr rfl

/-! ### 2. van Douwen's Characterization -/

private structure FanStepData (X : Type*) [TopologicalSpace X] (U : ℕ → Set X)
    (p : X) (m : ℕ) where
  nextIdx : ℕ
  seq : ℕ → X
  idx_gt : m < nextIdx
  inj : Injective seq
  mem_U : Set.range seq ⊆ U m
  not_mem_p : p ∉ Set.range seq
  closed : IsClosed (Set.range seq)
  local_sub : ∀ z : X, ∃ V ∈ 𝓝 z, V ∩ Set.range seq ⊆ {z}
  disj_next : U nextIdx ∩ Set.range seq = ∅

private lemma isClosed_image_of_local_subsingleton {X : Type*} [TopologicalSpace X] {g : ℕ → X}
    (hloc : ∀ z : X, ∃ V ∈ 𝓝 z, V ∩ Set.range g ⊆ {z}) (S : Set ℕ) :
    IsClosed (g '' S) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨W, hWz, hWg⟩ := hloc z
  refine Filter.mem_of_superset hWz fun w hwW ⟨a, haS, haw⟩ ↦ hz ?_
  have hwz : w = z := mem_singleton_iff.mp (hWg ⟨hwW, a, haw⟩)
  exact ⟨a, haS, haw.trans hwz⟩

private lemma exists_closure_antitoneBasis {X : Type*} [TopologicalSpace X] [RegularSpace X]
    [FirstCountableTopology X] (p : X) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, p ∈ U n) ∧
      (∀ n, closure (U (n + 1)) ⊆ U n) ∧ (𝓝 p).HasAntitoneBasis U := by
  obtain ⟨V, hV⟩ := exists_antitone_basis (𝓝 p)
  let nextOpen : ∀ (n : ℕ) (prev : {W : Set X // IsOpen W ∧ p ∈ W}),
      {W' : Set X // IsOpen W' ∧ p ∈ W' ∧ closure W' ⊆ prev.val ∩ V (n + 1)} := fun n prev ↦
    let h := (hasBasis_opens_closure p).mem_iff.mp
      (Filter.inter_mem (prev.property.1.mem_nhds prev.property.2) (hV.mem (n + 1)))
    ⟨Classical.choose h, (Classical.choose_spec h).1.2, (Classical.choose_spec h).1.1,
      (Classical.choose_spec h).2⟩
  let recU : ℕ → {W : Set X // IsOpen W ∧ p ∈ W} :=
    Nat.rec ⟨interior (V 0), isOpen_interior, mem_interior_iff_mem_nhds.mpr (hV.mem 0)⟩
      fun n prev ↦
        ⟨(nextOpen n prev).val, (nextOpen n prev).property.1, (nextOpen n prev).property.2.1⟩
  let U : ℕ → Set X := fun n ↦ (recU n).val
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ (recU n).property.1
  have hpU : ∀ n, p ∈ U n := fun n ↦ (recU n).property.2
  have hU_cl : ∀ n, closure (U (n + 1)) ⊆ U n := fun n ↦
    (nextOpen n (recU n)).property.2.2.trans inter_subset_left
  have hUV : ∀ n, U n ⊆ V n := fun n ↦ by
    cases n with
    | zero => exact interior_subset
    | succ n =>
      exact subset_closure.trans ((nextOpen n (recU n)).property.2.2.trans inter_subset_right)
  have hU_anti : Antitone U := antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hU_cl n)
  have hU_basis : (𝓝 p).HasAntitoneBasis U :=
    ⟨⟨fun s ↦ ⟨fun hs ↦ let ⟨n, hn⟩ := hV.mem_iff.mp hs; ⟨n, trivial, (hUV n).trans hn⟩,
      fun ⟨n, _, hn⟩ ↦ Filter.mem_of_superset ((hU_open n).mem_nhds (hpU n)) hn⟩⟩, hU_anti⟩
  exact ⟨U, hU_open, hpU, hU_cl, hU_basis⟩

private lemma exists_fanStepData {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {U : ℕ → Set X} {p : X} (hU_open : ∀ n, IsOpen (U n)) (hpU : ∀ n, p ∈ U n)
    (hU_cl : ∀ n, closure (U (n + 1)) ⊆ U n)
    (hU_basis : (𝓝 p).HasAntitoneBasis U) (hp_not_comp : ∀ K ∈ 𝓝 p, ¬ IsCompact K) (m : ℕ) :
    Nonempty (FanStepData X U p m) := by
  classical
  let F : Set X := closure (U (m + 1))
  have hF_nhds : F ∈ 𝓝 p :=
    Filter.mem_of_superset ((hU_open (m + 1)).mem_nhds (hpU (m + 1))) subset_closure
  have : ParacompactSpace ↥F := isClosed_closure.isClosedEmbedding_subtypeVal.paracompactSpace
  have hnot_cc : ¬ CountablyCompactSpace ↥F := fun hcc ↦
    hp_not_comp F hF_nhds (isCompact_iff_compactSpace.mpr
      (((compactSpace_tfae_of_paracompactSpace_t2Space ↥F).out 2 1).mp hcc))
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_infinite_subset_has_accPt] at hnot_cc
  push Not at hnot_cc
  obtain ⟨T, -, hT_inf, hT_no_acc⟩ := hnot_cc
  let emb : ℕ ↪ ↥T := hT_inf.natEmbedding
  let y : ℕ → X := fun n ↦ (emb n).val.val
  have hy_inj : Injective y :=
    Subtype.val_injective.comp (Subtype.val_injective.comp emb.injective)
  have hy_sub : Set.range y ⊆ F := by
    rintro _ ⟨n, rfl⟩
    exact (emb n).val.property
  have hy_loc : ∀ z : X, ∃ V ∈ 𝓝 z, V ∩ Set.range y ⊆ {z} := fun z ↦ by
    by_cases hzF : z ∈ F
    · have hno : ¬ AccPt (⟨z, hzF⟩ : ↥F) (𝓟 T) := fun hacc ↦ hT_no_acc ⟨z, hzF⟩ (mem_univ _) hacc
      rw [accPt_iff_nhds] at hno
      push Not at hno
      obtain ⟨W, hW_nhds, hW_miss⟩ := hno
      rw [IsInducing.subtypeVal.nhds_eq_comap, mem_comap] at hW_nhds
      obtain ⟨V, hVz, hVW⟩ := hW_nhds
      refine ⟨V, hVz, fun w ⟨hwV, n, hwn⟩ ↦ mem_singleton_iff.mpr ?_⟩
      subst hwn
      exact congrArg Subtype.val (hW_miss _ ⟨hVW hwV, (emb n).property⟩)
    · refine ⟨Fᶜ, isClosed_closure.isOpen_compl.mem_nhds hzF, fun w ⟨hwFc, n, hwn⟩ ↦ ?_⟩
      exact False.elim (hwFc (hy_sub ⟨n, hwn⟩))
  have hk₀_ex : ∃ k₀ : ℕ, ∀ a : ℕ, y (k₀ + a) ≠ p := by
    by_cases hp_mem : ∃ k : ℕ, y k = p
    · obtain ⟨k, hk⟩ := hp_mem
      refine ⟨k + 1, fun a ha ↦ ?_⟩
      have := hy_inj (ha.trans hk.symm)
      omega
    · push Not at hp_mem
      exact ⟨0, fun a ↦ hp_mem (0 + a)⟩
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  let x : ℕ → X := fun a ↦ y (k₀ + a)
  have hx_inj : Injective x := fun a b hab ↦ by
    have := hy_inj hab
    omega
  have hx_sub_y : Set.range x ⊆ Set.range y := by
    rintro _ ⟨a, rfl⟩
    exact ⟨k₀ + a, rfl⟩
  have hx_sub : Set.range x ⊆ U m :=
    hx_sub_y.trans (hy_sub.trans (hU_cl m))
  have hx_not_p : p ∉ Set.range x := by
    rintro ⟨a, ha⟩
    exact hk₀ a ha
  have hx_loc : ∀ z : X, ∃ V ∈ 𝓝 z, V ∩ Set.range x ⊆ {z} := fun z ↦ by
    obtain ⟨V, hVz, hVy⟩ := hy_loc z
    exact ⟨V, hVz, (inter_subset_inter_right V hx_sub_y).trans hVy⟩
  have hx_closed : IsClosed (Set.range x) := by
    simpa [Set.image_univ] using isClosed_image_of_local_subsingleton hx_loc Set.univ
  obtain ⟨k', hk'⟩ := hU_basis.mem_iff.mp (hx_closed.isOpen_compl.mem_nhds hx_not_p)
  let m' : ℕ := max k' (m + 1)
  have hm_lt : m < m' := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
  have hdisj : U m' ∩ Set.range x = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro z ⟨hzU, hzx⟩
    exact hk' (hU_basis.antitone (le_max_left k' (m + 1)) hzU) hzx
  exact ⟨⟨m', x, hm_lt, hx_inj, hx_sub, hx_not_p, hx_closed, hx_loc, hdisj⟩⟩

/-- **van Douwen's characterization** (Lemma 8.3 of van Douwen 1984): a first-countable
paracompact Hausdorff space $X$ is locally compact if and only if it contains no closed subspace
homeomorphic to `MetricFan`. -/
theorem locallyCompactSpace_iff_not_exists_isClosedEmbedding_metricFan
    {X : Type*} [TopologicalSpace X] [T2Space X] [FirstCountableTopology X] [ParacompactSpace X] :
    LocallyCompactSpace X ↔ ¬ ∃ f : MetricFan → X, IsClosedEmbedding f := by
  classical
  refine ⟨fun _ ⟨f, hf⟩ ↦ not_locallyCompactSpace_metricFan hf.locallyCompactSpace,
    fun hnot_emb ↦ ?_⟩
  -- Step 1: Locate a point `p` with no compact neighborhood and a shrinking open basis `U`.
  by_contra hnot_lc
  have hnot_wlc : ¬ WeaklyLocallyCompactSpace X := fun _ ↦ hnot_lc inferInstance
  have hex_p : ∃ p : X, ∀ K ∈ 𝓝 p, ¬ IsCompact K := by
    by_contra! hall
    exact hnot_wlc ⟨fun x ↦ let ⟨K, hKx, hKc⟩ := hall x; ⟨K, hKc, hKx⟩⟩
  obtain ⟨p, hp_not_comp⟩ := hex_p
  have : NormalSpace X := NormalSpace.of_paracompactSpace_r1Space
  obtain ⟨U, hU_open, hpU, hU_cl, hU_basis⟩ := exists_closure_antitoneBasis p
  -- Step 2: Recursively build pairwise disjoint closed discrete sequences in `U (nSeq b)`.
  let stepFn (m : ℕ) : FanStepData X U p m :=
    Classical.choice (exists_fanStepData hU_open hpU hU_cl hU_basis hp_not_comp m)
  let nSeq : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (stepFn prev).nextIdx
  let dataSeq : ∀ b : ℕ, FanStepData X U p (nSeq b) := fun b ↦ stepFn (nSeq b)
  let x : ℕ → ℕ → X := fun b a ↦ (dataSeq b).seq a
  have hn_strictMono : StrictMono nSeq := strictMono_nat_of_lt_succ fun b ↦ (dataSeq b).idx_gt
  have hle_n : ∀ b, b ≤ nSeq b := hn_strictMono.id_le
  have hx_disj : ∀ {b₁ b₂ : ℕ}, b₁ ≠ b₂ → Disjoint (Set.range (x b₁)) (Set.range (x b₂)) := by
    suffices hlt : ∀ {b₁ b₂ : ℕ}, b₁ < b₂ → Disjoint (Set.range (x b₁)) (Set.range (x b₂)) from
      fun {b₁ b₂} hne ↦ (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm
    intro b₁ b₂ h12
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hle : nSeq (b₁ + 1) ≤ nSeq b₂ := hn_strictMono.monotone (Nat.succ_le_of_lt h12)
    have hzU : z ∈ U (nSeq (b₁ + 1)) := hU_basis.antitone hle ((dataSeq b₂).mem_U hz₂)
    exact Set.notMem_empty z ((dataSeq b₁).disj_next ▸ ⟨hzU, hz₁⟩)
  -- Step 3: Define the fan map `f : MetricFan → X` and verify continuity and injectivity.
  let f : MetricFan → X
    | .top => p
    | .branch a b => x b a
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    cases z with
    | top =>
      rw [ContinuousAt, hU_basis.toHasBasis.tendsto_right_iff]
      intro k _
      refine Filter.eventually_of_mem
        ((MetricFan.isOpen_topNhds k).mem_nhds (MetricFan.mem_topNhds_iff.mpr (Or.inl rfl)))
        fun w hw ↦ ?_
      rcases MetricFan.mem_topNhds_iff.mp hw with rfl | ⟨a, b, hkb, rfl⟩
      · exact hpU k
      · exact hU_basis.antitone (hkb.le.trans (hle_n b)) ((dataSeq b).mem_U ⟨a, rfl⟩)
    | branch a b =>
      refine (continuousAt_const (y := f (.branch a b))).congr
        (Filter.eventually_of_mem ((MetricFan.isOpen_singleton_branch a b).mem_nhds rfl)
          fun w hw ↦ ?_)
      rw [mem_singleton_iff.mp hw]
  have hf_inj : Injective f := fun w₁ w₂ heq ↦ by
    cases w₁ with
    | top =>
      cases w₂ with
      | top => rfl
      | branch a b => exact False.elim ((dataSeq b).not_mem_p ⟨a, heq.symm⟩)
    | branch a₁ b₁ =>
      cases w₂ with
      | top => exact False.elim ((dataSeq b₁).not_mem_p ⟨a₁, heq⟩)
      | branch a₂ b₂ =>
        have hb : b₁ = b₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hx_disj hne) ⟨a₁, rfl⟩ ⟨a₂, heq.symm⟩
        subst hb
        exact congrArg (fun a ↦ MetricFan.branch a b₁) ((dataSeq b₁).inj heq)
  -- Step 4: Verify that `f` is a closed map, yielding the desired closed embedding.
  have hf_closedMap : IsClosedMap f := fun F hF_closed ↦ by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hyF
    by_cases hyp : y = p
    · have htop_nmem : MetricFan.top ∉ F := fun h ↦ hyF ⟨.top, h, hyp.symm⟩
      obtain ⟨k, -, hk⟩ :=
        MetricFan.hasBasis_nhds_top.mem_iff.mp (hF_closed.isOpen_compl.mem_nhds htop_nmem)
      let B : Set X := ⋃ b ∈ Finset.range (k + 1), Set.range (x b)
      have hB_closed : IsClosed B :=
        isClosed_biUnion_finset fun b _ ↦ (dataSeq b).closed
      have hsub_B : f '' F ⊆ B := by
        rintro _ ⟨w, hwF, rfl⟩
        cases w with
        | top => exact False.elim (htop_nmem hwF)
        | branch a b =>
          have hnot : ¬ k < b := fun hkb ↦
            hk (MetricFan.mem_topNhds_iff.mpr (Or.inr ⟨a, b, hkb, rfl⟩)) hwF
          exact mem_iUnion₂.mpr ⟨b, Finset.mem_range.mpr (by omega), a, rfl⟩
      have hpB : y ∉ B := by
        rw [hyp]
        simp only [B, mem_iUnion, Finset.mem_range, mem_range, exists_prop, not_exists, not_and]
        intro b _ a h
        exact (dataSeq b).not_mem_p ⟨a, h⟩
      exact Filter.mem_of_superset (hB_closed.isOpen_compl.mem_nhds hpB)
        fun z hzB hzF ↦ hzB (hsub_B hzF)
    · obtain ⟨V₁, V₂, hV₁o, hV₂o, hpV₁, hyV₂, hdisj⟩ := t2_separation (Ne.symm hyp)
      have hV₁cl : y ∉ closure V₁ := fun hcl ↦
        let ⟨z, hzV₂, hzV₁⟩ := mem_closure_iff.mp hcl V₂ hV₂o hyV₂
        Set.disjoint_left.mp hdisj hzV₁ hzV₂
      obtain ⟨m, hmV₁⟩ := hU_basis.mem_iff.mp (hV₁o.mem_nhds hpV₁)
      have hy_cl_U : y ∉ closure (U (nSeq m)) := fun hcl ↦
        hV₁cl (closure_mono ((hU_basis.antitone (hle_n m)).trans hmV₁) hcl)
      let O : Set X := (closure (U (nSeq m)))ᶜ
      let K : Set X := ⋃ b ∈ Finset.range m,
        (x b) '' {a : ℕ | MetricFan.branch a b ∈ F}
      have hK_closed : IsClosed K := isClosed_biUnion_finset fun b _ ↦
        isClosed_image_of_local_subsingleton (dataSeq b).local_sub _
      have hyK : y ∉ K := by
        simp only [K, mem_iUnion, Finset.mem_range, mem_image, mem_ofPred_eq, exists_prop,
          not_exists, not_and]
        intro b _ a haF hax
        exact hyF ⟨.branch a b, haF, hax⟩
      refine Filter.mem_of_superset
        ((isClosed_closure.isOpen_compl.inter hK_closed.isOpen_compl).mem_nhds ⟨hy_cl_U, hyK⟩)
        fun z ⟨hzO, hzK⟩ ⟨w, hwF, hzw⟩ ↦ ?_
      cases w with
      | top => exact hzO (subset_closure (hzw ▸ hpU (nSeq m)))
      | branch a b =>
        by_cases hbm : b < m
        · exact hzK (mem_iUnion₂.mpr ⟨b, Finset.mem_range.mpr hbm, a, hwF, hzw⟩)
        · have hle : nSeq m ≤ nSeq b := hn_strictMono.monotone (Nat.le_of_not_lt hbm)
          have hzU : z ∈ U (nSeq m) := hU_basis.antitone hle (hzw ▸ (dataSeq b).mem_U ⟨a, rfl⟩)
          exact hzO (subset_closure hzU)
  exact hnot_emb
    ⟨f, IsClosedEmbedding.of_continuous_injective_isClosedMap hf_cont hf_inj hf_closedMap⟩

/-- Non-local-compactness witness: `MetricFan` itself admits a closed embedding of `MetricFan`. -/
theorem exists_isClosedEmbedding_metricFan_self :
    ∃ f : MetricFan → MetricFan, IsClosedEmbedding f :=
  ⟨id, IsClosedEmbedding.id⟩

/-- Local-compactness witness: $\mathbb{R}$ admits no closed embedding of `MetricFan`. -/
theorem not_exists_isClosedEmbedding_metricFan_real :
    ¬ ∃ f : MetricFan → ℝ, IsClosedEmbedding f :=
  locallyCompactSpace_iff_not_exists_isClosedEmbedding_metricFan.mp inferInstance

end TopologicalSpace
