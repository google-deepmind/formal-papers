/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.BestProximity

/-!
# Sankar Raj's $P$-Property, Weak $P$-Property, and Proximal Limit Extraction

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module extends
`PaperLib.Topology.FixedPoint.BestProximity` with:

1. **Sankar Raj's $P$-property and Zhang--Su--Cheng's weak $P$-property**:
   `Metric.HasPProperty` and `Metric.HasWeakPProperty` on pairs of subsets $(A, B)$ in a
   pseudometric space, their proximal-subset nonemptiness and distance comparison APIs, the
   implication `HasPProperty → HasWeakPProperty`, and self-pair instances on metric spaces.
2. **Approximate compactness limit extraction**: closedness-to-approximate-compactness criterion
   and sequential proximal limit membership lemmas
   `Metric.IsApproximativelyCompactWRT.exists_mem_proximalSubset_of_tendsto` and
   `Metric.IsApproximativelyCompactWRT.exists_mem_proximalSubset_right_of_tendsto`.
3. **Interval and discrete witnesses on $\mathbb{R}$**: concrete examples verifying the
   $P$-property on $([0, 1], [2, 3])$, refuting the weak $P$-property on $(\{-1, 1\}, \{0\})$,
   and strictly separating `HasWeakPProperty` from `HasPProperty` on $(\{0\}, \{-1, 1\})$.

## Main definitions

* `Metric.HasPProperty`: Sankar Raj's $P$-property for a pair of subsets $(A, B)$ in a
  pseudometric space.
* `Metric.HasWeakPProperty`: Zhang--Su--Cheng's weak $P$-property for a pair of subsets $(A, B)$
  in a pseudometric space.

## Main results

* `Metric.hasPProperty_def`, `Metric.hasPProperty_iff`,
  `Metric.HasPProperty.nonempty_proximalSubset`,
  `Metric.HasPProperty.nonempty_proximalSubset_right`, `Metric.HasPProperty.dist_eq`,
  `Metric.hasPProperty_self`: characterization and basic API for `Metric.HasPProperty`.
* `Metric.hasWeakPProperty_def`, `Metric.hasWeakPProperty_iff`,
  `Metric.HasWeakPProperty.nonempty_proximalSubset`,
  `Metric.HasWeakPProperty.nonempty_proximalSubset_right`,
  `Metric.HasPProperty.hasWeakPProperty`, `Metric.HasWeakPProperty.dist_le`,
  `Metric.hasWeakPProperty_self`: characterization, implication from the $P$-property, and basic
  API for `Metric.HasWeakPProperty`.
* `IsClosed.isApproximativelyCompactWRT_of_subseq`,
  `Metric.IsApproximativelyCompactWRT.exists_mem_proximalSubset_of_tendsto`,
  `Metric.IsApproximativelyCompactWRT.exists_mem_proximalSubset_right_of_tendsto`: closed
  subsequence equivalence and proximal-subset limit extraction under approximate compactness.
* `Metric.proximalSubset_Icc_zero_one_two_three`, `Metric.proximalSubset_Icc_two_three_zero_one`,
  `Metric.hasPProperty_Icc_zero_one_two_three`, `Metric.hasWeakPProperty_Icc_zero_one_two_three`,
  `Metric.setInfDist_pair_neg_one_one_singleton_zero`,
  `Metric.not_hasWeakPProperty_pair_neg_one_one_singleton_zero`,
  `Metric.not_hasPProperty_pair_neg_one_one_singleton_zero`,
  `Metric.setInfDist_singleton_zero_pair_neg_one_one`,
  `Metric.hasWeakPProperty_singleton_zero_pair_neg_one_one`,
  `Metric.not_hasPProperty_singleton_zero_pair_neg_one_one`: concrete witnesses and strict
  separation between `Metric.HasWeakPProperty` and `Metric.HasPProperty`.

## References

* V. Sankar Raj, *A best proximity point theorem for weakly contractive non-self-mappings*,
  Nonlinear Anal. **74** (2011), 4804–4808, `doi:10.1016/j.na.2011.04.052`.
* J. Zhang, Y. Su, and Q. Cheng, *A note on 'A best proximity point theorem for weakly
  contractive non-self-mappings'*, Fixed Point Theory Appl. **2013**, 2013:83,
  `doi:10.1186/1687-1812-2013-83`.
* T. Suzuki, *The existence of best proximity points with the weak P-property*, Fixed Point Theory
  Appl. **2013**, 2013:259, `doi:10.1186/1687-1812-2013-259`.
* A. Abkar and M. Gabeleh, *A Note on Some Best Proximity Point Theorems Proved under P-Property*,
  Abstr. Appl. Anal. **2013** (2013), 1–3, `doi:10.1155/2013/189567`.
* A. A. Eldred and P. Veeramani, *Existence and convergence of best proximity points*, J. Math.
  Anal. Appl. **323** (2006), 1001–1006, `doi:10.1016/j.jmaa.2005.10.081`.
* K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press,
  1990, `doi:10.1017/cbo9780511526152`, `ISBN 9780521382892`.
* Mohamed Rossafi, Abdelkarim Kari, *Best proximity point of generalized $\theta-\phi-$proximal
  non-self contractions*, arXiv:2309.08606 (2023) (source licensed under CC BY 4.0).

## Tags

best proximity point, P-property, weak P-property, proximal subset, approximative compactness
-/

public section

open Filter Set
open scoped Topology

namespace Metric

section PProperty

variable {X : Type*} [PseudoMetricSpace X]

/-- A pair of subsets $(A, B)$ satisfies Sankar Raj's *$P$-property* if $A_0$ is nonempty and
$d(x_1, y_1) = d(x_2, y_2) = \mathrm{setInfDist}(A, B)$ implies $d(x_1, x_2) = d(y_1, y_2)$ for all
$x_1, x_2 \in A_0$ and $y_1, y_2 \in B_0$. -/
@[expose]
def HasPProperty (A B : Set X) : Prop :=
  (proximalSubset A B).Nonempty ∧
    ∀ x₁ ∈ proximalSubset A B, ∀ x₂ ∈ proximalSubset A B,
      ∀ y₁ ∈ proximalSubset B A, ∀ y₂ ∈ proximalSubset B A,
        dist x₁ y₁ = setInfDist A B → dist x₂ y₂ = setInfDist A B → dist x₁ x₂ = dist y₁ y₂

/-- Unfolding identity for `Metric.HasPProperty`. -/
theorem hasPProperty_def (A B : Set X) :
    HasPProperty A B =
      ((proximalSubset A B).Nonempty ∧
        ∀ x₁ ∈ proximalSubset A B, ∀ x₂ ∈ proximalSubset A B,
          ∀ y₁ ∈ proximalSubset B A, ∀ y₂ ∈ proximalSubset B A,
            dist x₁ y₁ = setInfDist A B → dist x₂ y₂ = setInfDist A B →
              dist x₁ x₂ = dist y₁ y₂) := by
  rfl

/-- Logical characterization for `Metric.HasPProperty`. -/
@[grind =]
theorem hasPProperty_iff {A B : Set X} :
    HasPProperty A B ↔
      (proximalSubset A B).Nonempty ∧
        ∀ x₁ ∈ proximalSubset A B, ∀ x₂ ∈ proximalSubset A B,
          ∀ y₁ ∈ proximalSubset B A, ∀ y₂ ∈ proximalSubset B A,
            dist x₁ y₁ = setInfDist A B → dist x₂ y₂ = setInfDist A B →
              dist x₁ x₂ = dist y₁ y₂ :=
  Iff.rfl

/-- A pair of subsets $(A, B)$ satisfies Zhang--Su--Cheng's *weak $P$-property* if $A_0$ is
nonempty and $d(x_1, y_1) = d(x_2, y_2) = \mathrm{setInfDist}(A, B)$ implies
$d(x_1, x_2) \le d(y_1, y_2)$ for all $x_1, x_2 \in A_0$ and $y_1, y_2 \in B_0$. -/
@[expose]
def HasWeakPProperty (A B : Set X) : Prop :=
  (proximalSubset A B).Nonempty ∧
    ∀ x₁ ∈ proximalSubset A B, ∀ x₂ ∈ proximalSubset A B,
      ∀ y₁ ∈ proximalSubset B A, ∀ y₂ ∈ proximalSubset B A,
        dist x₁ y₁ = setInfDist A B → dist x₂ y₂ = setInfDist A B → dist x₁ x₂ ≤ dist y₁ y₂

/-- Unfolding identity for `Metric.HasWeakPProperty`. -/
theorem hasWeakPProperty_def (A B : Set X) :
    HasWeakPProperty A B =
      ((proximalSubset A B).Nonempty ∧
        ∀ x₁ ∈ proximalSubset A B, ∀ x₂ ∈ proximalSubset A B,
          ∀ y₁ ∈ proximalSubset B A, ∀ y₂ ∈ proximalSubset B A,
            dist x₁ y₁ = setInfDist A B → dist x₂ y₂ = setInfDist A B →
              dist x₁ x₂ ≤ dist y₁ y₂) := by
  rfl

/-- Logical characterization for `Metric.HasWeakPProperty`. -/
@[grind =]
theorem hasWeakPProperty_iff {A B : Set X} :
    HasWeakPProperty A B ↔
      (proximalSubset A B).Nonempty ∧
        ∀ x₁ ∈ proximalSubset A B, ∀ x₂ ∈ proximalSubset A B,
          ∀ y₁ ∈ proximalSubset B A, ∀ y₂ ∈ proximalSubset B A,
            dist x₁ y₁ = setInfDist A B → dist x₂ y₂ = setInfDist A B →
              dist x₁ x₂ ≤ dist y₁ y₂ := Iff.rfl

/-- If $(A, B)$ satisfies the $P$-property, then `proximalSubset A B` is nonempty. -/
theorem HasPProperty.nonempty_proximalSubset {A B : Set X} (h : HasPProperty A B) :
    (proximalSubset A B).Nonempty := h.1

/-- If $(A, B)$ satisfies the $P$-property, then `proximalSubset B A` is nonempty. -/
theorem HasPProperty.nonempty_proximalSubset_right {A B : Set X} (h : HasPProperty A B) :
    (proximalSubset B A).Nonempty := proximalSubset_nonempty_iff.mp h.1

/-- If $(A, B)$ satisfies the weak $P$-property, then `proximalSubset A B` is nonempty. -/
theorem HasWeakPProperty.nonempty_proximalSubset {A B : Set X} (h : HasWeakPProperty A B) :
    (proximalSubset A B).Nonempty := h.1

/-- If $(A, B)$ satisfies the weak $P$-property, then `proximalSubset B A` is nonempty. -/
theorem HasWeakPProperty.nonempty_proximalSubset_right {A B : Set X} (h : HasWeakPProperty A B) :
    (proximalSubset B A).Nonempty := proximalSubset_nonempty_iff.mp h.1

/-- Every pair satisfying Sankar Raj's $P$-property satisfies the weak $P$-property. -/
theorem HasPProperty.hasWeakPProperty {A B : Set X} (h : HasPProperty A B) :
    HasWeakPProperty A B :=
  ⟨h.1, fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ h₁ h₂ ↦ (h.2 x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ h₁ h₂).le⟩

/-- Under the $P$-property, any two pairs $(x_1, y_1), (x_2, y_2) \in A \times B$ attaining
$\mathrm{setInfDist}(A, B)$ satisfy $d(x_1, x_2) = d(y_1, y_2)$. -/
theorem HasPProperty.dist_eq {A B : Set X} (h : HasPProperty A B) {x₁ y₁ x₂ y₂ : X}
    (hx₁ : x₁ ∈ A) (hy₁ : y₁ ∈ B) (h₁ : dist x₁ y₁ = setInfDist A B)
    (hx₂ : x₂ ∈ A) (hy₂ : y₂ ∈ B) (h₂ : dist x₂ y₂ = setInfDist A B) :
    dist x₁ x₂ = dist y₁ y₂ :=
  h.2 x₁ (mem_proximalSubset_iff.mpr ⟨hx₁, y₁, hy₁, h₁⟩)
    x₂ (mem_proximalSubset_iff.mpr ⟨hx₂, y₂, hy₂, h₂⟩)
    y₁ (mem_proximalSubset_symm_iff.mpr ⟨hy₁, x₁, hx₁, h₁⟩)
    y₂ (mem_proximalSubset_symm_iff.mpr ⟨hy₂, x₂, hx₂, h₂⟩) h₁ h₂

/-- Under the weak $P$-property, any two pairs $(x_1, y_1), (x_2, y_2) \in A \times B$ attaining
$\mathrm{setInfDist}(A, B)$ satisfy $d(x_1, x_2) \le d(y_1, y_2)$. -/
theorem HasWeakPProperty.dist_le {A B : Set X} (h : HasWeakPProperty A B) {x₁ y₁ x₂ y₂ : X}
    (hx₁ : x₁ ∈ A) (hy₁ : y₁ ∈ B) (h₁ : dist x₁ y₁ = setInfDist A B)
    (hx₂ : x₂ ∈ A) (hy₂ : y₂ ∈ B) (h₂ : dist x₂ y₂ = setInfDist A B) :
    dist x₁ x₂ ≤ dist y₁ y₂ :=
  h.2 x₁ (mem_proximalSubset_iff.mpr ⟨hx₁, y₁, hy₁, h₁⟩)
    x₂ (mem_proximalSubset_iff.mpr ⟨hx₂, y₂, hy₂, h₂⟩)
    y₁ (mem_proximalSubset_symm_iff.mpr ⟨hy₁, x₁, hx₁, h₁⟩)
    y₂ (mem_proximalSubset_symm_iff.mpr ⟨hy₂, x₂, hx₂, h₂⟩) h₁ h₂

end PProperty

section MetricSelf

variable {X : Type*} [MetricSpace X]

/-- Any nonempty subset $A$ of a metric space satisfies the $P$-property with itself. -/
theorem hasPProperty_self {A : Set X} (hA : A.Nonempty) : HasPProperty A A := by
  refine ⟨by simpa only [proximalSubset_self] using hA, fun x₁ _ x₂ _ y₁ _ y₂ _ h₁ h₂ ↦ ?_⟩
  rw [setInfDist_self, dist_eq_zero] at h₁ h₂
  rw [h₁, h₂]

/-- Any nonempty subset $A$ of a metric space satisfies the weak $P$-property with itself. -/
theorem hasWeakPProperty_self {A : Set X} (hA : A.Nonempty) : HasWeakPProperty A A :=
  (hasPProperty_self hA).hasWeakPProperty

end MetricSelf

section ApproxCompactLimits

variable {X : Type*} [PseudoMetricSpace X]

/-- For a closed subset $B \subseteq X$, ambient convergence of a minimizing sequence in $B$ is
sufficient for `Metric.IsApproximativelyCompactWRT B A`. -/
theorem _root_.IsClosed.isApproximativelyCompactWRT_of_subseq {B : Set X} (hB : IsClosed B)
    {A : Set X}
    (hsub : ∀ y : ℕ → X, (∀ n, y n ∈ B) →
      (∃ x ∈ A, Tendsto (fun n ↦ dist x (y n)) atTop (𝓝 (infDist x B))) →
      ∃ b : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 b)) :
    IsApproximativelyCompactWRT B A := by
  rw [isApproximativelyCompactWRT_iff]
  intro y hy hlim
  obtain ⟨b, φ, hφ, hb_lim⟩ := hsub y hy hlim
  exact ⟨b, hB.mem_of_tendsto hb_lim (Eventually.of_forall fun k ↦ hy (φ k)), φ, hφ, hb_lim⟩

private lemma tendsto_dist_infDist_of_squeeze {S : Set X} {z : X} {d : ℝ}
    {s t : ℕ → X} (hle_inf : d ≤ infDist z S)
    (hle_seq : ∀ n, infDist z S ≤ dist z (s n))
    (hseq_le : ∀ n, dist z (s n) ≤ dist z (t n) + d)
    (ht_tend : Tendsto t atTop (𝓝 z)) :
    Tendsto (fun n ↦ dist z (s n)) atTop (𝓝 d) ∧
      Tendsto (fun n ↦ dist z (s n)) atTop (𝓝 (infDist z S)) := by
  have hupper : Tendsto (fun n ↦ dist z (t n) + d) atTop (𝓝 d) := by
    have hdist_t : Tendsto (fun n ↦ dist z (t n)) atTop (𝓝 0) := by
      simpa only [dist_self] using (tendsto_const_nhds (x := z)).dist ht_tend
    simpa only [zero_add] using hdist_t.add (tendsto_const_nhds (x := d))
  have htend_d : Tendsto (fun n ↦ dist z (s n)) atTop (𝓝 d) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ hle_inf.trans (hle_seq n)) hseq_le
  have hinf_eq : infDist z S = d :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_d hle_seq) hle_inf
  exact ⟨htend_d, hinf_eq ▸ htend_d⟩

/-- If $B$ is approximately compact with respect to $A$, $(u_n) \subseteq B$,
$w_n \to u^* \in A$, and $d(w_{n+1}, u_n) = \mathrm{setInfDist}(A, B)$ for all $n$, then
$u^* \in A_0$. -/
theorem IsApproximativelyCompactWRT.exists_mem_proximalSubset_of_tendsto {A B : Set X}
    (hB_ac : IsApproximativelyCompactWRT B A) (hB_ne : B.Nonempty)
    {w u : ℕ → X} {u_star : X} (hu : ∀ n, u n ∈ B)
    (hw_tend : Tendsto w atTop (𝓝 u_star)) (hu_mem : u_star ∈ A)
    (hdist : ∀ n, dist (w (n + 1)) (u n) = setInfDist A B) :
    u_star ∈ proximalSubset A B := by
  have hle_inf : setInfDist A B ≤ infDist u_star B := setInfDist_le_infDist hu_mem hB_ne
  have hseq_le : ∀ n, dist u_star (u n) ≤ dist u_star (w (n + 1)) + setInfDist A B := fun n ↦ by
    calc dist u_star (u n)
        ≤ dist u_star (w (n + 1)) + dist (w (n + 1)) (u n) := dist_triangle _ _ _
      _ = dist u_star (w (n + 1)) + setInfDist A B := by rw [hdist n]
  obtain ⟨htend_setInf, htend_inf⟩ := tendsto_dist_infDist_of_squeeze hle_inf
    (fun n ↦ infDist_le_dist_of_mem (hu n)) hseq_le (hw_tend.comp (tendsto_add_atTop_nat 1))
  obtain ⟨b, hb_mem, φ, hφ, hb_tend⟩ :=
    (isApproximativelyCompactWRT_iff.mp hB_ac) u hu ⟨u_star, hu_mem, htend_inf⟩
  exact mem_proximalSubset_iff.mpr ⟨hu_mem, b, hb_mem, tendsto_nhds_unique
    (tendsto_const_nhds.dist hb_tend) (htend_setInf.comp hφ.tendsto_atTop)⟩

/-- If $A$ is approximately compact with respect to $B$, $(w_n) \subseteq A$,
$u_n \to v \in B$, and $d(w_{n+1}, u_n) = \mathrm{setInfDist}(A, B)$ for all $n$, then
$v \in B_0$. -/
theorem IsApproximativelyCompactWRT.exists_mem_proximalSubset_right_of_tendsto {A B : Set X}
    (hA_ac : IsApproximativelyCompactWRT A B)
    {w u : ℕ → X} {v : X} (hw : ∀ n, w n ∈ A)
    (hu_tend : Tendsto u atTop (𝓝 v)) (hv_mem : v ∈ B)
    (hdist : ∀ n, dist (w (n + 1)) (u n) = setInfDist A B) :
    v ∈ proximalSubset B A := by
  have hle_inf : setInfDist A B ≤ infDist v A := by
    rw [setInfDist_comm]
    exact setInfDist_le_infDist hv_mem ⟨w 0, hw 0⟩
  have hseq_le : ∀ n, dist v (w (n + 1)) ≤ dist v (u n) + setInfDist A B := fun n ↦ by
    calc dist v (w (n + 1))
        ≤ dist v (u n) + dist (u n) (w (n + 1)) := dist_triangle _ _ _
      _ = dist v (u n) + setInfDist A B := by rw [dist_comm (u n), hdist n]
  obtain ⟨htend_setInf, htend_inf⟩ := tendsto_dist_infDist_of_squeeze hle_inf
    (fun n ↦ infDist_le_dist_of_mem (hw (n + 1))) hseq_le hu_tend
  obtain ⟨a, ha_mem, φ, hφ, ha_tend⟩ :=
    (isApproximativelyCompactWRT_iff.mp hA_ac) (fun n ↦ w (n + 1)) (fun n ↦ hw (n + 1))
      ⟨v, hv_mem, htend_inf⟩
  exact mem_proximalSubset_symm_iff.mpr ⟨hv_mem, a, ha_mem, (dist_comm v a).symm.trans
    (tendsto_nhds_unique (tendsto_const_nhds.dist ha_tend) (htend_setInf.comp hφ.tendsto_atTop))⟩

end ApproxCompactLimits

section Witnesses

private lemma eq_one_and_eq_two_of_mem_Icc_dist_eq_one {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (2 : ℝ) 3) (hxy : |x - y| = 1) :
    x = 1 ∧ y = 2 := by
  have hyx : 0 ≤ y - x := by linarith [hx.2, hy.1]
  rw [abs_sub_comm, abs_of_nonneg hyx] at hxy
  exact ⟨by linarith [hx.2, hy.1], by linarith [hx.2, hy.1]⟩

/-- The left proximal subset of $([0, 1], [2, 3])$ in $\mathbb{R}$ is $\{1\}$. -/
theorem proximalSubset_Icc_zero_one_two_three :
    proximalSubset (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3) = {1} := by
  ext x
  simp only [mem_proximalSubset_iff, setInfDist_Icc_zero_one_two_three,
    mem_singleton_iff, Real.dist_eq]
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    exact (eq_one_and_eq_two_of_mem_Icc_dist_eq_one hx hy hxy).1
  · rintro rfl
    exact ⟨⟨by norm_num, le_rfl⟩, 2, ⟨le_rfl, by norm_num⟩, by norm_num⟩

/-- The right proximal subset of $([0, 1], [2, 3])$ in $\mathbb{R}$ is $\{2\}$. -/
theorem proximalSubset_Icc_two_three_zero_one :
    proximalSubset (Icc (2 : ℝ) 3) (Icc (0 : ℝ) 1) = {2} := by
  ext y
  simp only [mem_proximalSubset_symm_iff, setInfDist_Icc_zero_one_two_three,
    mem_singleton_iff, Real.dist_eq]
  constructor
  · rintro ⟨hy, x, hx, hxy⟩
    exact (eq_one_and_eq_two_of_mem_Icc_dist_eq_one hx hy hxy).2
  · rintro rfl
    exact ⟨⟨le_rfl, by norm_num⟩, 1, ⟨by norm_num, le_rfl⟩, by norm_num⟩

/-- The interval pair $([0, 1], [2, 3])$ in $\mathbb{R}$ satisfies Sankar Raj's $P$-property. -/
theorem hasPProperty_Icc_zero_one_two_three :
    HasPProperty (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3) := by
  rw [hasPProperty_iff, proximalSubset_Icc_zero_one_two_three,
    proximalSubset_Icc_two_three_zero_one]
  refine ⟨singleton_nonempty 1, fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ _ _ ↦ ?_⟩
  rcases hx₁ with rfl; rcases hx₂ with rfl; rcases hy₁ with rfl; rcases hy₂ with rfl
  simp only [dist_self]

/-- The interval pair $([0, 1], [2, 3])$ in $\mathbb{R}$ satisfies the weak $P$-property. -/
theorem hasWeakPProperty_Icc_zero_one_two_three :
    HasWeakPProperty (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3) :=
  hasPProperty_Icc_zero_one_two_three.hasWeakPProperty

/-- The set-to-set infimum distance between $\{-1, 1\}$ and $\{0\}$ in $\mathbb{R}$ is $1$. -/
theorem setInfDist_pair_neg_one_one_singleton_zero :
    setInfDist ({-1, 1} : Set ℝ) ({0} : Set ℝ) = 1 := by
  refine le_antisymm ?_ ?_
  · calc setInfDist ({-1, 1} : Set ℝ) ({0} : Set ℝ)
        ≤ dist (1 : ℝ) 0 := setInfDist_le_dist (Or.inr rfl) rfl
      _ = 1 := by norm_num [Real.dist_eq]
  · refine (le_setInfDist_iff ⟨1, Or.inr rfl⟩ ⟨0, rfl⟩).mpr fun x hx y hy ↦ ?_
    rcases hx with rfl | rfl <;> rcases hy with rfl <;> norm_num [Real.dist_eq]

/-- The discrete pair $(\{-1, 1\}, \{0\})$ in $\mathbb{R}$ fails the weak $P$-property. -/
theorem not_hasWeakPProperty_pair_neg_one_one_singleton_zero :
    ¬ HasWeakPProperty ({-1, 1} : Set ℝ) ({0} : Set ℝ) := by
  intro h
  have h1 : dist (-1 : ℝ) 0 = setInfDist ({-1, 1} : Set ℝ) ({0} : Set ℝ) := by
    rw [setInfDist_pair_neg_one_one_singleton_zero]
    norm_num [Real.dist_eq]
  have h2 : dist (1 : ℝ) 0 = setInfDist ({-1, 1} : Set ℝ) ({0} : Set ℝ) := by
    rw [setInfDist_pair_neg_one_one_singleton_zero]
    norm_num [Real.dist_eq]
  have hle := h.dist_le (x₁ := -1) (y₁ := 0) (x₂ := 1) (y₂ := 0)
    (Or.inl rfl) rfl h1 (Or.inr rfl) rfl h2
  norm_num [Real.dist_eq] at hle

/-- The discrete pair $(\{-1, 1\}, \{0\})$ in $\mathbb{R}$ fails Sankar Raj's $P$-property. -/
theorem not_hasPProperty_pair_neg_one_one_singleton_zero :
    ¬ HasPProperty ({-1, 1} : Set ℝ) ({0} : Set ℝ) :=
  fun h ↦ not_hasWeakPProperty_pair_neg_one_one_singleton_zero h.hasWeakPProperty

/-- The set-to-set infimum distance between $\{0\}$ and $\{-1, 1\}$ in $\mathbb{R}$ is $1$. -/
theorem setInfDist_singleton_zero_pair_neg_one_one :
    setInfDist ({0} : Set ℝ) ({-1, 1} : Set ℝ) = 1 := by
  rw [setInfDist_comm, setInfDist_pair_neg_one_one_singleton_zero]

/-- The discrete pair $(\{0\}, \{-1, 1\})$ in $\mathbb{R}$ satisfies the weak $P$-property. -/
theorem hasWeakPProperty_singleton_zero_pair_neg_one_one :
    HasWeakPProperty ({0} : Set ℝ) ({-1, 1} : Set ℝ) := by
  rw [hasWeakPProperty_iff]
  refine ⟨⟨0, mem_proximalSubset_iff.mpr ⟨rfl, 1, Or.inr rfl, ?_⟩⟩,
    fun x₁ hx₁ x₂ hx₂ _ _ _ _ _ _ ↦ ?_⟩
  · rw [setInfDist_singleton_zero_pair_neg_one_one]
    norm_num [Real.dist_eq]
  · have hx₁0 : x₁ = 0 := mem_singleton_iff.mp (proximalSubset_subset _ _ hx₁)
    have hx₂0 : x₂ = 0 := mem_singleton_iff.mp (proximalSubset_subset _ _ hx₂)
    rw [hx₁0, hx₂0, dist_self]
    exact dist_nonneg

/-- The discrete pair $(\{0\}, \{-1, 1\})$ in $\mathbb{R}$ fails Sankar Raj's $P$-property,
strictly separating `HasWeakPProperty` from `HasPProperty`. -/
theorem not_hasPProperty_singleton_zero_pair_neg_one_one :
    ¬ HasPProperty ({0} : Set ℝ) ({-1, 1} : Set ℝ) := by
  intro h
  have h1 : dist (0 : ℝ) (-1) = setInfDist ({0} : Set ℝ) ({-1, 1} : Set ℝ) := by
    rw [setInfDist_singleton_zero_pair_neg_one_one]
    norm_num [Real.dist_eq]
  have h2 : dist (0 : ℝ) 1 = setInfDist ({0} : Set ℝ) ({-1, 1} : Set ℝ) := by
    rw [setInfDist_singleton_zero_pair_neg_one_one]
    norm_num [Real.dist_eq]
  have heq := h.dist_eq (x₁ := 0) (y₁ := -1) (x₂ := 0) (y₂ := 1)
    rfl (Or.inl rfl) h1 rfl (Or.inr rfl) h2
  norm_num [Real.dist_eq] at heq

end Witnesses

end Metric
