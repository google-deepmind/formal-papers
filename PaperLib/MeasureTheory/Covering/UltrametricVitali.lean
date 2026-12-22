module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Ultrametric Vitali Covering, Non-Archimedean Differentiation, and Satellite Obstructions

This module develops dimension-free Vitali and measurable disjoint ball coverings on ultrametric
spaces, the canonical ultrametric Vitali family and concentric closed-ball differentiation theorems
for locally finite Borel measures, and quantitative Besicovitch satellite multiplicity bounds
contrasted with the infinite-dimensional Hilbert space obstruction on
$\ell^2(\mathbb{N}, \mathbb{R})$:

1. **Exact finite disjointification and $\tau$-enlargement Vitali covering**:
   On any ultrametric pseudometric space (`IsUltrametricDist X`), finite unions of closed or open
   balls admit pairwise disjoint subfamilies with identical union
   (`IsUltrametricDist.exists_subset_pairwiseDisjoint_biUnion_closedBall_eq`,
   `IsUltrametricDist.exists_subset_pairwiseDisjoint_biUnion_ball_eq`), and arbitrary families of
   uniformly bounded radii admit pairwise disjoint subfamilies whose $\tau$-enlargements cover every
   original ball for any $\tau > 1$ without dimensional or $1 + 2\tau$ geometric loss
   (`IsUltrametricDist.exists_disjoint_subfamily_covering_enlargement_closedBall`,
   `IsUltrametricDist.exists_disjoint_subfamily_covering_enlargement_ball`).
2. **Almost-everywhere disjoint ball covering, Vitali family, and differentiation**:
   On a second-countable ultrametric pseudometric space with open sets measurable, every positive
   closed ball is open, so Lindelöf exhaustion combined with finite exact disjointification extracts
   a finite disjoint closed-ball family capturing at least half the measure of any target set
   (`IsUltrametricDist.exists_finset_disjoint_closedBall_measure_diff_le`). Iterating across
   remnants yields countable pairwise disjoint closed-ball coverings up to $\mu$-null sets for any
   `SFinite` measure (`IsUltrametricDist.exists_disjoint_closedBall_covering_ae`) and outer-regular
   $(\mu(s) + \varepsilon)$-mass disjoint coverings
   (`IsUltrametricDist.exists_countable_disjoint_closedBall_measure_le_add`), assembling the
   canonical Vitali family (`IsUltrametricDist.vitaliFamily`) and concentric closed-ball
   Radon–Nikodym, Lebesgue density, and Bochner Lebesgue differentiation theorems.
3. **Quantitative Besicovitch multiplicity and failure on $\ell^2(\mathbb{N}, \mathbb{R})$**:
   We introduce the quantitative satellite-free Besicovitch covering class
   `HasBesicovitchCoveringWith α N`, prove its characterization of `HasBesicovitchCovering α`,
   monotonicity in $N$, isometric and subtype permanence, non-existence at $N = 0$ on nonempty
   spaces, finite-dimensional real normed space bounds at `Besicovitch.multiplicity E` and
   $5^{\mathrm{finrank}_{\mathbb{R}} E}$, and construct explicit $(N + 1)$-point satellite
   configurations (`Besicovitch.lpTwoSatelliteConfig`) refuting `HasBesicovitchCoveringWith` at
   every $N$ and `HasBesicovitchCovering` on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- `IsUltrametricDist.exists_subset_pairwiseDisjoint_biUnion_closedBall_eq`,
  `IsUltrametricDist.exists_subset_pairwiseDisjoint_biUnion_ball_eq`
- `IsUltrametricDist.exists_disjoint_subfamily_covering_enlargement_closedBall`,
  `IsUltrametricDist.exists_disjoint_subfamily_covering_union_enlargement_closedBall`,
  `IsUltrametricDist.exists_disjoint_subfamily_covering_enlargement_ball`,
  `IsUltrametricDist.exists_disjoint_subfamily_covering_union_enlargement_ball`
- `IsUltrametricDist.exists_finset_disjoint_closedBall_measure_diff_le`,
  `IsUltrametricDist.exists_disjoint_closedBall_covering_ae_of_finiteMeasure`,
  `IsUltrametricDist.exists_disjoint_closedBall_covering_ae`,
  `IsUltrametricDist.exists_countable_disjoint_closedBall_measure_le_add`
- `IsUltrametricDist.vitaliFamily`, `IsUltrametricDist.vitaliFamily_setsAt`,
  `IsUltrametricDist.tendsto_filterAt`
- `IsUltrametricDist.ae_tendsto_rnDeriv`,
  `IsUltrametricDist.ae_tendsto_measure_inter_div_of_measurableSet`,
  `IsUltrametricDist.ae_tendsto_measure_inter_div`,
  `IsUltrametricDist.ae_restrict_tendsto_measure_inter_div`,
  `IsUltrametricDist.ae_eq_setOf_tendsto_measure_inter_div`,
  `IsUltrametricDist.ae_tendsto_average_closedBall_norm_sub`,
  `IsUltrametricDist.ae_tendsto_average_closedBall`
- `HasBesicovitchCoveringWith`, `hasBesicovitchCoveringWith_iff`,
  `HasBesicovitchCoveringWith.hasBesicovitchCovering`, `hasBesicovitchCovering_iff_exists`,
  `not_hasBesicovitchCoveringWith_zero`, `HasBesicovitchCoveringWith.mono`
- `Isometry.hasBesicovitchCoveringWith`, `Subtype.hasBesicovitchCoveringWith`,
  `Isometric.hasBesicovitchCoveringWith_iff`,
  `NormedSpace.hasBesicovitchCoveringWith_multiplicity`,
  `NormedSpace.hasBesicovitchCoveringWith_five_pow_finrank`
- `Besicovitch.SatelliteConfig.restrict`, `Besicovitch.lpTwoSatelliteConfig`,
  `Besicovitch.not_hasBesicovitchCoveringWith_lp_two`,
  `Besicovitch.not_hasBesicovitchCovering_lp_two`,
  `Besicovitch.exists_nontrivial_hasBesicovitchCoveringWith`,
  `Besicovitch.exists_nontrivial_not_hasBesicovitchCoveringWith`
-/

@[expose] public section

open Filter Fin MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Dimension-Free Ultrametric Vitali Covering -/

namespace IsUltrametricDist

private lemma exists_subset_pairwiseDisjoint_biUnion_eq_of_trichotomy {X ι : Type*}
    (B : ι → Set X) (htri : ∀ i j, B i ⊆ B j ∨ B j ⊆ B i ∨ Disjoint (B i) (B j))
    (s : Finset ι) :
    ∃ t ⊆ s, (t : Set ι).PairwiseDisjoint B ∧ (⋃ i ∈ t, B i) = ⋃ i ∈ s, B i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨∅, Subset.rfl, by simp, by simp⟩
  | insert a s _ ih =>
    obtain ⟨t, hts, hdisj, hunion⟩ := ih
    by_cases hex : ∃ j ∈ t, B a ⊆ B j
    · obtain ⟨j, hjt, hsub⟩ := hex
      refine ⟨t, hts.trans (Finset.subset_insert a s), hdisj, ?_⟩
      rw [Finset.set_biUnion_insert, ← hunion]
      exact (union_eq_right.2 (hsub.trans (subset_biUnion_of_mem hjt))).symm
    · push Not at hex
      let t' := t.filter fun j ↦ ¬ B j ⊆ B a
      have hdisj_a : ∀ j ∈ t', Disjoint (B a) (B j) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rcases htri a j with h1 | h2 | h3
        · exact (hex j hj.1 h1).elim
        · exact (hj.2 h2).elim
        · exact h3
      refine ⟨insert a t', Finset.insert_subset_insert a ((Finset.filter_subset _ t).trans hts),
        ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact (hdisj.subset (Finset.filter_subset _ t)).insert fun j hj _ ↦ hdisj_a j hj
      · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, ← hunion]
        apply Subset.antisymm
        · exact union_subset_union_right _ (biUnion_subset_biUnion_left (Finset.filter_subset _ t))
        · refine union_subset subset_union_left (iUnion₂_subset fun j hj ↦ ?_)
          by_cases hja : B j ⊆ B a
          · exact hja.trans subset_union_left
          · exact (subset_biUnion_of_mem (Finset.mem_filter.2 ⟨hj, hja⟩)).trans subset_union_right

section UltrametricVitali
variable {X ι : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]

/-- In an ultrametric pseudometric space, any finite family of closed balls admits a pairwise
disjoint subfamily with the exact same union. -/
theorem exists_subset_pairwiseDisjoint_biUnion_closedBall_eq (s : Finset ι) (c : ι → X)
    (r : ι → ℝ) :
    ∃ t ⊆ s, (t : Set ι).PairwiseDisjoint (fun i ↦ closedBall (c i) (r i)) ∧
      (⋃ i ∈ t, closedBall (c i) (r i)) = ⋃ i ∈ s, closedBall (c i) (r i) :=
  exists_subset_pairwiseDisjoint_biUnion_eq_of_trichotomy _
    (fun i j ↦ closedBall_subset_trichotomy (c i) (c j) (r i) (r j)) s

/-- In an ultrametric pseudometric space, any finite family of open balls admits a pairwise
disjoint subfamily with the exact same union. -/
theorem exists_subset_pairwiseDisjoint_biUnion_ball_eq (s : Finset ι) (c : ι → X)
    (r : ι → ℝ) :
    ∃ t ⊆ s, (t : Set ι).PairwiseDisjoint (fun i ↦ ball (c i) (r i)) ∧
      (⋃ i ∈ t, ball (c i) (r i)) = ⋃ i ∈ s, ball (c i) (r i) :=
  exists_subset_pairwiseDisjoint_biUnion_eq_of_trichotomy _
    (fun i j ↦ ball_subset_trichotomy (c i) (c j) (r i) (r j)) s

/-- **Ultrametric Vitali covering theorem for closed balls**: given an arbitrary family of closed
balls of nonnegative uniformly bounded radii in an ultrametric pseudometric space and any dilation
factor $\tau > 1$, there exists a pairwise disjoint subfamily whose $\tau$-enlargements cover every
ball in the original family. -/
theorem exists_disjoint_subfamily_covering_enlargement_closedBall (t : Set ι) (c : ι → X)
    (r : ι → ℝ) (R : ℝ) (hr0 : ∀ i ∈ t, 0 ≤ r i) (hrR : ∀ i ∈ t, r i ≤ R) (τ : ℝ)
    (hτ : 1 < τ) :
    ∃ u ⊆ t, u.PairwiseDisjoint (fun i ↦ closedBall (c i) (r i)) ∧
      ∀ i ∈ t, ∃ j ∈ u, closedBall (c i) (r i) ⊆ closedBall (c j) (τ * r j) := by
  obtain ⟨u, hut, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun i ↦ closedBall (c i) (r i)) t r τ hτ hr0 R hrR
    (fun i hi ↦ ⟨c i, mem_closedBall_self (hr0 i hi)⟩)
  refine ⟨u, hut, hdisj, fun i hi ↦ ?_⟩
  obtain ⟨j, hju, ⟨z, hzi, hzj⟩, hrad⟩ := hcov i hi
  refine ⟨j, hju, fun y hy ↦ ?_⟩
  rw [mem_closedBall] at hy hzi hzj ⊢
  have h1 : dist y z ≤ r i :=
    (dist_triangle_max y (c i) z).trans (max_le hy (by rwa [dist_comm]))
  have h2 : r j ≤ τ * r j := le_mul_of_one_le_left (hr0 j (hut hju)) hτ.le
  exact (dist_triangle_max y z (c j)).trans ((max_le_max h1 hzj).trans (max_le hrad h2))

/-- Union form of `exists_disjoint_subfamily_covering_enlargement_closedBall`: the union of an
arbitrary bounded-radius family of closed balls in an ultrametric pseudometric space is contained in
the union of $\tau$-enlargements of a pairwise disjoint subfamily for any $\tau > 1$. -/
theorem exists_disjoint_subfamily_covering_union_enlargement_closedBall (t : Set ι) (c : ι → X)
    (r : ι → ℝ) (R : ℝ) (hr0 : ∀ i ∈ t, 0 ≤ r i) (hrR : ∀ i ∈ t, r i ≤ R) (τ : ℝ)
    (hτ : 1 < τ) :
    ∃ u ⊆ t, u.PairwiseDisjoint (fun i ↦ closedBall (c i) (r i)) ∧
      (⋃ i ∈ t, closedBall (c i) (r i)) ⊆ ⋃ j ∈ u, closedBall (c j) (τ * r j) := by
  obtain ⟨u, hut, hdisj, hcov⟩ :=
    exists_disjoint_subfamily_covering_enlargement_closedBall t c r R hr0 hrR τ hτ
  refine ⟨u, hut, hdisj, iUnion₂_subset fun i hi ↦ ?_⟩
  obtain ⟨j, hju, hsub⟩ := hcov i hi
  exact hsub.trans (subset_biUnion_of_mem (u := fun k ↦ closedBall (c k) (τ * r k)) hju)

/-- **Ultrametric Vitali covering theorem for open balls**: given an arbitrary family of open balls
of positive uniformly bounded radii in an ultrametric pseudometric space and any dilation factor
$\tau > 1$, there exists a pairwise disjoint subfamily whose $\tau$-enlargements cover every ball in
the original family. -/
theorem exists_disjoint_subfamily_covering_enlargement_ball (t : Set ι) (c : ι → X)
    (r : ι → ℝ) (R : ℝ) (hr0 : ∀ i ∈ t, 0 < r i) (hrR : ∀ i ∈ t, r i ≤ R) (τ : ℝ)
    (hτ : 1 < τ) :
    ∃ u ⊆ t, u.PairwiseDisjoint (fun i ↦ ball (c i) (r i)) ∧
      ∀ i ∈ t, ∃ j ∈ u, ball (c i) (r i) ⊆ ball (c j) (τ * r j) := by
  obtain ⟨u, hut, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun i ↦ ball (c i) (r i)) t r τ hτ (fun i hi ↦ (hr0 i hi).le) R hrR
    (fun i hi ↦ ⟨c i, mem_ball_self (hr0 i hi)⟩)
  refine ⟨u, hut, hdisj, fun i hi ↦ ?_⟩
  obtain ⟨j, hju, ⟨z, hzi, hzj⟩, hrad⟩ := hcov i hi
  refine ⟨j, hju, fun y hy ↦ ?_⟩
  rw [mem_ball] at hy hzi hzj ⊢
  have h1 : dist y z < r i :=
    (dist_triangle_max y (c i) z).trans_lt (max_lt hy (by rwa [dist_comm]))
  have h2 : r j < τ * r j := lt_mul_of_one_lt_left (hr0 j (hut hju)) hτ
  exact ((dist_triangle_max y z (c j)).trans_lt (max_lt_max h1 hzj)).trans_le (max_le hrad h2.le)

/-- Union form of `exists_disjoint_subfamily_covering_enlargement_ball`: the union of an arbitrary
bounded-radius family of open balls of positive radii in an ultrametric pseudometric space is
contained in the union of $\tau$-enlargements of a pairwise disjoint subfamily for $\tau > 1$. -/
theorem exists_disjoint_subfamily_covering_union_enlargement_ball (t : Set ι) (c : ι → X)
    (r : ι → ℝ) (R : ℝ) (hr0 : ∀ i ∈ t, 0 < r i) (hrR : ∀ i ∈ t, r i ≤ R) (τ : ℝ)
    (hτ : 1 < τ) :
    ∃ u ⊆ t, u.PairwiseDisjoint (fun i ↦ ball (c i) (r i)) ∧
      (⋃ i ∈ t, ball (c i) (r i)) ⊆ ⋃ j ∈ u, ball (c j) (τ * r j) := by
  obtain ⟨u, hut, hdisj, hcov⟩ :=
    exists_disjoint_subfamily_covering_enlargement_ball t c r R hr0 hrR τ hτ
  refine ⟨u, hut, hdisj, iUnion₂_subset fun i hi ↦ ?_⟩
  obtain ⟨j, hju, hsub⟩ := hcov i hi
  exact hsub.trans (subset_biUnion_of_mem (u := fun k ↦ ball (c k) (τ * r k)) hju)

end UltrametricVitali

/-! ### Almost-Everywhere Disjoint Covering, Ultrametric Vitali Family, and Differentiation -/

section UltrametricCoveringAE
variable {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Single-step half-measure extraction in an ultrametric space**: for any finite measure $\mu$ on
a second-countable ultrametric pseudometric space with open sets measurable, if every $x \in s$ has
at least one admissible positive radius in $f(x)$, then there exists a finite pairwise disjoint
collection of admissible closed balls leaving at most $\frac{1}{2}\mu(s)$ of $s$ uncovered. -/
theorem exists_finset_disjoint_closedBall_measure_diff_le (μ : Measure X) [IsFiniteMeasure μ]
    (s : Set X) (f : X → Set ℝ) (hf : ∀ x ∈ s, (f x ∩ Ioi 0).Nonempty) :
    ∃ t : Finset (X × ℝ),
      (∀ p ∈ t, p.1 ∈ s ∧ p.2 ∈ f p.1 ∧ 0 < p.2) ∧
      (t : Set (X × ℝ)).PairwiseDisjoint (fun p ↦ closedBall p.1 p.2) ∧
      μ (s \ ⋃ p ∈ t, closedBall p.1 p.2) ≤ (1 / 2 : ℝ≥0∞) * μ s := by
  classical
  by_cases hμs : μ s = 0
  · refine ⟨∅, by simp, by simp, ?_⟩
    simp only [hμs, mul_zero, nonpos_iff_eq_zero]
    exact measure_mono_null sdiff_subset hμs
  have hs_ne : s.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ hμs (by simp [h])
  let I : Set (X × ℝ) := {p | p.1 ∈ s ∧ p.2 ∈ f p.1 ∧ 0 < p.2}
  have hI_open : ∀ p ∈ I, IsOpen (closedBall p.1 p.2) := fun p hp ↦
    isOpen_closedBall p.1 hp.2.2.ne'
  obtain ⟨T, hTI, hTc, hT_union⟩ := isOpen_biUnion_countable I (fun p ↦ closedBall p.1 p.2) hI_open
  have hs_sub : s ⊆ ⋃ p ∈ T, closedBall p.1 p.2 := by
    rw [hT_union]
    intro x hx
    obtain ⟨r, hrf, hr0⟩ := hf x hx
    exact mem_biUnion (x := (x, r)) ⟨hx, hrf, hr0⟩ (mem_closedBall_self hr0.le)
  have hT_ne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hs_ne
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.1 (hs_sub hx)
    exact ⟨p, hp⟩
  obtain ⟨g, rfl⟩ := hTc.exists_eq_range hT_ne
  rw [biUnion_range] at hs_sub
  let o := toMeasurable μ s ∩ ⋃ n : ℕ, closedBall (g n).1 (g n).2
  have hs_o : s ⊆ o := subset_inter (subset_toMeasurable μ s) hs_sub
  have hμo : μ o = μ s := le_antisymm
    ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable s))
    (measure_mono hs_o)
  let A : ℕ → Set X := fun N ↦ toMeasurable μ s ∩ ⋃ k ∈ Finset.range N, closedBall (g k).1 (g k).2
  have hA_mono : Monotone A := fun m n hmn ↦
    inter_subset_inter_right _ (biUnion_subset_biUnion_left (Finset.range_mono hmn))
  have hA_union : (⋃ N : ℕ, A N) = o := by
    ext x
    simp only [A, o, mem_iUnion, mem_inter_iff, Finset.mem_range, ← inter_iUnion]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨N, k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hk⟩⟩
  have h_tendsto : Tendsto (fun N ↦ μ (A N)) atTop (𝓝 (μ s)) := by
    rw [← hμo, ← hA_union]
    exact tendsto_measure_iUnion_atTop hA_mono
  have hhalf : (1 / 2 : ℝ≥0∞) * μ s = μ s / 2 := by rw [one_div, mul_comm, div_eq_mul_inv]
  have h_lt : (1 / 2 : ℝ≥0∞) * μ s < μ s := by
    rw [hhalf]
    exact ENNReal.half_lt_self hμs (measure_ne_top μ s)
  obtain ⟨N, hN⟩ := ((tendsto_order.1 h_tendsto).1 _ h_lt).exists
  obtain ⟨u_idx, _, hu_disj, hu_union⟩ :=
    exists_subset_pairwiseDisjoint_biUnion_closedBall_eq (Finset.range N)
      (fun k ↦ (g k).1) (fun k ↦ (g k).2)
  have hgI : ∀ k, g k ∈ I := fun k ↦ hTI (mem_range_self k)
  have hinj : InjOn g u_idx := by
    intro i hi j hj hij
    refine hu_disj.eq hi hj (not_disjoint_iff.2 ⟨(g i).1, ?_, ?_⟩)
    · exact mem_closedBall_self (hgI i).2.2.le
    · dsimp only; rw [← hij]; exact mem_closedBall_self (hgI i).2.2.le
  refine ⟨u_idx.image g, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hp
    exact hgI k
  · rw [Finset.coe_image]
    exact hinj.pairwiseDisjoint_image.2 hu_disj
  · rw [Finset.set_biUnion_finset_image, hu_union]
    have hA_meas : MeasurableSet (A N) :=
      (measurableSet_toMeasurable μ s).inter
        (Finset.measurableSet_biUnion _ fun k _ ↦ isClosed_closedBall.measurableSet)
    have hdiff_sub : s \ (⋃ x ∈ Finset.range N, closedBall (g x).1 (g x).2) ⊆
        toMeasurable μ s \ A N := by
      intro x ⟨hxs, hxnot⟩
      exact ⟨subset_toMeasurable μ s hxs, fun ⟨_, hxin⟩ ↦ hxnot hxin⟩
    calc μ (s \ ⋃ x ∈ Finset.range N, closedBall (g x).1 (g x).2)
        ≤ μ (toMeasurable μ s \ A N) := measure_mono hdiff_sub
      _ = μ (toMeasurable μ s) - μ (A N) :=
          measure_sdiff inter_subset_left hA_meas.nullMeasurableSet (measure_ne_top μ _)
      _ = μ s - μ (A N) := by rw [measure_toMeasurable]
      _ ≤ (1 / 2 : ℝ≥0∞) * μ s := by
          apply tsub_le_iff_right.2
          calc μ s = μ s / 2 + μ s / 2 := (ENNReal.add_halves (μ s)).symm
            _ = (1 / 2 : ℝ≥0∞) * μ s + (1 / 2 : ℝ≥0∞) * μ s := by rw [hhalf]
            _ ≤ (1 / 2 : ℝ≥0∞) * μ s + μ (A N) := by gcongr

/-- Auxiliary finite-measure ultrametric almost-everywhere disjoint covering theorem indexed by
center-radius pairs in $X \times \mathbb{R}$. -/
theorem exists_disjoint_closedBall_covering_ae_of_finiteMeasure (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → Set ℝ) (s : Set X)
    (hf : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty) :
    ∃ t : Set (X × ℝ), t.Countable ∧ (∀ p ∈ t, p.1 ∈ s ∧ p.2 ∈ f p.1 ∧ 0 < p.2) ∧
      μ (s \ ⋃ p ∈ t, closedBall p.1 p.2) = 0 ∧
      t.PairwiseDisjoint fun p ↦ closedBall p.1 p.2 := by
  classical
  let P : Finset (X × ℝ) → Prop := fun t ↦
    ((t : Set (X × ℝ)).PairwiseDisjoint fun p ↦ closedBall p.1 p.2) ∧
      ∀ p ∈ t, p.1 ∈ s ∧ p.2 ∈ f p.1 ∧ 0 < p.2
  have hstep : ∀ t : Finset (X × ℝ), P t → ∃ u : Finset (X × ℝ), t ⊆ u ∧ P u ∧
      μ (s \ ⋃ p ∈ u, closedBall p.1 p.2) ≤
        (1 / 2 : ℝ≥0∞) * μ (s \ ⋃ p ∈ t, closedBall p.1 p.2) := by
    intro t ht
    set B := ⋃ p ∈ t, closedBall p.1 p.2 with hB
    have B_closed : IsClosed B := isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
    set s' := s \ B
    let f' : X → Set ℝ := fun x ↦ {r ∈ f x | Disjoint B (closedBall x r)}
    have hf' : ∀ x ∈ s', (f' x ∩ Ioi 0).Nonempty := by
      intro x hx
      have xs : x ∈ s := hx.1
      rcases eq_empty_or_nonempty B with hBe | hBne
      · obtain ⟨r, hrf, hr0, _⟩ := hf x xs 1 zero_lt_one
        exact ⟨r, ⟨hrf, by simp only [hBe, empty_disjoint]⟩, hr0⟩
      · have hpos : 0 < infDist x B := (B_closed.notMem_iff_infDist_pos hBne).1 hx.2
        obtain ⟨r, hrf, hr0, hrlt⟩ := hf x xs (infDist x B) hpos
        refine ⟨r, ⟨hrf, ?_⟩, hr0⟩
        rw [disjoint_comm]
        exact disjoint_closedBall_of_lt_infDist hrlt
    obtain ⟨v, hv_mem, hv_disj, hv_meas⟩ :=
      exists_finset_disjoint_closedBall_measure_diff_le μ s' f' hf'
    refine ⟨t ∪ v, Finset.subset_union_left, ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.coe_union, pairwiseDisjoint_union]
      refine ⟨ht.1, hv_disj, fun p hp q hq _ ↦ ?_⟩
      refine disjoint_of_subset_left ?_ (hv_mem q hq).2.1.2
      rw [hB, ← Finset.set_biUnion_coe]
      exact subset_biUnion_of_mem (u := fun x : X × ℝ ↦ closedBall x.1 x.2) hp
    · intro p hp
      rcases Finset.mem_union.1 hp with hpt | hpv
      · exact ht.2 p hpt
      · obtain ⟨hps', ⟨hpf, _⟩, hp0⟩ := hv_mem p hpv
        exact ⟨hps'.1, hpf, hp0⟩
    · convert hv_meas using 2
      rw [Finset.set_biUnion_union, ← sdiff_sdiff]
  choose! F hF using hstep
  let u : ℕ → Finset (X × ℝ) := fun n ↦ F^[n] ∅
  have u_succ : ∀ n : ℕ, u n.succ = F (u n) := fun n ↦ by
    simp only [u, Function.comp_apply, Function.iterate_succ']
  have Pu : ∀ n, P (u n) := by
    intro n
    induction n with
    | zero => simp [P, u]
    | succ n ih => rw [u_succ]; exact (hF (u n) ih).2.1
  refine ⟨⋃ n, (u n : Set (X × ℝ)), countable_iUnion fun n ↦ (u n).countable_toSet, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.1 hp
    exact (Pu n).2 p (Finset.mem_coe.1 hn)
  · have hA : ∀ n,
        μ (s \ ⋃ p ∈ (⋃ k, (u k : Set (X × ℝ))), closedBall p.1 p.2) ≤
          μ (s \ ⋃ p ∈ u n, closedBall p.1 p.2) := fun n ↦ by
      gcongr μ (s \ ?_)
      exact biUnion_subset_biUnion_left (subset_iUnion (fun k ↦ (u k : Set (X × ℝ))) n)
    have hB : ∀ n, μ (s \ ⋃ p ∈ u n, closedBall p.1 p.2) ≤ (1 / 2 : ℝ≥0∞) ^ n * μ s := by
      intro n
      induction n with
      | zero => simp [u]
      | succ n ih =>
        calc μ (s \ ⋃ p ∈ u n.succ, closedBall p.1 p.2)
            ≤ (1 / 2 : ℝ≥0∞) * μ (s \ ⋃ p ∈ u n, closedBall p.1 p.2) := by
                rw [u_succ]; exact (hF (u n) (Pu n)).2.2
          _ ≤ (1 / 2 : ℝ≥0∞) ^ n.succ * μ s := by grw [pow_succ', mul_assoc, ih]
    have hC : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ n * μ s) atTop (𝓝 (0 * μ s)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr (measure_ne_top μ s))
      exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    rw [zero_mul] at hC
    exact le_bot_iff.1 (le_of_tendsto_of_tendsto' tendsto_const_nhds hC fun n ↦ (hA n).trans (hB n))
  · refine (pairwiseDisjoint_iUnion ?_).2 fun n ↦ (Pu n).1
    refine (monotone_nat_of_le_succ fun n ↦ ?_).directed_le
    rw [← Nat.succ_eq_add_one, u_succ]
    exact (hF (u n) (Pu n)).1

/-- **Measurable ultrametric Vitali covering theorem**: on a second-countable ultrametric
pseudometric space with open sets measurable and an $s$-finite measure $\mu$, if every $x \in s$
admits arbitrarily small positive admissible radii in $f(x)$ bounded by $R(x) > 0$, then almost all
of $s$ is covered by a countable pairwise disjoint family of admissible closed balls centered in
$s$, with neither doubling of $\mu$ nor finite-dimensionality of $X$ required. -/
theorem exists_disjoint_closedBall_covering_ae (μ : Measure X) [SFinite μ] (f : X → Set ℝ)
    (s : Set X) (hf : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty) (R : X → ℝ)
    (hR : ∀ x ∈ s, 0 < R x) :
    ∃ (t : Set X) (r : X → ℝ), t.Countable ∧ t ⊆ s ∧
      (∀ x ∈ t, r x ∈ f x ∩ Ioo 0 (R x)) ∧ μ (s \ ⋃ x ∈ t, closedBall x (r x)) = 0 ∧
      t.PairwiseDisjoint fun x ↦ closedBall x (r x) := by
  let g : X → Set ℝ := fun x ↦ f x ∩ Ioo 0 (R x)
  have hg : ∀ x ∈ s, ∀ δ > 0, (g x ∩ Ioo 0 δ).Nonempty := fun x hx δ δpos ↦ by
    obtain ⟨r, hr⟩ := hf x hx (min δ (R x)) (lt_min δpos (hR x hx))
    exact ⟨r, ⟨hr.1, hr.2.1, hr.2.2.trans_le (min_le_right _ _)⟩,
      hr.2.1, hr.2.2.trans_le (min_le_left _ _)⟩
  obtain ⟨ν, _, hμν, -⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  obtain ⟨v, v_count, vg, νv, v_disj⟩ :=
    exists_disjoint_closedBall_covering_ae_of_finiteMeasure ν g s hg
  have hμv : μ (s \ ⋃ p ∈ v, closedBall p.1 p.2) = 0 := hμν νv
  obtain ⟨r, t, rfl⟩ : ∃ (r : X → ℝ) (t : Set X), v = graphOn r t := by
    rw [exists_eq_graphOn]
    intro p hp q hq heq
    refine v_disj.eq hp hq (not_disjoint_iff.2 ⟨p.1, ?_, ?_⟩)
    · exact mem_closedBall_self (vg p hp).2.2.le
    · rw [heq]; exact mem_closedBall_self (vg q hq).2.2.le
  have hinj : InjOn (fun x ↦ (x, r x)) t := LeftInvOn.injOn (f₁' := Prod.fst) fun _ _ ↦ rfl
  simp only [graphOn, forall_mem_image, biUnion_image, hinj.pairwiseDisjoint_image] at vg hμv v_disj
  exact ⟨t, r, countable_of_injective_of_countable_image hinj v_count,
    fun x hx ↦ (vg hx).1, fun x hx ↦ (vg hx).2.1, hμv, v_disj⟩

/-- In a second-countable ultrametric pseudometric space with open sets measurable and an $s$-finite
measure $\mu$, the closed balls of positive radius centered at each point form a canonical
`VitaliFamily μ`. -/
protected def vitaliFamily (μ : Measure X) [SFinite μ] : VitaliFamily μ where
  setsAt x := (fun r : ℝ ↦ closedBall x r) '' Ioi (0 : ℝ)
  measurableSet _ := forall_mem_image.2 fun _ _ ↦ isClosed_closedBall.measurableSet
  nonempty_interior _ := forall_mem_image.2 fun _ rpos ↦
    (nonempty_ball.2 rpos).mono ball_subset_interior_closedBall
  nontrivial x ε εpos := ⟨closedBall x ε, mem_image_of_mem _ εpos, Subset.rfl⟩
  covering := by
    intro s f fsubset ffine
    let g : X → Set ℝ := fun x ↦ {r | 0 < r ∧ closedBall x r ∈ f x}
    have hg : ∀ x ∈ s, ∀ δ > 0, (g x ∩ Ioo 0 δ).Nonempty := by
      intro x xs δ δpos
      obtain ⟨t, tf, ht⟩ := ffine x xs (δ / 2) (half_pos δpos)
      obtain ⟨r, rpos, rfl⟩ : ∃ r : ℝ, 0 < r ∧ closedBall x r = t := by
        simpa using fsubset x xs tf
      rcases le_total r (δ / 2) with H | H
      · exact ⟨r, ⟨rpos, tf⟩, rpos, H.trans_lt (half_lt_self δpos)⟩
      · have heq : closedBall x r = closedBall x (δ / 2) := Subset.antisymm ht (by gcongr)
        rw [heq] at tf
        exact ⟨δ / 2, ⟨half_pos δpos, tf⟩, half_pos δpos, half_lt_self δpos⟩
    obtain ⟨t, r, _, ts, tg, μt, tdisj⟩ :=
      exists_disjoint_closedBall_covering_ae μ g s hg (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    let F : X → X × Set X := fun x ↦ (x, closedBall x (r x))
    refine ⟨F '' t, ?_, ?_, ?_, ?_⟩
    · rintro - ⟨x, hx, rfl⟩; exact ts hx
    · rintro p ⟨x, hx, rfl⟩ q ⟨y, hy, rfl⟩ hxy
      exact tdisj hx hy (ne_of_apply_ne F hxy)
    · rintro - ⟨x, hx, rfl⟩; exact (tg x hx).1.2
    · rwa [biUnion_image]

/-- Explicit description of the sets at `x` in `IsUltrametricDist.vitaliFamily μ`: all closed balls
`closedBall x r` with `r > 0`. -/
@[simp, grind =]
theorem vitaliFamily_setsAt (μ : Measure X) [SFinite μ] (x : X) :
    (IsUltrametricDist.vitaliFamily μ).setsAt x = (fun r : ℝ ↦ closedBall x r) '' Ioi (0 : ℝ) :=
  rfl

/-- As $r \to 0^+$, concentric closed balls `closedBall x r` tend to the filter at $x$ of the
canonical ultrametric Vitali family. -/
theorem tendsto_filterAt (μ : Measure X) [SFinite μ] (x : X) :
    Tendsto (closedBall x) (𝓝[>] 0) ((IsUltrametricDist.vitaliFamily μ).filterAt x) := by
  refine (IsUltrametricDist.vitaliFamily μ).tendsto_filterAt_iff.2 ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_image_of_mem _ hr
  · intro ε εpos
    filter_upwards [Ioc_mem_nhdsGT εpos] with r hr
    exact closedBall_subset_closedBall hr.2

end UltrametricCoveringAE

section UltrametricDifferentiation
variable {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Outer-regular almost-everywhere disjoint covering approximation in an ultrametric space: for a
locally finite Borel measure $\mu$, any $\varepsilon > 0$, and fine admissible radii $f(x)$ bounded
by $R(x) > 0$ on $s$, there exists a countable pairwise disjoint family of admissible closed balls
covering $\mu$-almost all of $s$ whose measures sum to at most $\mu(s) + \varepsilon$. -/
theorem exists_countable_disjoint_closedBall_measure_le_add (μ : Measure X)
    [IsLocallyFiniteMeasure μ] (f : X → Set ℝ) (s : Set X)
    (hf : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty) (R : X → ℝ) (hR : ∀ x ∈ s, 0 < R x)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (t : Set X) (r : X → ℝ), t.Countable ∧ t ⊆ s ∧
      (∀ x ∈ t, r x ∈ f x ∩ Ioo 0 (R x)) ∧ μ (s \ ⋃ x ∈ t, closedBall x (r x)) = 0 ∧
      (t.PairwiseDisjoint fun x ↦ closedBall x (r x)) ∧
      (∑' x : t, μ (closedBall x (r x))) ≤ μ s + ε := by
  obtain ⟨U, hsU, hUo, hμU⟩ := exists_isOpen_le_add s μ hε.ne'
  let fU : X → Set ℝ := fun x ↦ {r ∈ f x | closedBall x r ⊆ U}
  have hfU : ∀ x ∈ s, ∀ δ > 0, (fU x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨d, hd0, hdU⟩ := nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds (hsU hx))
    obtain ⟨r, hrf, hr0, hrlt⟩ := hf x hx (min δ d) (lt_min hδ hd0)
    refine ⟨r, ⟨hrf, ?_⟩, hr0, hrlt.trans_le (min_le_left _ _)⟩
    exact (closedBall_subset_closedBall (hrlt.le.trans (min_le_right _ _))).trans hdU
  obtain ⟨t, r, htc, hts, htr, hμt, hdisj⟩ :=
    exists_disjoint_closedBall_covering_ae μ fU s hfU R hR
  refine ⟨t, r, htc, hts, fun x hx ↦ ⟨(htr x hx).1.1, (htr x hx).2⟩, hμt, hdisj, ?_⟩
  have : Countable t := htc.to_subtype
  calc (∑' x : t, μ (closedBall x (r x)))
      = μ (⋃ x ∈ t, closedBall x (r x)) := by
          rw [← measure_biUnion htc hdisj fun _ _ ↦ isClosed_closedBall.measurableSet]
    _ ≤ μ U := measure_mono (iUnion₂_subset fun x hx ↦ (htr x hx).1.2)
    _ ≤ μ s + ε := hμU

/-- **Ultrametric Radon–Nikodym differentiation theorem**: for locally finite Borel measures $\rho$
and $\mu$ on a second-countable ultrametric pseudometric space, the concentric closed-ball ratio
$\rho(\overline{B}(x, r)) / \mu(\overline{B}(x, r))$ converges $\mu$-almost everywhere as
$r \to 0^+$ to the Radon–Nikodym derivative $(\mathrm{d}\rho / \mathrm{d}\mu)(x)$. -/
theorem ae_tendsto_rnDeriv (ρ μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ρ] :
    ∀ᵐ x ∂μ,
      Tendsto (fun r ↦ ρ (closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 (ρ.rnDeriv μ x)) := by
  filter_upwards [(IsUltrametricDist.vitaliFamily μ).ae_tendsto_rnDeriv ρ] with x hx
  exact hx.comp (tendsto_filterAt μ x)

/-- **Ultrametric Lebesgue density theorem for measurable sets**: for a locally finite Borel measure
$\mu$ on a second-countable ultrametric pseudometric space and a measurable set $s$, the relative
closed-ball density $\mu(s \cap \overline{B}(x, r)) / \mu(\overline{B}(x, r))$ converges
$\mu$-almost everywhere to $\mathbf{1}_s(x)$ as $r \to 0^+$. -/
theorem ae_tendsto_measure_inter_div_of_measurableSet (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ,
      Tendsto (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)
        (𝓝 (s.indicator 1 x)) := by
  filter_upwards [(IsUltrametricDist.vitaliFamily μ).ae_tendsto_measure_inter_div_of_measurableSet
    hs] with x hx
  exact hx.comp (tendsto_filterAt μ x)

/-- **Ultrametric Lebesgue density theorem for null-measurable sets**: for a locally finite Borel
measure $\mu$ on a second-countable ultrametric pseudometric space and any $\mu$-null-measurable set
$s$, $\mu(s \cap \overline{B}(x, r)) / \mu(\overline{B}(x, r)) \to \mathbf{1}_s(x)$ as $r \to 0^+$
for $\mu$-almost every $x$. -/
theorem ae_tendsto_measure_inter_div (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {s : Set X} (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ,
      Tendsto (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)
        (𝓝 (s.indicator 1 x)) := by
  have hmeas : ∀ x r, μ (s ∩ closedBall x r) = μ (toMeasurable μ s ∩ closedBall x r) :=
    fun x r ↦ measure_congr (hs.toMeasurable_ae_eq.symm.inter EventuallyEqSet.rfl)
  filter_upwards [ae_tendsto_measure_inter_div_of_measurableSet μ (measurableSet_toMeasurable μ s),
    indicator_ae_eq_of_ae_eq_set (f := (1 : X → ℝ≥0∞)) hs.toMeasurable_ae_eq] with x hx hxs
  simpa only [hmeas, hxs] using hx

/-- Every $\mu$-null-measurable subset $s$ of a second-countable ultrametric pseudometric space with
locally finite Borel measure $\mu$ agrees $\mu$-almost everywhere with its set of closed-ball
density-$1$ points. -/
theorem ae_eq_setOf_tendsto_measure_inter_div (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {s : Set X} (hs : NullMeasurableSet s μ) :
    s =ᵐ[μ] {x | Tendsto (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)} := by
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [ae_tendsto_measure_inter_div μ hs] with x hx
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs, Pi.one_apply] at hx
    exact iff_of_true hxs hx
  · simp only [indicator_of_notMem hxs] at hx
    exact iff_of_false hxs fun h ↦ zero_ne_one (tendsto_nhds_unique hx h)

/-- Restricted density-one form on arbitrary subsets: for any set $s$ in a second-countable
ultrametric pseudometric space with locally finite Borel measure $\mu$, almost every $x \in s$ has
outer density $1$ along concentric closed balls. -/
theorem ae_restrict_tendsto_measure_inter_div (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (s : Set X) :
    ∀ᵐ x ∂μ.restrict s,
      Tendsto (fun r ↦ μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [(IsUltrametricDist.vitaliFamily μ).ae_tendsto_measure_inter_div s] with x hx
  exact hx.comp (tendsto_filterAt μ x)

/-- **Ultrametric Lebesgue differentiation theorem (mean oscillation form)**: for a locally
integrable normed-group-valued map $f : X \to E$ with respect to a locally finite Borel measure
$\mu$ on a second-countable ultrametric pseudometric space, the concentric closed-ball average of
$\|f(y) - f(x)\|$ tends to $0$ as $r \to 0^+$ for $\mu$-almost every $x$. -/
theorem ae_tendsto_average_closedBall_norm_sub {E : Type*} [NormedAddCommGroup E]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {f : X → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in closedBall x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(IsUltrametricDist.vitaliFamily μ).ae_tendsto_average_norm_sub hf] with x hx
  exact hx.comp (tendsto_filterAt μ x)

/-- **Ultrametric Lebesgue differentiation theorem (Bochner average form)**: for a locally
integrable Banach-space-valued map $f : X \to E$ with respect to a locally finite Borel measure
$\mu$ on a second-countable ultrametric pseudometric space, the concentric closed-ball Bochner
averages $\mu(\overline{B}(x, r))^{-1} \int_{\overline{B}(x, r)} f\,\mathrm{d}\mu$ converge to
$f(x)$ as $r \to 0^+$ for $\mu$-almost every $x$. -/
theorem ae_tendsto_average_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) [IsLocallyFiniteMeasure μ] {f : X → E}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [(IsUltrametricDist.vitaliFamily μ).ae_tendsto_average hf] with x hx
  exact hx.comp (tendsto_filterAt μ x)

end UltrametricDifferentiation

end IsUltrametricDist

/-! ### Quantitative Besicovitch Satellite Multiplicity and Hilbert Space Obstruction -/

/-- Quantitative Besicovitch covering property with satellite multiplicity bound $N$: there exists a
scale threshold $\tau > 1$ for which the metric space $\alpha$ admits no $(N + 1)$-point
$\tau$-satellite configuration `Besicovitch.SatelliteConfig α N τ`. -/
class HasBesicovitchCoveringWith (α : Type*) [MetricSpace α] (N : ℕ) : Prop where
  /-- Absence of $(N + 1)$-point $\tau$-satellite configurations for some $\tau > 1$. -/
  no_satelliteConfig : ∃ τ : ℝ, 1 < τ ∧ IsEmpty (Besicovitch.SatelliteConfig α N τ)

/-- Equivalence characterization of `HasBesicovitchCoveringWith α N`. -/
@[simp, grind =]
theorem hasBesicovitchCoveringWith_iff {α : Type*} [MetricSpace α] {N : ℕ} :
    HasBesicovitchCoveringWith α N ↔
      ∃ τ : ℝ, 1 < τ ∧ IsEmpty (Besicovitch.SatelliteConfig α N τ) :=
  ⟨fun h ↦ h.no_satelliteConfig, fun h ↦ ⟨h⟩⟩

/-- Any quantitative bound `HasBesicovitchCoveringWith α N` implies Mathlib's existential
`HasBesicovitchCovering α`. -/
theorem HasBesicovitchCoveringWith.hasBesicovitchCovering {α : Type*} [MetricSpace α] {N : ℕ}
    (h : HasBesicovitchCoveringWith α N) : HasBesicovitchCovering α :=
  ⟨⟨N, h.no_satelliteConfig⟩⟩

/-- `HasBesicovitchCovering α` holds if and only if `HasBesicovitchCoveringWith α N` holds for some
natural number $N$. -/
theorem hasBesicovitchCovering_iff_exists {α : Type*} [MetricSpace α] :
    HasBesicovitchCovering α ↔ ∃ N : ℕ, HasBesicovitchCoveringWith α N :=
  ⟨fun ⟨⟨N, h⟩⟩ ↦ ⟨N, ⟨h⟩⟩, fun ⟨_, h⟩ ↦ h.hasBesicovitchCovering⟩

/-- No nonempty metric space satisfies `HasBesicovitchCoveringWith α 0`, since every point forms a
trivial $1$-point satellite configuration. -/
theorem not_hasBesicovitchCoveringWith_zero {α : Type*} [MetricSpace α] [Nonempty α] :
    ¬ HasBesicovitchCoveringWith α 0 := by
  intro ⟨τ, _, hEmpty⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  let _ : Inhabited α := ⟨x⟩
  exact hEmpty.false default

namespace Besicovitch

/-- Restricting an $(M + 1)$-point $\tau$-satellite configuration to its first $N$ satellites and
its terminal base ball produces an $(N + 1)$-point $\tau$-satellite configuration whenever
$N \le M$. -/
def SatelliteConfig.restrict {α : Type*} [MetricSpace α] {N M : ℕ} {τ : ℝ}
    (hNM : N ≤ M) (a : SatelliteConfig α M τ) : SatelliteConfig α N τ where
  c i := a.c (if i < last N then Fin.castLE (Nat.succ_le_succ hNM) i else last M)
  r i := a.r (if i < last N then Fin.castLE (Nat.succ_le_succ hNM) i else last M)
  rpos i := a.rpos _
  h i j hij := by
    let f : Fin N.succ → Fin M.succ := fun k ↦
      if k < last N then Fin.castLE (Nat.succ_le_succ hNM) k else last M
    have hf : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      by_cases hx : x < last N <;> by_cases hy : y < last N
      · rw [ite_eq_left_iff.2 (fun h ↦ (h hx).elim),
          ite_eq_left_iff.2 (fun h ↦ (h hy).elim)] at hxy
        exact Fin.castLE_injective _ hxy
      · rw [ite_eq_left_iff.2 (fun h ↦ (h hx).elim),
          ite_eq_right_iff.2 (fun h ↦ (hy h).elim)] at hxy
        have h1 : (Fin.castLE (Nat.succ_le_succ hNM) x : ℕ) = M := congr_arg Fin.val hxy
        rw [Fin.val_castLE] at h1
        have hx' : (x : ℕ) < N := hx
        omega
      · rw [ite_eq_right_iff.2 (fun h ↦ (hx h).elim),
          ite_eq_left_iff.2 (fun h ↦ (h hy).elim)] at hxy
        have h1 : M = (Fin.castLE (Nat.succ_le_succ hNM) y : ℕ) := congr_arg Fin.val hxy
        rw [Fin.val_castLE] at h1
        have hy' : (y : ℕ) < N := hy
        omega
      · exact (top_le_iff.1 (not_lt.1 hx)).trans (top_le_iff.1 (not_lt.1 hy)).symm
    exact a.h (hf.ne hij)
  hlast i hi := by
    have hlt : Fin.castLE (Nat.succ_le_succ hNM) i < last M := by
      rw [Fin.lt_def, Fin.val_castLE, val_last]
      exact lt_of_lt_of_le hi hNM
    simpa [hi, lt_irrefl] using a.hlast (Fin.castLE (Nat.succ_le_succ hNM) i) hlt
  inter i hi := by
    have hlt : Fin.castLE (Nat.succ_le_succ hNM) i < last M := by
      rw [Fin.lt_def, Fin.val_castLE, val_last]
      exact lt_of_lt_of_le hi hNM
    simpa [hi, lt_irrefl] using a.inter (Fin.castLE (Nat.succ_le_succ hNM) i) hlt

/-- Definitional unfolding of `Besicovitch.SatelliteConfig.restrict`. -/
theorem SatelliteConfig.restrict_def {α : Type*} [MetricSpace α] {N M : ℕ} {τ : ℝ}
    (hNM : N ≤ M) (a : SatelliteConfig α M τ) :
    a.restrict hNM =
      { c := fun i ↦ a.c (if i < last N then Fin.castLE (Nat.succ_le_succ hNM) i else last M)
        r := fun i ↦ a.r (if i < last N then Fin.castLE (Nat.succ_le_succ hNM) i else last M)
        rpos := a.restrict hNM |>.rpos
        h := a.restrict hNM |>.h
        hlast := a.restrict hNM |>.hlast
        inter := a.restrict hNM |>.inter } :=
  rfl

/-- Center formula for the restricted satellite configuration `a.restrict hNM`. -/
@[simp, grind =]
theorem SatelliteConfig.restrict_c {α : Type*} [MetricSpace α] {N M : ℕ} {τ : ℝ}
    (hNM : N ≤ M) (a : SatelliteConfig α M τ) (i : Fin N.succ) :
    (a.restrict hNM).c i =
      a.c (if i < last N then Fin.castLE (Nat.succ_le_succ hNM) i else last M) :=
  rfl

/-- Radius formula for the restricted satellite configuration `a.restrict hNM`. -/
@[simp, grind =]
theorem SatelliteConfig.restrict_r {α : Type*} [MetricSpace α] {N M : ℕ} {τ : ℝ}
    (hNM : N ≤ M) (a : SatelliteConfig α M τ) (i : Fin N.succ) :
    (a.restrict hNM).r i =
      a.r (if i < last N then Fin.castLE (Nat.succ_le_succ hNM) i else last M) :=
  rfl

end Besicovitch

/-- Monotonicity of `HasBesicovitchCoveringWith` in the satellite multiplicity bound $N$. -/
theorem HasBesicovitchCoveringWith.mono {α : Type*} [MetricSpace α] {N M : ℕ}
    (h : HasBesicovitchCoveringWith α N) (hNM : N ≤ M) : HasBesicovitchCoveringWith α M := by
  obtain ⟨τ, hτ, hEmpty⟩ := h.no_satelliteConfig
  exact ⟨⟨τ, hτ, ⟨fun a ↦ hEmpty.false (a.restrict hNM)⟩⟩⟩

/-- Isometric embeddings pull back quantitative Besicovitch multiplicity bounds without loss. -/
theorem Isometry.hasBesicovitchCoveringWith {α β : Type*} [MetricSpace α] [MetricSpace β]
    {N : ℕ} [hβ : HasBesicovitchCoveringWith β N] {f : α → β} (hf : Isometry f) :
    HasBesicovitchCoveringWith α N := by
  obtain ⟨τ, hτ, hEmpty⟩ := hβ.no_satelliteConfig
  refine ⟨⟨τ, hτ, ⟨fun a ↦ hEmpty.false ?_⟩⟩⟩
  exact
    { c := f ∘ a.c
      r := a.r
      rpos := a.rpos
      h := fun i j hij ↦ by simpa only [Function.comp_apply, hf.dist_eq] using a.h hij
      hlast := fun i hi ↦ by simpa only [Function.comp_apply, hf.dist_eq] using a.hlast i hi
      inter := fun i hi ↦ by simpa only [Function.comp_apply, hf.dist_eq] using a.inter i hi }

namespace Subtype

/-- Any metric subspace of a space satisfying `HasBesicovitchCoveringWith α N` inherits the same
quantitative satellite bound $N$. -/
instance hasBesicovitchCoveringWith {α : Type*} [MetricSpace α] {N : ℕ}
    [HasBesicovitchCoveringWith α N] (p : α → Prop) :
    HasBesicovitchCoveringWith (Subtype p) N :=
  isometry_subtypeVal.hasBesicovitchCoveringWith

end Subtype

/-- Quantitative Besicovitch satellite multiplicity bounds are invariant under isometric
equivalence. -/
theorem Isometric.hasBesicovitchCoveringWith_iff {α β : Type*} [MetricSpace α] [MetricSpace β]
    (e : α ≃ᵢ β) {N : ℕ} :
    HasBesicovitchCoveringWith α N ↔ HasBesicovitchCoveringWith β N :=
  ⟨fun h ↦ @Isometry.hasBesicovitchCoveringWith β α _ _ N h _ e.symm.isometry,
    fun h ↦ @Isometry.hasBesicovitchCoveringWith α β _ _ N h _ e.isometry⟩

namespace NormedSpace

/-- Every finite-dimensional real normed space $E$ satisfies `HasBesicovitchCoveringWith` with
satellite bound `Besicovitch.multiplicity E` (the maximal cardinality of a $1$-separated subset of
the closed ball of radius $2$). -/
theorem hasBesicovitchCoveringWith_multiplicity (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasBesicovitchCoveringWith E (Besicovitch.multiplicity E) :=
  ⟨⟨Besicovitch.goodτ E, Besicovitch.one_lt_goodτ E,
    Besicovitch.isEmpty_satelliteConfig_multiplicity E⟩⟩

/-- Every finite-dimensional real normed space $E$ satisfies `HasBesicovitchCoveringWith` with
explicit exponential dimension bound $5^{\dim_{\mathbb{R}} E}$. -/
theorem hasBesicovitchCoveringWith_five_pow_finrank (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasBesicovitchCoveringWith E (5 ^ Module.finrank ℝ E) :=
  (hasBesicovitchCoveringWith_multiplicity E).mono Besicovitch.multiplicity_le

end NormedSpace

namespace Besicovitch

private lemma lp_single_sub_single_dist_ge_one (i j : ℕ) (hij : i ≠ j) :
    1 ≤ dist (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1) (lp.single 2 j 1) := by
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 i 1
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 j 1
  change 1 ≤ dist x y
  rw [dist_eq_norm]
  refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num) (x - y) i)
  have hev : (x - y) i = (1 : ℝ) - 0 := by
    change @Pi.single ℕ (fun _ ↦ ℝ) _ _ i 1 i - @Pi.single ℕ (fun _ ↦ ℝ) _ _ j 1 i = 1 - 0
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij]
  rw [hev, sub_zero, norm_one]

private lemma lp_single_dist_zero_eq_one (i : ℕ) :
    dist (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1) 0 = 1 := by
  rw [dist_zero_right, lp.norm_single (by norm_num), norm_one]

/-- Explicit $(N + 1)$-point unit-radius $\tau$-satellite configuration in the infinite-dimensional
real Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ for any $N \in \mathbb{N}$ and
$\tau \ge 1$, placing $N$ standard basis vectors around the origin. -/
noncomputable def lpTwoSatelliteConfig (N : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) :
    SatelliteConfig (lp (fun _ : ℕ ↦ ℝ) 2) N τ where
  c i := if i < last N then lp.single 2 (i : ℕ) (1 : ℝ) else 0
  r _ := 1
  rpos _ := zero_lt_one
  h i j hij := by
    left
    refine ⟨?_, by linarith⟩
    by_cases hi : i < last N <;> by_cases hj : j < last N
    · simp only [hi, hj, ↓reduceIte]
      exact lp_single_sub_single_dist_ge_one i j fun h ↦ hij (Fin.ext h)
    · simp only [hi, hj, ↓reduceIte, (lp_single_dist_zero_eq_one i).ge]
    · simp only [hi, hj, ↓reduceIte]
      rw [dist_comm, lp_single_dist_zero_eq_one j]
    · exact (hij ((top_le_iff.1 (not_lt.1 hi)).trans (top_le_iff.1 (not_lt.1 hj)).symm)).elim
  hlast i hi := by
    simp only [hi, ↓reduceIte, lt_irrefl, lp_single_dist_zero_eq_one]
    exact ⟨le_rfl, by linarith⟩
  inter i hi := by
    simp only [hi, ↓reduceIte, lt_irrefl, lp_single_dist_zero_eq_one]
    norm_num

/-- Definitional unfolding of `Besicovitch.lpTwoSatelliteConfig`. -/
theorem lpTwoSatelliteConfig_def (N : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) :
    lpTwoSatelliteConfig N τ hτ =
      { c := fun i ↦ if i < last N then lp.single 2 (i : ℕ) (1 : ℝ) else 0
        r := fun _ ↦ 1
        rpos := (lpTwoSatelliteConfig N τ hτ).rpos
        h := (lpTwoSatelliteConfig N τ hτ).h
        hlast := (lpTwoSatelliteConfig N τ hτ).hlast
        inter := (lpTwoSatelliteConfig N τ hτ).inter } :=
  rfl

/-- Center formula for `Besicovitch.lpTwoSatelliteConfig`: the $i$-th standard basis vector for
$i < N$, and $0$ at the terminal index $N$. -/
@[simp, grind =]
theorem lpTwoSatelliteConfig_c (N : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) (i : Fin N.succ) :
    (lpTwoSatelliteConfig N τ hτ).c i =
      if i < last N then lp.single 2 (i : ℕ) (1 : ℝ) else 0 :=
  rfl

/-- Every ball in `Besicovitch.lpTwoSatelliteConfig` has unit radius $1$. -/
@[simp, grind =]
theorem lpTwoSatelliteConfig_r (N : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) (i : Fin N.succ) :
    (lpTwoSatelliteConfig N τ hτ).r i = 1 :=
  rfl

/-- The separable infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ fails
`HasBesicovitchCoveringWith` for every finite multiplicity bound $N \in \mathbb{N}$. -/
theorem not_hasBesicovitchCoveringWith_lp_two (N : ℕ) :
    ¬ HasBesicovitchCoveringWith (lp (fun _ : ℕ ↦ ℝ) 2) N := by
  rintro ⟨τ, hτ, hEmpty⟩
  exact hEmpty.false (lpTwoSatelliteConfig N τ hτ.le)

/-- The separable infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ does not
satisfy the Besicovitch covering property `HasBesicovitchCovering`. -/
theorem not_hasBesicovitchCovering_lp_two :
    ¬ HasBesicovitchCovering (lp (fun _ : ℕ ↦ ℝ) 2) := by
  rw [hasBesicovitchCovering_iff_exists]
  rintro ⟨N, hN⟩
  exact not_hasBesicovitchCoveringWith_lp_two N hN

/-- Domain-authentic nontrivial positive witness for `HasBesicovitchCoveringWith`: the real line
$\mathbb{R}$ satisfies `HasBesicovitchCoveringWith ℝ 5`. -/
theorem exists_nontrivial_hasBesicovitchCoveringWith :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : Nontrivial E),
      HasBesicovitchCoveringWith E 5 := by
  refine ⟨ℝ, inferInstance, inferInstance, ?_⟩
  simpa only [Module.finrank_self, pow_one] using
    NormedSpace.hasBesicovitchCoveringWith_five_pow_finrank ℝ

/-- Domain-authentic nontrivial negative witness for `HasBesicovitchCoveringWith`: the Hilbert
sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ is nontrivial and fails
`HasBesicovitchCoveringWith` at every $N \in \mathbb{N}$. -/
theorem exists_nontrivial_not_hasBesicovitchCoveringWith :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : Nontrivial E),
      ∀ N : ℕ, ¬ HasBesicovitchCoveringWith E N := by
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := by
    refine ⟨⟨0, lp.single 2 0 (1 : ℝ), fun h ↦ ?_⟩⟩
    have h0 : ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖ = ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1‖ :=
      congr_arg norm h
    rw [norm_zero, lp.norm_single (by norm_num), norm_one] at h0
    norm_num at h0
  exact ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, hnt, not_hasBesicovitchCoveringWith_lp_two⟩

end Besicovitch
