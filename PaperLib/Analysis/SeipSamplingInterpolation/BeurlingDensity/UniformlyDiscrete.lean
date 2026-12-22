module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.MetricSeparated

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniformly Discrete Sets and Planar Bounded Disk Counts

Uniformly discrete subsets of pseudo-metric spaces, planar half-ball area bounds, planar sets with
bounded closed-disk counts, and the greedy graph-coloring characterization of finite unions of
uniformly discrete sets in `ℂ`.

## Main declarations

- `Metric.IsUniformlyDiscreteWith`, `Metric.IsUniformlyDiscrete`: `δ`-separation, equivalence with
  `Metric.IsSeparated`, planar half-ball area bounds, and non-vacuity witnesses.
- `Complex.HasBoundedDiskCounts`, `Complex.exists_disjoint_iUnion_of_ncard_closedBall_le`,
  `Complex.ncard_iUnion_inter_closedBall_le`, `Complex.finite_union_uniformlyDiscrete_tfae`:
  uniform closed-disk bounds, greedy `K`-coloring into disjoint `r`-separated sets, finite-union
  closed-disk cardinality bounds, `List.TFAE` characterization, and positive/negative witnesses.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped NNReal ENNReal

private lemma infinite_inv_natSucc_inter_closedBall :
    ({z : ℂ | ∃ n : ℕ, z = (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)} ∩ closedBall (0 : ℂ) 1).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ))
    (fun m n hmn ↦ ?_) (fun n ↦ ⟨⟨n, rfl⟩, ?_⟩)
  · exact_mod_cast add_right_cancel
      (inv_injective (Complex.ofReal_injective hmn) : (m : ℝ) + 1 = n + 1)
  · rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

namespace Metric

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- `δ`-uniform discreteness: `0 < δ` and `δ ≤ dist x y` for all distinct `x, y ∈ s`. -/
def IsUniformlyDiscreteWith (δ : ℝ) (s : Set X) : Prop :=
  0 < δ ∧ s.Pairwise fun x y ↦ δ ≤ dist x y

/-- Definitional equation for `Metric.IsUniformlyDiscreteWith`. -/
lemma isUniformlyDiscreteWith_def (δ : ℝ) (s : Set X) :
    IsUniformlyDiscreteWith δ s = (0 < δ ∧ s.Pairwise fun x y ↦ δ ≤ dist x y) := rfl

/-- Characterization of `Metric.IsUniformlyDiscreteWith`. -/
@[simp, grind =] lemma isUniformlyDiscreteWith_iff {δ : ℝ} {s : Set X} :
    IsUniformlyDiscreteWith δ s ↔ 0 < δ ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ dist x y := Iff.rfl

/-- Uniform discreteness: `s` is `δ`-separated for some `δ > 0`. -/
def IsUniformlyDiscrete (s : Set X) : Prop := ∃ δ : ℝ, IsUniformlyDiscreteWith δ s

/-- Definitional equation for `Metric.IsUniformlyDiscrete`. -/
lemma isUniformlyDiscrete_def (s : Set X) :
    IsUniformlyDiscrete s = ∃ δ : ℝ, IsUniformlyDiscreteWith δ s := rfl

/-- Characterization of `Metric.IsUniformlyDiscrete`. -/
@[simp, grind =] lemma isUniformlyDiscrete_iff {s : Set X} :
    IsUniformlyDiscrete s ↔ ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ dist x y := by
  simp only [IsUniformlyDiscrete, isUniformlyDiscreteWith_iff]

/-- Positivity of the separation constant `δ` in `IsUniformlyDiscreteWith δ s`. -/
lemma IsUniformlyDiscreteWith.pos {δ : ℝ} {s : Set X} (hs : IsUniformlyDiscreteWith δ s) :
    0 < δ := hs.1

/-- Pairwise separation `δ ≤ dist x y` for `IsUniformlyDiscreteWith δ s`. -/
lemma IsUniformlyDiscreteWith.pairwise_le_dist {δ : ℝ} {s : Set X}
    (hs : IsUniformlyDiscreteWith δ s) : s.Pairwise fun x y ↦ δ ≤ dist x y := hs.2

/-- Distinct points of a `δ`-uniformly discrete set are at distance at least `δ`. -/
lemma IsUniformlyDiscreteWith.le_dist {δ : ℝ} {s : Set X} (hs : IsUniformlyDiscreteWith δ s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : δ ≤ dist x y := hs.2 hx hy hxy

/-- Any `δ`-uniformly discrete set is uniformly discrete. -/
lemma IsUniformlyDiscreteWith.isUniformlyDiscrete {δ : ℝ} {s : Set X}
    (hs : IsUniformlyDiscreteWith δ s) : IsUniformlyDiscrete s := ⟨δ, hs⟩

/-- Antitonicity of `IsUniformlyDiscreteWith` in the separation radius `δ > 0`. -/
lemma IsUniformlyDiscreteWith.anti_scale {δ₁ δ₂ : ℝ} {s : Set X} (hδ₁ : 0 < δ₁) (h : δ₁ ≤ δ₂)
    (hs : IsUniformlyDiscreteWith δ₂ s) : IsUniformlyDiscreteWith δ₁ s :=
  ⟨hδ₁, fun _ hx _ hy hxy ↦ h.trans (hs.2 hx hy hxy)⟩

/-- Every subset of a `δ`-uniformly discrete set is `δ`-uniformly discrete. -/
lemma IsUniformlyDiscreteWith.subset {δ : ℝ} {s t : Set X} (hst : s ⊆ t)
    (ht : IsUniformlyDiscreteWith δ t) : IsUniformlyDiscreteWith δ s := ⟨ht.1, ht.2.mono hst⟩

/-- Every subset of a uniformly discrete set is uniformly discrete. -/
lemma IsUniformlyDiscrete.subset {s t : Set X} (hst : s ⊆ t) (ht : IsUniformlyDiscrete t) :
    IsUniformlyDiscrete s := let ⟨δ, hδ⟩ := ht; ⟨δ, hδ.subset hst⟩

/-- The empty set is uniformly discrete. -/
lemma isUniformlyDiscrete_empty : IsUniformlyDiscrete (∅ : Set X) :=
  ⟨1, zero_lt_one, pairwise_empty _⟩

/-- Every singleton set is uniformly discrete. -/
lemma isUniformlyDiscrete_singleton (x : X) : IsUniformlyDiscrete ({x} : Set X) :=
  ⟨1, zero_lt_one, pairwise_singleton x _⟩

/-- Any subsingleton is `δ`-uniformly discrete for every `δ > 0`. -/
lemma IsUniformlyDiscreteWith.of_subsingleton {δ : ℝ} (hδ : 0 < δ) {s : Set X}
    (hs : s.Subsingleton) : IsUniformlyDiscreteWith δ s := ⟨hδ, hs.pairwise _⟩

/-- Every subsingleton set is uniformly discrete. -/
lemma IsUniformlyDiscrete.of_subsingleton {s : Set X} (hs : s.Subsingleton) :
    IsUniformlyDiscrete s := ⟨1, IsUniformlyDiscreteWith.of_subsingleton zero_lt_one hs⟩

/-- If `IsUniformlyDiscreteWith δ s`, then `Metric.IsSeparated ε s` holds whenever `(ε : ℝ) < δ`. -/
lemma IsUniformlyDiscreteWith.isSeparated_of_lt {δ : ℝ} {s : Set X}
    (hs : IsUniformlyDiscreteWith δ s) {ε : ℝ≥0} (hε : (ε : ℝ) < δ) : IsSeparated ε s := by
  intro x hx y hy hxy
  rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist]
  exact hε.trans_le (hs.2 hx hy hxy)

/-- Any `ε`-separated subset with `0 < ε` is uniformly discrete with constant `(ε : ℝ)`. -/
lemma IsSeparated.isUniformlyDiscreteWith {ε : ℝ≥0} {s : Set X} (hε : 0 < ε)
    (hs : IsSeparated ε s) : IsUniformlyDiscreteWith (ε : ℝ) s := by
  refine ⟨NNReal.coe_pos.mpr hε, fun x hx y hy hxy ↦ ?_⟩
  have hlt : (ε : ℝ≥0∞) < edist x y := hs hx hy hxy
  rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist] at hlt
  exact hlt.le

/-- Equivalence between `Metric.IsUniformlyDiscrete` and positive `Metric.IsSeparated`. -/
theorem isUniformlyDiscrete_iff_exists_isSeparated {s : Set X} :
    IsUniformlyDiscrete s ↔ ∃ ε : ℝ≥0, 0 < ε ∧ IsSeparated ε s := by
  refine ⟨fun ⟨δ, hδ⟩ ↦ ⟨Real.toNNReal (δ / 2), Real.toNNReal_pos.mpr (half_pos hδ.1), ?_⟩,
    fun ⟨ε, hε, hs⟩ ↦ (hs.isUniformlyDiscreteWith hε).isUniformlyDiscrete⟩
  exact hδ.isSeparated_of_lt (by rw [Real.coe_toNNReal _ (half_pos hδ.1).le]; linarith [hδ.1])

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- Every finite subset of a metric space is uniformly discrete. -/
theorem _root_.Set.Finite.isUniformlyDiscrete {s : Set X} (hs : s.Finite) :
    IsUniformlyDiscrete s := by
  classical
  by_cases hsub : s.Subsingleton
  · exact IsUniformlyDiscrete.of_subsingleton hsub
  have hdiag : s.offDiag.Finite := hs.offDiag
  let D : Finset ℝ := hdiag.toFinset.image fun p ↦ dist p.1 p.2
  obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.mp hsub
  have hD : D.Nonempty := ⟨dist x y, Finset.mem_image.mpr
    ⟨(x, y), hdiag.mem_toFinset.mpr (mem_offDiag.mpr ⟨hx, hy, hxy⟩), rfl⟩⟩
  refine ⟨D.min' hD, ?_, fun u hu v hv huv ↦ Finset.min'_le D (dist u v) (Finset.mem_image.mpr
    ⟨(u, v), hdiag.mem_toFinset.mpr (mem_offDiag.mpr ⟨hu, hv, huv⟩), rfl⟩)⟩
  obtain ⟨p, hp, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
  exact hmin ▸ dist_pos.mpr (mem_offDiag.mp (hdiag.mem_toFinset.mp hp)).2.2

end MetricSpace

section PlanarHalfBall

private lemma finset_card_mul_half_sq_le {δ R : ℝ} {s : Set ℂ}
    (hs : IsUniformlyDiscreteWith δ s) (z : ℂ) (hR : 0 ≤ R) (F : Finset ℂ)
    (hF : (F : Set ℂ) ⊆ s ∩ closedBall z R) :
    (F.card : ℝ) * (δ / 2) ^ 2 ≤ (R + δ / 2) ^ 2 := by
  have hδ : 0 < δ := hs.1
  have hdisj : (F : Set ℂ).PairwiseDisjoint fun x ↦ ball x (δ / 2) := fun x hx y hy hxy ↦
    ball_disjoint_ball (by linarith [hs.2 (hF hx).1 (hF hy).1 hxy])
  have hsub : (⋃ x ∈ F, ball x (δ / 2)) ⊆ ball z (R + δ / 2) := fun w hw ↦ by
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.mp hw
    exact mem_ball.mpr ((dist_triangle w x z).trans_lt
      (by linarith [mem_ball.mp hwx, mem_closedBall.mp (hF hx).2]))
  have hvol : (∑ x ∈ F, volume (ball x (δ / 2))).toReal ≤
      (volume (ball z (R + δ / 2))).toReal := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ball_lt_top.ne)] at hvol
  simp only [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ R + δ / 2),
    ENNReal.coe_toReal, NNReal.coe_real_pi, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol
  exact le_of_mul_le_mul_right hvol Real.pi_pos

/-- Every closed disk in `ℂ` meets a `δ`-uniformly discrete set in finitely many points. -/
theorem IsUniformlyDiscreteWith.finite_inter_closedBall {δ : ℝ} {s : Set ℂ}
    (hs : IsUniformlyDiscreteWith δ s) (z : ℂ) (R : ℝ) : (s ∩ closedBall z R).Finite := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [closedBall_eq_empty.mpr hR]
  · by_contra hinf
    have hδ : 0 < δ := hs.1
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * R / δ + 1) ^ 2)
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hle : (F.card : ℝ) ≤ (2 * R / δ + 1) ^ 2 :=
      ((le_div_iff₀ (by positivity : 0 < (δ / 2) ^ 2)).mpr
        (finset_card_mul_half_sq_le hs z hR F hFsub)).trans_eq (by field_simp [hδ.ne'])
    exact (hFcard ▸ hle).not_gt hN

/-- Every open disk in `ℂ` meets a `δ`-uniformly discrete set in finitely many points. -/
theorem IsUniformlyDiscreteWith.finite_inter_ball {δ : ℝ} {s : Set ℂ}
    (hs : IsUniformlyDiscreteWith δ s) (z : ℂ) (R : ℝ) : (s ∩ ball z R).Finite :=
  (hs.finite_inter_closedBall z R).subset (inter_subset_inter_right _ ball_subset_closedBall)

/-- Planar half-ball area bound on closed disks: `#(s ∩ closedBall z R) * (δ/2)^2 ≤ (R + δ/2)^2`. -/
theorem IsUniformlyDiscreteWith.ncard_inter_closedBall_mul_le {δ R : ℝ} {s : Set ℂ}
    (hs : IsUniformlyDiscreteWith δ s) (z : ℂ) (hR : 0 ≤ R) :
    (Set.ncard (s ∩ closedBall z R) : ℝ) * (δ / 2) ^ 2 ≤ (R + δ / 2) ^ 2 := by
  have hfin := hs.finite_inter_closedBall z R
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact finset_card_mul_half_sq_le hs z hR hfin.toFinset (by simp)

/-- Normalized closed-disk cardinality bound: `#(s ∩ closedBall z R) ≤ (2 R / δ + 1)^2`. -/
theorem IsUniformlyDiscreteWith.ncard_inter_closedBall_le {δ R : ℝ} {s : Set ℂ}
    (hs : IsUniformlyDiscreteWith δ s) (z : ℂ) (hR : 0 ≤ R) :
    (Set.ncard (s ∩ closedBall z R) : ℝ) ≤ (2 * R / δ + 1) ^ 2 :=
  ((le_div_iff₀ (by have := hs.1; positivity : 0 < (δ / 2) ^ 2)).mpr
    (hs.ncard_inter_closedBall_mul_le z hR)).trans_eq (by field_simp [hs.1.ne'])

/-- Planar half-ball area bound on open disks: `#(s ∩ ball z R) * (δ/2)^2 ≤ (R + δ/2)^2`. -/
theorem IsUniformlyDiscreteWith.ncard_inter_ball_mul_le {δ R : ℝ} {s : Set ℂ}
    (hs : IsUniformlyDiscreteWith δ s) (z : ℂ) (hR : 0 ≤ R) :
    (Set.ncard (s ∩ ball z R) : ℝ) * (δ / 2) ^ 2 ≤ (R + δ / 2) ^ 2 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    (inter_subset_inter_right _ ball_subset_closedBall) (hs.finite_inter_closedBall z R)))
    (sq_nonneg _)).trans (hs.ncard_inter_closedBall_mul_le z hR)

/-- Normalized open-disk cardinality bound: `#(s ∩ ball z R) ≤ (2 R / δ + 1)^2`. -/
theorem IsUniformlyDiscreteWith.ncard_inter_ball_le {δ R : ℝ} {s : Set ℂ}
    (hs : IsUniformlyDiscreteWith δ s) (z : ℂ) (hR : 0 ≤ R) :
    (Set.ncard (s ∩ ball z R) : ℝ) ≤ (2 * R / δ + 1) ^ 2 :=
  (Nat.cast_le.mpr (Set.ncard_le_ncard (inter_subset_inter_right _ ball_subset_closedBall)
    (hs.finite_inter_closedBall z R))).trans (hs.ncard_inter_closedBall_le z hR)

/-- Non-vacuity witness: `Int.cast '' Set.univ` in `ℂ` is `1`-uniformly discrete. -/
theorem isUniformlyDiscreteWith_intCast_univ :
    IsUniformlyDiscreteWith 1 ((Int.cast : ℤ → ℂ) '' univ) := by
  refine ⟨zero_lt_one, ?_⟩
  rintro _ ⟨m, -, rfl⟩ _ ⟨n, -, rfl⟩ hne
  rw [Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne (congrArg Int.cast h))

/-- Non-vacuity witness: `Int.cast '' Set.univ` in `ℂ` is uniformly discrete. -/
theorem isUniformlyDiscrete_intCast_univ :
    IsUniformlyDiscrete ((Int.cast : ℤ → ℂ) '' univ) :=
  isUniformlyDiscreteWith_intCast_univ.isUniformlyDiscrete

/-- Non-tautology witness: `{((n + 1 : ℝ)⁻¹ : ℂ) | n : ℕ}` in `ℂ` is not uniformly discrete. -/
theorem not_isUniformlyDiscrete_inv_natSucc :
    ¬ IsUniformlyDiscrete {z : ℂ | ∃ n : ℕ, z = (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)} :=
  fun ⟨_, hδ⟩ ↦ infinite_inv_natSucc_inter_closedBall (hδ.finite_inter_closedBall 0 1)

end PlanarHalfBall

end Metric

namespace Complex

/-- A subset `Λ ⊆ ℂ` has bounded closed-disk counts if there exist `r > 0` and `K : ℕ` such that
`Λ ∩ Metric.closedBall z r` is finite of cardinality at most `K` for every `z : ℂ`. -/
def HasBoundedDiskCounts (Λ : Set ℂ) : Prop :=
  ∃ r > 0, ∃ K : ℕ, ∀ z : ℂ, (Λ ∩ closedBall z r).Finite ∧ (Λ ∩ closedBall z r).ncard ≤ K

/-- Definitional equation for `Complex.HasBoundedDiskCounts`. -/
lemma hasBoundedDiskCounts_def (Λ : Set ℂ) :
    HasBoundedDiskCounts Λ =
      (∃ r > 0, ∃ K : ℕ, ∀ z : ℂ, (Λ ∩ closedBall z r).Finite ∧ (Λ ∩ closedBall z r).ncard ≤ K) :=
  rfl

/-- Characterization of `Complex.HasBoundedDiskCounts`. -/
@[simp, grind =] lemma hasBoundedDiskCounts_iff {Λ : Set ℂ} :
    HasBoundedDiskCounts Λ ↔
      ∃ r > 0, ∃ K : ℕ, ∀ z : ℂ, (Λ ∩ closedBall z r).Finite ∧ (Λ ∩ closedBall z r).ncard ≤ K :=
  Iff.rfl

/-- Explicit greedy `K`-coloring decomposition: if every closed disk of radius `r > 0` contains at
most `K` points of `Λ`, then `Λ` partitions into `K` pairwise disjoint subsets each having strict
pairwise separation `> r`. -/
theorem exists_disjoint_iUnion_of_ncard_closedBall_le {Λ : Set ℂ} {r : ℝ} {K : ℕ} (hr : 0 < r)
    (hK : ∀ z : ℂ, (Λ ∩ closedBall z r).Finite ∧ (Λ ∩ closedBall z r).ncard ≤ K) :
    ∃ S : Fin K → Set ℂ, Pairwise (Function.onFun Disjoint S) ∧ Λ = ⋃ j, S j ∧
      ∀ j, (S j).Pairwise fun x y ↦ r < dist x y := by
  classical
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0⟩
    ext z; simp only [mem_iUnion, IsEmpty.exists_iff, iff_false]; intro hz
    exact absurd (((Set.ncard_pos (hK z).1).mpr ⟨z, hz, mem_closedBall_self hr.le⟩).trans_le
      (hK z).2) (Nat.not_lt_zero 0)
  · have hΛ_cnt : Λ.Countable := by
      have hun : Λ = ⋃ n : ℕ, (Λ ∩ closedBall (0 : ℂ) (n + 1)) := by
        ext z; simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
        exact ⟨fun hz ↦ let ⟨n, hn⟩ := exists_nat_gt ‖z‖; ⟨n, hz, hn.le.trans (by linarith)⟩,
          fun ⟨_, hz, _⟩ ↦ hz⟩
      refine hun ▸ countable_iUnion fun n ↦ Finite.countable ?_
      obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) (n + 1)).elim_finite_subcover
        (fun z : ℂ ↦ ball z r) (fun _ ↦ isOpen_ball)
        (fun z _ ↦ mem_iUnion.mpr ⟨z, mem_ball_self hr⟩)
      refine (t.finite_toSet.biUnion fun z _ ↦ (hK z).1).subset fun w ⟨hwΛ, hwB⟩ ↦ ?_
      obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.mp (ht hwB)
      exact mem_iUnion₂.mpr ⟨z, hzt, hwΛ, ball_subset_closedBall hwz⟩
    let _ : Countable Λ := hΛ_cnt.to_subtype
    obtain ⟨ι, hι⟩ := exists_injective_nat Λ
    let wf : WellFounded (fun x y : Λ ↦ ι x < ι y) := InvImage.wf ι wellFounded_lt
    let usedOf (y : Λ) (ih : ∀ x : Λ, ι x < ι y → Fin K) : Finset (Fin K) :=
      ((hK y).1.toFinset.erase (y : ℂ)).attach.biUnion fun z ↦
        if hlt : ι ⟨z.val, ((hK y).1.mem_toFinset.mp (Finset.mem_of_mem_erase z.property)).1⟩ < ι y
        then {ih _ hlt} else ∅
    let step : ∀ y : Λ, (∀ x : Λ, ι x < ι y → Fin K) → Fin K := fun y ih ↦
      if hne : (Finset.univ \ usedOf y ih).Nonempty then (Finset.univ \ usedOf y ih).min' hne
      else ⟨0, hKpos⟩
    let c : Λ → Fin K := wf.fix step
    have hc_ne : ∀ {x y : Λ}, ι x < ι y → dist (x : ℂ) (y : ℂ) ≤ r → c x ≠ c y := by
      intro x y hlt hdist
      let used := usedOf y (fun z _ ↦ c z)
      have hN_lt : ((hK y).1.toFinset.erase (y : ℂ)).card < K :=
        (Finset.card_erase_lt_of_mem
          ((hK y).1.mem_toFinset.mpr ⟨y.property, mem_closedBall_self hr.le⟩)).trans_le
          (by rw [← Set.ncard_eq_toFinset_card _ (hK y).1]; exact (hK y).2)
      have hused_lt : used.card < K := lt_of_le_of_lt
        ((Finset.card_biUnion_le_card_mul _ _ 1 fun _ _ ↦ by split_ifs <;> simp).trans (by simp))
        hN_lt
      have hne : (Finset.univ \ used).Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        simp only [Finset.card_fin] at hle; omega
      have hcy : c y = (Finset.univ \ used).min' hne := (wf.fix_eq step y).trans (dite_eq_left hne)
      have hxN : (x : ℂ) ∈ (hK y).1.toFinset.erase (y : ℂ) := Finset.mem_erase.mpr
        ⟨fun hxy ↦ hlt.ne (congrArg ι (Subtype.ext hxy)), (hK y).1.mem_toFinset.mpr ⟨x.property,
          hdist⟩⟩
      have hx_used : c x ∈ used :=
        Finset.mem_biUnion.mpr ⟨⟨x, hxN⟩, Finset.mem_attach _ _, by simp [hlt]⟩
      exact fun heq ↦ (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2 (hcy ▸ heq ▸ hx_used)
    let S : Fin K → Set ℂ := fun j ↦ {z : ℂ | ∃ hz : z ∈ Λ, c ⟨z, hz⟩ = j}
    refine ⟨S, fun i j hij ↦ Set.disjoint_left.mpr fun z ⟨_, hci⟩ ⟨_, hcj⟩ ↦
      hij (hci.symm.trans hcj), ?_, ?_⟩
    · ext z; simp only [S, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hz ↦ ⟨c ⟨z, hz⟩, hz, rfl⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
    · intro j x ⟨hxΛ, hcx⟩ y ⟨hyΛ, hcy⟩ hxy
      by_contra! hle
      rcases lt_trichotomy (ι ⟨x, hxΛ⟩) (ι ⟨y, hyΛ⟩) with hlt | heq | hgt
      · exact hc_ne hlt hle (hcx.trans hcy.symm)
      · exact hxy (congrArg Subtype.val (hι heq))
      · exact hc_ne hgt (dist_comm x y ▸ hle) (hcy.trans hcx.symm)

/-- Every closed disk of radius `R ≥ 0` in `ℂ` meets a finite union of `δ j`-uniformly discrete
sets in a finite set of cardinality at most `∑ j, (2 * R / δ j + 1) ^ 2`. -/
theorem ncard_iUnion_inter_closedBall_le {m : ℕ} {S : Fin m → Set ℂ} {δ : Fin m → ℝ}
    (hS : ∀ j, IsUniformlyDiscreteWith (δ j) (S j)) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ((⋃ j, S j) ∩ closedBall z R).Finite ∧
      (((⋃ j, S j) ∩ closedBall z R).ncard : ℝ) ≤ ∑ j : Fin m, (2 * R / δ j + 1) ^ 2 := by
  have hfin_each : ∀ j, (S j ∩ closedBall z R).Finite := fun j ↦ (hS j).finite_inter_closedBall z R
  have hfin : ((⋃ j, S j) ∩ closedBall z R).Finite :=
    (iUnion_inter (closedBall z R) S) ▸ finite_iUnion hfin_each
  refine ⟨hfin, ?_⟩
  classical
  have htoFin : hfin.toFinset = Finset.univ.biUnion fun j ↦ (hfin_each j).toFinset := by
    ext w; simp [Finite.mem_toFinset]
  have hnat : ((⋃ j, S j) ∩ closedBall z R).ncard ≤ ∑ j : Fin m, (S j ∩ closedBall z R).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin, htoFin]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ by
      rw [Set.ncard_eq_toFinset_card _ (hfin_each j)])
  exact (Nat.cast_le.mpr hnat).trans (by
    rw [Nat.cast_sum]; exact Finset.sum_le_sum fun j _ ↦ (hS j).ncard_inter_closedBall_le z hR)

/-- Three-way characterization of planar sets that are finite unions of uniformly discrete subsets
via uniform closed-disk counts at a fixed scale `r > 0` and at all positive scales `R > 0`. -/
theorem finite_union_uniformlyDiscrete_tfae (Λ : Set ℂ) {r : ℝ} (hr : 0 < r) :
    List.TFAE
      [∃ (m : ℕ) (S : Fin m → Set ℂ), (∀ j, IsUniformlyDiscrete (S j)) ∧ Λ = ⋃ j, S j,
       ∃ K : ℕ, ∀ z : ℂ, (Λ ∩ closedBall z r).Finite ∧ (Λ ∩ closedBall z r).ncard ≤ K,
       HasBoundedDiskCounts Λ ∧ ∀ R > 0, ∃ K : ℕ, ∀ z : ℂ,
         (Λ ∩ closedBall z R).Finite ∧ (Λ ∩ closedBall z R).ncard ≤ K] := by
  tfae_have 1 → 3 := fun ⟨m, S, hS, hU⟩ ↦ by
    subst hU; choose δ hδ using hS
    have hall : ∀ R > 0, ∃ K : ℕ, ∀ z : ℂ, ((⋃ j, S j) ∩ closedBall z R).Finite ∧
        ((⋃ j, S j) ∩ closedBall z R).ncard ≤ K := fun R hR ↦
      ⟨⌊∑ j : Fin m, (2 * R / δ j + 1) ^ 2⌋₊, fun z ↦
        let ⟨hf, hb⟩ := ncard_iUnion_inter_closedBall_le hδ z hR.le; ⟨hf, Nat.le_floor hb⟩⟩
    exact ⟨let ⟨K₁, hK₁⟩ := hall 1 zero_lt_one; ⟨1, zero_lt_one, K₁, hK₁⟩, hall⟩
  tfae_have 3 → 2 := fun h ↦ h.2 r hr
  tfae_have 2 → 1 := fun ⟨K, hK⟩ ↦ by
    obtain ⟨S, _, hunion, hsep⟩ := exists_disjoint_iUnion_of_ncard_closedBall_le hr hK
    exact ⟨K, S, fun j ↦ ⟨r, hr, fun x hx y hy hxy ↦ (hsep j hx hy hxy).le⟩, hunion⟩
  tfae_finish

/-- If `HasBoundedDiskCounts Λ`, uniform closed-disk bounds hold at every radius `R > 0`. -/
theorem HasBoundedDiskCounts.forall_radius {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    {R : ℝ} (hR : 0 < R) :
    ∃ K : ℕ, ∀ z : ℂ, (Λ ∩ closedBall z R).Finite ∧ (Λ ∩ closedBall z R).ncard ≤ K := by
  obtain ⟨r, hr, K₀, hK₀⟩ := hΛ
  obtain ⟨S, _, rfl, hsep⟩ := exists_disjoint_iUnion_of_ncard_closedBall_le hr hK₀
  have hδ : ∀ j : Fin K₀, IsUniformlyDiscreteWith r (S j) :=
    fun j ↦ ⟨hr, fun x hx y hy hxy ↦ (hsep j hx hy hxy).le⟩
  exact ⟨⌊∑ _j : Fin K₀, (2 * R / r + 1) ^ 2⌋₊, fun z ↦
    let ⟨hf, hb⟩ := ncard_iUnion_inter_closedBall_le hδ z hR.le; ⟨hf, Nat.le_floor hb⟩⟩

/-- For `HasBoundedDiskCounts Λ`, every closed disk in `ℂ` meets `Λ` in a finite set. -/
theorem HasBoundedDiskCounts.finite_inter_closedBall {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    (z : ℂ) (r : ℝ) : (Λ ∩ closedBall z r).Finite :=
  let ⟨_, hK⟩ := hΛ.forall_radius (R := max r 1) (by positivity)
  (hK z).1.subset (inter_subset_inter_right _ (closedBall_subset_closedBall (le_max_left _ _)))

/-- Every uniformly discrete subset of `ℂ` has bounded closed-disk counts. -/
theorem _root_.Metric.IsUniformlyDiscrete.hasBoundedDiskCounts {Λ : Set ℂ}
    (hΛ : IsUniformlyDiscrete Λ) : HasBoundedDiskCounts Λ :=
  let ⟨δ, hδ⟩ := hΛ
  ⟨1, zero_lt_one, ⌊(2 * 1 / δ + 1) ^ 2⌋₊, fun z ↦
    ⟨hδ.finite_inter_closedBall z 1, Nat.le_floor (hδ.ncard_inter_closedBall_le z zero_le_one)⟩⟩

/-- Every finite subset of `ℂ` has bounded closed-disk counts. -/
theorem _root_.Set.Finite.hasBoundedDiskCounts {F : Set ℂ} (hF : F.Finite) :
    HasBoundedDiskCounts F := hF.isUniformlyDiscrete.hasBoundedDiskCounts

/-- The empty subset of `ℂ` has bounded closed-disk counts. -/
lemma hasBoundedDiskCounts_empty : HasBoundedDiskCounts (∅ : Set ℂ) :=
  finite_empty.hasBoundedDiskCounts

/-- Every subset of a planar set with bounded closed-disk counts has bounded closed-disk counts. -/
lemma HasBoundedDiskCounts.subset {Λ Γ : Set ℂ} (hsub : Λ ⊆ Γ) (hΓ : HasBoundedDiskCounts Γ) :
    HasBoundedDiskCounts Λ :=
  let ⟨r, hr, K, hK⟩ := hΓ
  ⟨r, hr, K, fun z ↦ ⟨(hK z).1.subset (inter_subset_inter_left _ hsub),
    (Set.ncard_le_ncard (inter_subset_inter_left _ hsub) (hK z).1).trans (hK z).2⟩⟩

/-- Finite union closure: `Λ₁ ∪ Λ₂` has bounded closed-disk counts whenever `Λ₁` and `Λ₂` do. -/
lemma HasBoundedDiskCounts.union {Λ₁ Λ₂ : Set ℂ}
    (h₁ : HasBoundedDiskCounts Λ₁) (h₂ : HasBoundedDiskCounts Λ₂) :
    HasBoundedDiskCounts (Λ₁ ∪ Λ₂) := by
  obtain ⟨K₁, hK₁⟩ := h₁.forall_radius zero_lt_one
  obtain ⟨K₂, hK₂⟩ := h₂.forall_radius zero_lt_one
  refine ⟨1, zero_lt_one, K₁ + K₂, fun z ↦ ?_⟩
  rw [union_inter_distrib_right]
  exact ⟨(hK₁ z).1.union (hK₂ z).1,
    (Set.ncard_union_le _ _).trans (Nat.add_le_add (hK₁ z).2 (hK₂ z).2)⟩

/-- Non-vacuity witness: `Int.cast '' Set.univ` in `ℂ` has bounded closed-disk counts. -/
theorem hasBoundedDiskCounts_intCast_univ :
    HasBoundedDiskCounts ((Int.cast : ℤ → ℂ) '' univ) :=
  isUniformlyDiscrete_intCast_univ.hasBoundedDiskCounts

/-- Non-tautology witness: `{((n + 1 : ℝ)⁻¹ : ℂ) | n : ℕ}` lacks bounded closed-disk counts. -/
theorem not_hasBoundedDiskCounts_inv_natSucc :
    ¬ HasBoundedDiskCounts {z : ℂ | ∃ n : ℕ, z = (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)} :=
  fun hB ↦ infinite_inv_natSucc_inter_closedBall (hB.finite_inter_closedBall 0 1)

/-- Non-tautology witness: `Set.univ : Set ℂ` does not have bounded closed-disk counts. -/
theorem not_hasBoundedDiskCounts_univ : ¬ HasBoundedDiskCounts (univ : Set ℂ) :=
  fun h ↦ not_hasBoundedDiskCounts_inv_natSucc (h.subset (subset_univ _))

end Complex
