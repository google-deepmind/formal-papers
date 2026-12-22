module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Entropy of Endomorphisms of Compact Abelian Ultrametric Groups

Exact equality between Kolmogorov–Sinai metric entropy (for probability Haar measure `μ`), upper
and lower Bowen–Dinaburg topological entropies, and the Bowen-ball Haar-measure decay rate for any
continuous surjective endomorphism `T : G →+ G` of a compact abelian ultrametric group `G` with a
translation-invariant ultrametric (including infinite entropy).

## Main declarations

- **Open-ball and Bowen-ball subgroups**: `Dynamics.ballAddSubgroup`,
  `Dynamics.bowenBallAddSubgroup`, `Dynamics.bowenBallAddSubgroup_succ`,
  `Dynamics.isClopen_bowenBallAddSubgroup`, `Dynamics.vadd_coe_bowenBallAddSubgroup`,
  `Dynamics.quotient_mk_eq_iff_mem_bowenBall`, `Dynamics.instFiniteQuotientBallAddSubgroup`,
  `Dynamics.instFiniteQuotientBowenBallAddSubgroup`.
- **Coset partitions & Haar index identities**: `Dynamics.cosetFinpartition`,
  `Dynamics.card_parts_cosetFinpartition`, `Dynamics.cosetFinpartition_preimage`,
  `Dynamics.cosetFinpartition_inf`, `Dynamics.dynamicalRefinement_cosetFinpartition`,
  `Dynamics.natCard_quotient_mul_measure_subgroup`,
  `Dynamics.natCard_quotient_bowenBall_mul_measure`,
  `Dynamics.measureReal_bowenBall_pos`, `Dynamics.natCard_quotient_bowenBall_eq_inv_measureReal`,
  `Dynamics.partitionEntropy_cosetFinpartition`,
  `Dynamics.partitionEntropy_cosetFinpartition_eq_neg_log_measureReal`,
  `Dynamics.measure_bowenBall_eq_center`, `Dynamics.partitionEntropy_dynamicalRefinement_ball`.
- **Exact spanning and separated cardinalities**:
  `Dynamics.metricSpanMincard_eq_natCard_quotient`, `Dynamics.metricSepMaxcard_eq_natCard_quotient`,
  `Dynamics.metricSpanMincard_eq_metricSepMaxcard_of_ultrametric`,
  `Dynamics.metricSpanMincard_coe_eq_inv_measure_bowenBall`.
- **Exact entropy equalities & evaluation criteria**:
  `Dynamics.tendsto_neg_log_measureReal_bowenBall_div`,
  `Dynamics.tendsto_log_natCard_bowenBallAddSubgroup_div`,
  `Dynamics.expGrowthSup_metricSpanMincard_eq_dynamicalPartitionEntropy`,
  `Dynamics.expGrowthInf_metricSpanMincard_eq_dynamicalPartitionEntropy`,
  `Dynamics.expGrowthSup_inv_measure_bowenBall_eq_dynamicalPartitionEntropy`,
  `Dynamics.expGrowthInf_inv_measure_bowenBall_eq_dynamicalPartitionEntropy`,
  `Dynamics.limsup_neg_log_bowenBall_div_eq_dynamicalPartitionEntropy`,
  `Dynamics.liminf_neg_log_bowenBall_div_eq_dynamicalPartitionEntropy`,
  `Dynamics.kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric`,
  `Dynamics.coverEntropyInf_eq_coverEntropy_of_ultrametric`,
  `Dynamics.kolmogorovSinaiEntropy_eq_iSup_cosetFinpartition`,
  `Dynamics.tendsto_expGrowthSup_inv_measure_bowenBall`,
  `Dynamics.tendsto_limsup_neg_log_bowenBall_div`, `Dynamics.tendsto_liminf_neg_log_bowenBall_div`,
  `Dynamics.entropies_eq_of_tendsto_limsup_bowenBall`,
  `Dynamics.entropies_le_of_frequently_bowenBall_measure`,
  `Dynamics.le_entropies_of_frequently_bowenBall_measure`,
  `Dynamics.entropies_eq_of_bowenBall_measure_bounds`,
  `Dynamics.entropies_eq_of_tendsto_bowenBall_eventually`.
- **Nontrivial witnesses**: `Dynamics.exists_nontrivial_ultrametric_group_entropy_eq_zero`,
  `Dynamics.exists_nontrivial_ultrametric_group_entropy_pos`.
-/

@[expose] public section

namespace Dynamics

open ENNReal ExpGrowth Filter Finset Function MeasureTheory Set
open scoped NNReal ENNReal Topology Pointwise

private lemma dist_sub_zero_eq {G : Type*} [AddCommGroup G] [PseudoMetricSpace G]
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y) (x y : G) :
    dist (x - y) 0 = dist x y := by rw [← hdist (x - y) 0 y, sub_add_cancel, zero_add]

private lemma isProbabilityMeasure_addHaarMeasure_top {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [CompactSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure
      (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) := ⟨by
  rw [← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.addHaarMeasure_self⟩

/-! ### Part 1: Open-Ball and Bowen-Ball Additive Subgroups -/

section BallSubgroups
variable {G : Type*} [AddCommGroup G] [PseudoMetricSpace G] [IsUltrametricDist G]

variable (G) in
/-- Open ball `{x : G | dist x 0 < ε}` as an additive subgroup of an ultrametric group `G`
with a translation-invariant ultrametric. -/
def ballAddSubgroup (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    {ε : ℝ} (hε : 0 < ε) : AddSubgroup G where
  carrier := Metric.ball (0 : G) ε
  zero_mem' := by simp [hε]
  add_mem' := fun {x y} hx hy ↦
    ((dist_triangle_max (x + y) y 0).trans_eq (by rw [← hdist x 0 y, zero_add])).trans_lt
      (max_lt hx hy)
  neg_mem' := fun {x} hx ↦ by
    have hn : dist (-x) 0 = dist x 0 := by
      rw [← hdist (-x) 0 x, neg_add_cancel, zero_add, dist_comm]
    simpa [Metric.mem_ball, hn] using hx

/-- Definitional unfolding of `Dynamics.ballAddSubgroup`. -/
lemma ballAddSubgroup_def (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    {ε : ℝ} (hε : 0 < ε) : (ballAddSubgroup G hdist hε : Set G) = Metric.ball (0 : G) ε := rfl

/-- Membership characterization for `Dynamics.ballAddSubgroup`. -/
@[simp, grind =]
lemma mem_ballAddSubgroup_iff {hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y}
    {ε : ℝ} {hε : 0 < ε} {x : G} : x ∈ ballAddSubgroup G hdist hε ↔ dist x 0 < ε := Iff.rfl

/-- `ballAddSubgroup G hdist hε` is open in `G`. -/
theorem isOpen_ballAddSubgroup (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    {ε : ℝ} (hε : 0 < ε) : IsOpen (ballAddSubgroup G hdist hε : Set G) := Metric.isOpen_ball

/-- `ballAddSubgroup G hdist hε` is closed in `G`. -/
theorem isClosed_ballAddSubgroup (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    {ε : ℝ} (hε : 0 < ε) : IsClosed (ballAddSubgroup G hdist hε : Set G) :=
  IsUltrametricDist.isClosed_ball 0 ε

/-- `ballAddSubgroup G hdist hε` is clopen in `G`. -/
theorem isClopen_ballAddSubgroup (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    {ε : ℝ} (hε : 0 < ε) : IsClopen (ballAddSubgroup G hdist hε : Set G) :=
  IsUltrametricDist.isClopen_ball 0 ε

/-- Each coset `x +ᵥ ballAddSubgroup G hdist hε` equals the open ball `Metric.ball x ε`. -/
theorem vadd_coe_ballAddSubgroup (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    {ε : ℝ} (hε : 0 < ε) (x : G) :
    x +ᵥ (ballAddSubgroup G hdist hε : Set G) = Metric.ball x ε := by
  ext y; simp only [Set.mem_vadd_set, SetLike.mem_coe, mem_ballAddSubgroup_iff, Metric.mem_ball,
    vadd_eq_add]
  exact ⟨fun ⟨h, hh, hxy⟩ ↦ by subst hxy; rwa [← dist_sub_zero_eq hdist, add_sub_cancel_left],
    fun hyx ↦ ⟨y - x, by rwa [dist_sub_zero_eq hdist], add_sub_cancel x y⟩⟩

/-- Open Bowen ball `bowenBall T n 0 ε = {x : G | ∀ k < n, dist (T^[k] x) 0 < ε}` as an
additive subgroup of an ultrametric group `G` for an endomorphism `T : G →+ G`. -/
def bowenBallAddSubgroup (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) : AddSubgroup G where
  carrier := bowenBall T n 0 ε
  zero_mem' := fun _ _ ↦ by simp [hε]
  add_mem' := fun {x y} hx hy k hk ↦ by
    have hx' : dist (T^[k] x) 0 < ε := by simpa using mem_bowenBall_iff.mp hx k hk
    have hy' : dist (T^[k] y) 0 < ε := by simpa using mem_bowenBall_iff.mp hy k hk
    rw [iterate_map_zero T k, iterate_map_add T k x y]
    exact ((dist_triangle_max (T^[k] x + T^[k] y) (T^[k] y) 0).trans_eq
      (by rw [← hdist (T^[k] x) 0 (T^[k] y), zero_add])).trans_lt (max_lt hx' hy')
  neg_mem' := fun {x} hx k hk ↦ by
    have hx' : dist (T^[k] x) 0 < ε := by simpa using mem_bowenBall_iff.mp hx k hk
    rwa [iterate_map_zero T k, iterate_map_neg T k x, show dist (-(T^[k] x)) 0 = dist (T^[k] x) 0 by
      rw [← hdist (-(T^[k] x)) 0 (T^[k] x), neg_add_cancel, zero_add, dist_comm]]

/-- Definitional unfolding of `Dynamics.bowenBallAddSubgroup`. -/
lemma bowenBallAddSubgroup_def (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (bowenBallAddSubgroup T hdist n hε : Set G) = bowenBall T n 0 ε := rfl

/-- Membership characterization for `Dynamics.bowenBallAddSubgroup`. -/
@[simp, grind =]
lemma mem_bowenBallAddSubgroup_iff {T : G →+ G}
    {hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y} {n : ℕ} {ε : ℝ} {hε : 0 < ε} {x : G} :
    x ∈ bowenBallAddSubgroup T hdist n hε ↔ ∀ k < n, dist (T^[k] x) 0 < ε := by
  change (∀ k < n, dist (T^[k] x) (T^[k] 0) < ε) ↔ _; simp

/-- At time `n = 0`, `bowenBallAddSubgroup` is the whole group `⊤`. -/
@[simp]
lemma bowenBallAddSubgroup_zero (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y) {ε : ℝ} (hε : 0 < ε) :
    bowenBallAddSubgroup T hdist 0 hε = ⊤ := by ext; simp

/-- At time `n = 1`, `bowenBallAddSubgroup` equals `ballAddSubgroup`. -/
@[simp]
lemma bowenBallAddSubgroup_one (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y) {ε : ℝ} (hε : 0 < ε) :
    bowenBallAddSubgroup T hdist 1 hε = ballAddSubgroup G hdist hε := by ext; simp

/-- Recursive identity `H_{n + 1} = H_1 ⊓ T⁻¹(H_n)` for Bowen-ball subgroups. -/
theorem bowenBallAddSubgroup_succ (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    bowenBallAddSubgroup T hdist (n + 1) hε =
      ballAddSubgroup G hdist hε ⊓ (bowenBallAddSubgroup T hdist n hε).comap T := by
  ext x; simp only [mem_bowenBallAddSubgroup_iff, AddSubgroup.mem_inf, mem_ballAddSubgroup_iff,
    AddSubgroup.mem_comap]
  refine ⟨fun h ↦ ⟨by simpa using h 0 (Nat.zero_lt_succ n), fun k hk ↦ by
      simpa [Function.iterate_succ_apply] using h (k + 1) (Nat.succ_lt_succ hk)⟩,
    fun ⟨h0, h1⟩ k hk ↦ ?_⟩
  cases k with
  | zero => simpa using h0
  | succ j => simpa [Function.iterate_succ_apply] using h1 j (Nat.lt_of_succ_lt_succ hk)

/-- `bowenBallAddSubgroup T hdist n hε` is open when `T` is continuous. -/
theorem isOpen_bowenBallAddSubgroup (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y) {ε : ℝ} (hε : 0 < ε)
    (hT : Continuous T) : ∀ n : ℕ, IsOpen (bowenBallAddSubgroup T hdist n hε : Set G)
  | 0 => by rw [bowenBallAddSubgroup_zero]; exact isOpen_univ
  | n + 1 => by
    rw [bowenBallAddSubgroup_succ, AddSubgroup.coe_inf, AddSubgroup.coe_comap]
    exact (isOpen_ballAddSubgroup hdist hε).inter
      ((isOpen_bowenBallAddSubgroup T hdist hε hT n).preimage hT)

/-- `bowenBallAddSubgroup T hdist n hε` is closed when `T` is continuous. -/
theorem isClosed_bowenBallAddSubgroup (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y) {ε : ℝ} (hε : 0 < ε)
    (hT : Continuous T) : ∀ n : ℕ, IsClosed (bowenBallAddSubgroup T hdist n hε : Set G)
  | 0 => by rw [bowenBallAddSubgroup_zero]; exact isClosed_univ
  | n + 1 => by
    rw [bowenBallAddSubgroup_succ, AddSubgroup.coe_inf, AddSubgroup.coe_comap]
    exact (isClosed_ballAddSubgroup hdist hε).inter
      ((isClosed_bowenBallAddSubgroup T hdist hε hT n).preimage hT)

/-- `bowenBallAddSubgroup T hdist n hε` is clopen when `T` is continuous. -/
theorem isClopen_bowenBallAddSubgroup (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y) {ε : ℝ} (hε : 0 < ε)
    (hT : Continuous T) (n : ℕ) : IsClopen (bowenBallAddSubgroup T hdist n hε : Set G) :=
  ⟨isClosed_bowenBallAddSubgroup T hdist hε hT n, isOpen_bowenBallAddSubgroup T hdist hε hT n⟩

/-- Each coset `x +ᵥ bowenBallAddSubgroup T hdist n hε` equals `bowenBall T n x ε`. -/
theorem vadd_coe_bowenBallAddSubgroup (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y) (n : ℕ) {ε : ℝ} (hε : 0 < ε) (x : G) :
    x +ᵥ (bowenBallAddSubgroup T hdist n hε : Set G) = bowenBall T n x ε := by
  ext y; simp only [Set.mem_vadd_set, SetLike.mem_coe, mem_bowenBallAddSubgroup_iff,
    mem_bowenBall_iff, vadd_eq_add]
  exact ⟨fun ⟨h, hh, hxy⟩ k hk ↦ by
      subst hxy
      rw [← dist_sub_zero_eq hdist, ← iterate_map_sub, add_sub_cancel_left]; exact hh k hk,
    fun hyx ↦ ⟨y - x, fun k hk ↦ by rw [iterate_map_sub, dist_sub_zero_eq hdist]; exact hyx k hk,
      add_sub_cancel x y⟩⟩

/-- Elements `x, y : G` share a coset modulo `bowenBallAddSubgroup` iff `y ∈ bowenBall T n x ε`. -/
theorem quotient_mk_eq_iff_mem_bowenBall (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) (x y : G) :
    (QuotientAddGroup.mk y : G ⧸ bowenBallAddSubgroup T hdist n hε) =
      QuotientAddGroup.mk x ↔ y ∈ bowenBall T n x ε := by
  rw [QuotientAddGroup.eq, show -y + x = -(y - x) by abel,
    AddSubgroup.neg_mem_iff, mem_bowenBallAddSubgroup_iff, mem_bowenBall_iff]
  exact forall₂_congr fun k _ ↦ by rw [iterate_map_sub, dist_sub_zero_eq hdist]

/-- Every open Bowen ball `bowenBall T n x ε` is open when `T` is continuous. -/
theorem isOpen_bowenBall [IsTopologicalAddGroup G] (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (hT : Continuous T) (n : ℕ) (x : G) {ε : ℝ} (hε : 0 < ε) : IsOpen (bowenBall T n x ε) := by
  rw [← vadd_coe_bowenBallAddSubgroup T hdist n hε x,
    show x +ᵥ (bowenBallAddSubgroup T hdist n hε : Set G) =
      (fun y : G ↦ -x + y) ⁻¹' (bowenBallAddSubgroup T hdist n hε : Set G) by
        ext y; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage]
        exact ⟨fun ⟨h, hh, hxy⟩ ↦ by rw [← hxy, neg_add_cancel_left]; exact hh,
          fun hy ↦ ⟨-x + y, hy, add_neg_cancel_left x y⟩⟩]
  exact (isOpen_bowenBallAddSubgroup T hdist hε hT n).preimage (continuous_const_add (-x))

/-- Every open Bowen ball `bowenBall T n x ε` is Borel measurable when `T` is continuous. -/
theorem measurableSet_bowenBall [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (hT : Continuous T) (n : ℕ) (x : G) {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet (bowenBall T n x ε) := (isOpen_bowenBall T hdist hT n x hε).measurableSet

/-- On a compact topological ultrametric additive group, `ballAddSubgroup` has finite index. -/
instance instFiniteQuotientBallAddSubgroup [CompactSpace G] [IsTopologicalAddGroup G]
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y) {ε : ℝ} (hε : 0 < ε) :
    Finite (G ⧸ ballAddSubgroup G hdist hε) :=
  AddSubgroup.quotient_finite_of_isOpen _ (isOpen_ballAddSubgroup hdist hε)

/-- On a compact topological ultrametric additive group, `bowenBallAddSubgroup` has finite index
for any endomorphism `T : G →+ G` (without assuming continuity of `T`). -/
instance instFiniteQuotientBowenBallAddSubgroup [CompactSpace G] [IsTopologicalAddGroup G]
    (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) : Finite (G ⧸ bowenBallAddSubgroup T hdist n hε) := by
  induction n with
  | zero => rw [bowenBallAddSubgroup_zero]; infer_instance
  | succ n ih =>
    let H₁ := ballAddSubgroup G hdist hε; let Hn := bowenBallAddSubgroup T hdist n hε
    let H := bowenBallAddSubgroup T hdist (n + 1) hε
    let f : G →+ (G ⧸ H₁) × (G ⧸ Hn) :=
      (QuotientAddGroup.mk' H₁).prod ((QuotientAddGroup.mk' Hn).comp T)
    have hker : ∀ x ∈ H, f x = 0 := fun x hx ↦ by
      rw [show H = H₁ ⊓ Hn.comap T from bowenBallAddSubgroup_succ T hdist n hε] at hx
      exact Prod.ext ((QuotientAddGroup.eq_zero_iff x).mpr hx.1)
        ((QuotientAddGroup.eq_zero_iff (T x)).mpr hx.2)
    refine Finite.of_injective (QuotientAddGroup.lift H f hker) fun q₁ q₂ hq ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    have h1 : -x + y ∈ H₁ := QuotientAddGroup.eq.mp (congrArg Prod.fst hq)
    have h2 : -(T x) + T y ∈ Hn := QuotientAddGroup.eq.mp (congrArg Prod.snd hq)
    refine QuotientAddGroup.eq.mpr ?_; rw [bowenBallAddSubgroup_succ]
    exact ⟨h1, by change T (-x + y) ∈ Hn; rw [map_add, map_neg]; exact h2⟩
end BallSubgroups

/-! ### Part 2: Coset Partitions and Haar-Measure Index Identities -/

section CosetPartitions
variable {G : Type*} [AddCommGroup G]

private lemma fiber_mk'_eq_vadd (H : AddSubgroup G) (x : G) :
    (QuotientAddGroup.mk' H) ⁻¹' {QuotientAddGroup.mk' H x} = x +ᵥ (H : Set G) := by
  ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.mk'_apply,
    Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add, QuotientAddGroup.eq]
  exact ⟨fun h ↦ ⟨y - x, H.neg_mem_iff.mp (by simpa [show -y + x = -(y - x) by abel] using h),
      add_sub_cancel x y⟩,
    fun ⟨h, hh, hxy⟩ ↦ by subst hxy; simpa [show -(x + h) + x = -h by abel] using H.neg_mem hh⟩

/-- Finite partition of `Set.univ : Set G` into the cosets of a finite-index subgroup `H`. -/
noncomputable def cosetFinpartition (H : AddSubgroup G) [Finite (G ⧸ H)] :
    Finpartition (Set.univ : Set G) := Finpartition.ofFibers (QuotientAddGroup.mk' H)

/-- Definitional unfolding of `Dynamics.cosetFinpartition`. -/
lemma cosetFinpartition_def (H : AddSubgroup G) [Finite (G ⧸ H)] :
    cosetFinpartition H = Finpartition.ofFibers (QuotientAddGroup.mk' H) := rfl

/-- Congruence lemma for `cosetFinpartition` across equal finite-index subgroups. -/
theorem cosetFinpartition_congr {H₁ H₂ : AddSubgroup G} [Finite (G ⧸ H₁)] [Finite (G ⧸ H₂)]
    (h : H₁ = H₂) : cosetFinpartition H₁ = cosetFinpartition H₂ := by subst h; rfl

/-- The parts of `cosetFinpartition H` are precisely the additive cosets `x +ᵥ (H : Set G)`. -/
theorem mem_parts_cosetFinpartition_iff (H : AddSubgroup G) [Finite (G ⧸ H)] {s : Set G} :
    s ∈ (cosetFinpartition H).parts ↔ ∃ x : G, x +ᵥ (H : Set G) = s := by
  rw [cosetFinpartition_def, Finpartition.mem_ofFibers_parts]
  exact exists_congr fun x ↦ by rw [fiber_mk'_eq_vadd]

/-- The number of parts of `cosetFinpartition H` equals the subgroup index `Nat.card (G ⧸ H)`. -/
theorem card_parts_cosetFinpartition (H : AddSubgroup G) [Finite (G ⧸ H)] :
    (cosetFinpartition H).parts.card = Nat.card (G ⧸ H) := by
  classical
  have _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let φ : (G ⧸ H) → Set G := fun q ↦ (QuotientAddGroup.mk' H) ⁻¹' {q}
  have himg : Finset.univ.image φ = (cosetFinpartition H).parts := by
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, cosetFinpartition_def,
      Finpartition.mem_ofFibers_parts, φ]
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨QuotientAddGroup.mk' H x, hx⟩⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q; exact ⟨x, hq⟩
  have hinj : Function.Injective φ := fun q₁ q₂ h ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    have hx : x ∈ φ (QuotientAddGroup.mk x) := rfl; rwa [h] at hx
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Every part of `cosetFinpartition H` is measurable whenever `H` is measurable. -/
theorem measurableSet_of_mem_cosetFinpartition [MeasurableSpace G] [MeasurableAdd G]
    {H : AddSubgroup G} [Finite (G ⧸ H)] (hH : MeasurableSet (H : Set G))
    {A : Set G} (hA : A ∈ (cosetFinpartition H).parts) : MeasurableSet A :=
  let ⟨x, hx⟩ := (mem_parts_cosetFinpartition_iff H).mp hA; hx ▸ hH.const_vadd x

/-- The coset partition of `⊤` is the indiscrete top partition `⊤`. -/
@[simp]
theorem cosetFinpartition_top : cosetFinpartition (⊤ : AddSubgroup G) = ⊤ := by
  ext s; have huniv : (Set.univ : Set G) ≠ ⊥ := Set.ne_empty_iff_nonempty.mpr ⟨0, Set.mem_univ _⟩
  rw [mem_parts_cosetFinpartition_iff, Finpartition.parts_top huniv, Finset.mem_singleton]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hs ↦ ⟨0, by simpa using hs.symm⟩⟩
  rw [← hx, AddSubgroup.coe_top]
  ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y - x, trivial, add_sub_cancel x y⟩⟩

/-- Pulling back a coset partition along a group homomorphism yields `H.comap f`. -/
theorem cosetFinpartition_preimage {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (f : G₁ →+ G₂) (H : AddSubgroup G₂) [Finite (G₂ ⧸ H)] [Finite (G₁ ⧸ H.comap f)] :
    (cosetFinpartition H).preimage f = cosetFinpartition (H.comap f) := by
  ext B; rw [Finpartition.mem_parts_preimage_iff, mem_parts_cosetFinpartition_iff]
  constructor
  · rintro ⟨hBne, A, hA, rfl⟩
    obtain ⟨y, rfl⟩ := (mem_parts_cosetFinpartition_iff H).mp hA
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hBne
    obtain ⟨h₀, hh₀, hyx⟩ := Set.mem_vadd_set.mp hx; change y + h₀ = f x at hyx
    refine ⟨x, by ext z; simp only [Set.mem_vadd_set, SetLike.mem_coe, AddSubgroup.mem_comap,
      vadd_eq_add, Set.mem_preimage]; exact ⟨fun ⟨h, hh, hxz⟩ ↦ ⟨h₀ + f h, H.add_mem hh₀ hh, by
        rw [← hxz, map_add, ← add_assoc, hyx]⟩,
      fun ⟨h, hh, hfz⟩ ↦ ⟨z - x, by
        rw [show f (z - x) = h - h₀ by rw [map_sub, ← hfz, ← hyx]; abel]
        exact H.sub_mem hh hh₀, add_sub_cancel x z⟩⟩⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, ⟨0, (H.comap f).zero_mem, add_zero x⟩⟩,
      f x +ᵥ (H : Set G₂), (mem_parts_cosetFinpartition_iff H).mpr ⟨f x, rfl⟩, ?_⟩
    ext z; simp only [Set.mem_preimage, Set.mem_vadd_set, SetLike.mem_coe, AddSubgroup.mem_comap,
      vadd_eq_add]
    exact ⟨fun ⟨h, hh, hfz⟩ ↦ ⟨z - x, by rwa [map_sub, ← hfz, add_sub_cancel_left],
        add_sub_cancel x z⟩, fun ⟨h, hh, hzx⟩ ↦ ⟨f h, hh, by rw [← hzx, map_add]⟩⟩

/-- Common refinement of two coset partitions is the coset partition of their intersection. -/
theorem cosetFinpartition_inf (H₁ H₂ : AddSubgroup G)
    [Finite (G ⧸ H₁)] [Finite (G ⧸ H₂)] [Finite (G ⧸ (H₁ ⊓ H₂))] :
    cosetFinpartition H₁ ⊓ cosetFinpartition H₂ = cosetFinpartition (H₁ ⊓ H₂) := by
  ext C; simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image,
    Finset.mem_product, Prod.exists, mem_parts_cosetFinpartition_iff]
  constructor
  · rintro ⟨hCne, A, B, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := Set.ne_empty_iff_nonempty.mp hCne
    obtain ⟨h₁, hh₁, h1eq⟩ := Set.mem_vadd_set.mp hx₁; change x₁ + h₁ = x at h1eq
    obtain ⟨h₂, hh₂, h2eq⟩ := Set.mem_vadd_set.mp hx₂; change x₂ + h₂ = x at h2eq
    refine ⟨x, by ext z; simp only [Set.mem_vadd_set, SetLike.mem_coe, AddSubgroup.mem_inf,
      vadd_eq_add, Set.mem_inter_iff]; exact ⟨fun ⟨h, ⟨hH₁, hH₂⟩, hxz⟩ ↦
        ⟨⟨h₁ + h, H₁.add_mem hh₁ hH₁, by rw [← hxz, ← add_assoc, h1eq]⟩,
         ⟨h₂ + h, H₂.add_mem hh₂ hH₂, by rw [← hxz, ← add_assoc, h2eq]⟩⟩,
      fun ⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩ ↦ ⟨z - x, ⟨by
        rw [show z - x = a - h₁ by rw [← hza, ← h1eq]; abel]; exact H₁.sub_mem ha hh₁, by
        rw [show z - x = b - h₂ by rw [← hzb, ← h2eq]; abel]; exact H₂.sub_mem hb hh₂⟩,
        add_sub_cancel x z⟩⟩⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, ⟨0, ⟨H₁.zero_mem, H₂.zero_mem⟩, add_zero x⟩⟩,
      x +ᵥ (H₁ : Set G), x +ᵥ (H₂ : Set G), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, ?_⟩
    ext z; simp only [Set.mem_inter_iff, Set.mem_vadd_set, SetLike.mem_coe, AddSubgroup.mem_inf,
      vadd_eq_add]
    exact ⟨fun ⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩ ↦
        ⟨a, ⟨ha, (add_left_cancel (hza.trans hzb.symm)) ▸ hb⟩, hza⟩,
      fun ⟨a, ⟨ha₁, ha₂⟩, hza⟩ ↦ ⟨⟨a, ha₁, hza⟩, ⟨a, ha₂, hza⟩⟩⟩

section InvariantMeasure
variable [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G} [μ.IsAddLeftInvariant]
  [IsProbabilityMeasure μ]

/-- **Exact index–measure identity**: `Nat.card (G ⧸ H) * μ H = 1` for any measurable finite-index
subgroup `H` and left-invariant probability measure `μ`. -/
theorem natCard_quotient_mul_measure_subgroup (H : AddSubgroup G) [Finite (G ⧸ H)]
    (hH : MeasurableSet (H : Set G)) : (Nat.card (G ⧸ H) : ℝ≥0∞) * μ (H : Set G) = 1 := by
  let P := cosetFinpartition H
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hval : ∀ A ∈ P.parts, μ A = μ (H : Set G) := fun A hA ↦
    let ⟨x, hx⟩ := (mem_parts_cosetFinpartition_iff H).mp hA; hx ▸ measure_vadd μ x (H : Set G)
  have hsum : ∑ A ∈ P.parts, μ A = 1 := by
    have hm := measure_biUnion_finset (μ := μ) (fun _ h₁ _ h₂ hne ↦ P.disjoint h₁ h₂ hne)
      (fun _ hA ↦ measurableSet_of_mem_cosetFinpartition hH hA)
    simpa only [id_eq, hsup, measure_univ] using hm.symm
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
    card_parts_cosetFinpartition H] at hsum
  exact hsum

/-- Every measurable finite-index subgroup has strictly positive measure. -/
theorem measure_subgroup_pos (H : AddSubgroup G) [Finite (G ⧸ H)]
    (hH : MeasurableSet (H : Set G)) : 0 < μ (H : Set G) := by
  by_contra h; have h0 : μ (H : Set G) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h)
  have h1 := natCard_quotient_mul_measure_subgroup (μ := μ) H hH; simp [h0] at h1

/-- Exact subgroup measure identity `μ H = (Nat.card (G ⧸ H))⁻¹` in `ℝ≥0∞`. -/
theorem measure_subgroup_eq_inv_natCard (H : AddSubgroup G) [Finite (G ⧸ H)]
    (hH : MeasurableSet (H : Set G)) : μ (H : Set G) = (Nat.card (G ⧸ H) : ℝ≥0∞)⁻¹ := by
  have hne0 : (Nat.card (G ⧸ H) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hnet : (Nat.card (G ⧸ H) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_right_inj hne0 hnet, natCard_quotient_mul_measure_subgroup (μ := μ) H hH,
    ENNReal.mul_inv_cancel hne0 hnet]

/-- Exact real subgroup measure identity `μ.real H = (Nat.card (G ⧸ H))⁻¹`. -/
theorem measureReal_subgroup_eq_inv_natCard (H : AddSubgroup G) [Finite (G ⧸ H)]
    (hH : MeasurableSet (H : Set G)) : μ.real (H : Set G) = (Nat.card (G ⧸ H) : ℝ)⁻¹ := by
  rw [Measure.real, measure_subgroup_eq_inv_natCard H hH, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Every measurable finite-index subgroup has strictly positive real measure. -/
theorem measureReal_subgroup_pos (H : AddSubgroup G) [Finite (G ⧸ H)]
    (hH : MeasurableSet (H : Set G)) : 0 < μ.real (H : Set G) :=
  measureReal_subgroup_eq_inv_natCard (μ := μ) H hH ▸ inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)

/-- Exact Shannon entropy of the coset partition: `H_μ(cosetFinpartition H) = log [G : H]`. -/
theorem partitionEntropy_cosetFinpartition (H : AddSubgroup G) [Finite (G ⧸ H)]
    (hH : MeasurableSet (H : Set G)) :
    partitionEntropy μ (cosetFinpartition H) = Real.log (Nat.card (G ⧸ H) : ℝ) := by
  have hpos : (0 : ℝ) < Nat.card (G ⧸ H) := Nat.cast_pos.mpr Nat.card_pos
  have hterm : ∀ A ∈ (cosetFinpartition H).parts,
      Real.negMulLog (μ.real A) = Real.negMulLog (Nat.card (G ⧸ H) : ℝ)⁻¹ := fun A hA ↦ by
    obtain ⟨x, rfl⟩ := (mem_parts_cosetFinpartition_iff H).mp hA
    rw [Measure.real, measure_vadd μ x (H : Set G), ← Measure.real,
      measureReal_subgroup_eq_inv_natCard H hH]
  rw [partitionEntropy_def, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_parts_cosetFinpartition H, Real.negMulLog, Real.log_inv]
  field_simp [hpos.ne']

/-- Exact Shannon entropy of the coset partition: `H_μ(cosetFinpartition H) = -log (μ.real H)`. -/
theorem partitionEntropy_cosetFinpartition_eq_neg_log_measureReal (H : AddSubgroup G)
    [Finite (G ⧸ H)] (hH : MeasurableSet (H : Set G)) :
    partitionEntropy μ (cosetFinpartition H) = -Real.log (μ.real (H : Set G)) := by
  rw [partitionEntropy_cosetFinpartition H hH, measureReal_subgroup_eq_inv_natCard H hH,
    Real.log_inv, neg_neg]
end InvariantMeasure
end CosetPartitions

/-! ### Part 3: Dynamical Refinements, Spanning, and Separated Cardinalities -/

section ExactCardAndRefinement
variable {G : Type*} [AddCommGroup G] [PseudoMetricSpace G] [IsUltrametricDist G]

/-- **Key algebraic identity**: the `n`-step dynamical refinement of the open-ball coset partition
equals the coset partition of `bowenBallAddSubgroup T hdist n hε`. -/
theorem dynamicalRefinement_cosetFinpartition [CompactSpace G] [IsTopologicalAddGroup G]
    (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (cosetFinpartition (ballAddSubgroup G hdist hε)).dynamicalRefinement T n =
      cosetFinpartition (bowenBallAddSubgroup T hdist n hε) := by
  induction n with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero, ← cosetFinpartition_top]
    exact cosetFinpartition_congr (bowenBallAddSubgroup_zero T hdist hε).symm
  | succ n ih =>
    let Hn := bowenBallAddSubgroup T hdist n hε
    have _ : Finite (G ⧸ Hn.comap T) := by
      let f : G →+ G ⧸ Hn := (QuotientAddGroup.mk' Hn).comp T
      have hker : ∀ x ∈ Hn.comap T, f x = 0 := fun x hx ↦
        (QuotientAddGroup.eq_zero_iff (T x)).mpr hx
      refine Finite.of_injective (QuotientAddGroup.lift (Hn.comap T) f hker) fun q₁ q₂ hq ↦ ?_
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      exact QuotientAddGroup.eq.mpr (show T (-x + y) ∈ Hn by
        simpa [map_add, map_neg] using QuotientAddGroup.eq.mp hq)
    have hsucc := bowenBallAddSubgroup_succ T hdist n hε
    have _ : Finite (G ⧸ (ballAddSubgroup G hdist hε ⊓ Hn.comap T)) := hsucc ▸ inferInstance
    rw [Finpartition.dynamicalRefinement_succ, ih, cosetFinpartition_preimage,
      cosetFinpartition_inf]
    exact cosetFinpartition_congr hsucc.symm

/-- Translation invariance of Bowen-ball measures:
`μ (bowenBall T n x ε) = μ (bowenBall T n 0 ε)`. -/
theorem measure_bowenBall_eq_center [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
    [μ.IsAddLeftInvariant] (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (n : ℕ) (x : G) {ε : ℝ} (hε : 0 < ε) : μ (bowenBall T n x ε) = μ (bowenBall T n 0 ε) := by
  rw [← vadd_coe_bowenBallAddSubgroup T hdist n hε x, measure_vadd, bowenBallAddSubgroup_def]

/-- Index–measure identity for Bowen balls:
`(Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) : ℝ≥0∞) * μ (bowenBall T n 0 ε) = 1`. -/
theorem natCard_quotient_bowenBall_mul_measure [CompactSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (hT : Continuous T) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) : ℝ≥0∞) * μ (bowenBall T n 0 ε) = 1 :=
  natCard_quotient_mul_measure_subgroup (bowenBallAddSubgroup T hdist n hε)
    (isOpen_bowenBallAddSubgroup T hdist hε hT n).measurableSet

/-- Strict positivity of real Haar measure of Bowen balls: `0 < μ.real (bowenBall T n 0 ε)`. -/
theorem measureReal_bowenBall_pos [CompactSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (hT : Continuous T) (n : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < μ.real (bowenBall T n 0 ε) :=
  measureReal_subgroup_pos (bowenBallAddSubgroup T hdist n hε)
    (isOpen_bowenBallAddSubgroup T hdist hε hT n).measurableSet

/-- Real index–measure identity for Bowen balls:
`(Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) : ℝ) = (μ.real (bowenBall T n 0 ε))⁻¹`. -/
theorem natCard_quotient_bowenBall_eq_inv_measureReal [CompactSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (hT : Continuous T) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) : ℝ) =
      (μ.real (bowenBall T n 0 ε))⁻¹ := by
  rw [← bowenBallAddSubgroup_def T hdist n hε, measureReal_subgroup_eq_inv_natCard _
    (isOpen_bowenBallAddSubgroup T hdist hε hT n).measurableSet, inv_inv]

/-- Exact Shannon entropy of the `n`-step dynamical refinement of the `ε`-ball coset partition:
`H_μ((cosetFinpartition (B(0, ε)))_T^{(n)}) = -Real.log (μ.real (bowenBall T n 0 ε))`. -/
theorem partitionEntropy_dynamicalRefinement_ball [CompactSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (hT : Continuous T) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    partitionEntropy μ
        ((cosetFinpartition (ballAddSubgroup G hdist hε)).dynamicalRefinement T n) =
      -Real.log (μ.real (bowenBall T n 0 ε)) := by
  rw [dynamicalRefinement_cosetFinpartition T hdist hε n,
    partitionEntropy_cosetFinpartition_eq_neg_log_measureReal _
      (isOpen_bowenBallAddSubgroup T hdist hε hT n).measurableSet, bowenBallAddSubgroup_def]

private lemma exists_finset_spanning_and_separated (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) [Finite (G ⧸ bowenBallAddSubgroup T hdist n hε)] :
    ∃ s : Finset G, s.card = Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) ∧
      IsMetricSpanning T Set.univ n ε s ∧ IsMetricSeparated T Set.univ n ε s := by
  classical
  let H := bowenBallAddSubgroup T hdist n hε
  have _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let out : G ⧸ H → G := Quotient.out
  have hout_inj : Function.Injective out := fun q₁ q₂ h ↦ by
    simpa [out] using congrArg (QuotientAddGroup.mk (s := H)) h
  refine ⟨Finset.univ.image out, ?_, fun y _ ↦ ?_, Set.subset_univ _, fun a ha b hb hab ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hout_inj, Finset.card_univ, Nat.card_eq_fintype_card]
  · refine ⟨out (QuotientAddGroup.mk y),
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨QuotientAddGroup.mk y, Finset.mem_univ _, rfl⟩), ?_⟩
    rw [← quotient_mk_eq_iff_mem_bowenBall T hdist n hε]
    exact (Quotient.out_eq (QuotientAddGroup.mk y : G ⧸ H)).symm
  · obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    by_contra! hlt
    have hmk := (quotient_mk_eq_iff_mem_bowenBall T hdist n hε (out q₂) (out q₁)).mpr hlt
    simp only [out, Quotient.out_eq] at hmk; exact hab (congrArg out hmk)

/-- **Exact spanning cardinality**: for a finite-index Bowen-ball subgroup,
`metricSpanMincard T Set.univ n ε = Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε)`. -/
theorem metricSpanMincard_eq_natCard_quotient (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) [Finite (G ⧸ bowenBallAddSubgroup T hdist n hε)] :
    metricSpanMincard T Set.univ n ε =
      (Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) : ℕ∞) := by
  classical
  let H := bowenBallAddSubgroup T hdist n hε; have _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  obtain ⟨s, hscard, hspan, _⟩ := exists_finset_spanning_and_separated T hdist n hε
  refine le_antisymm (hscard ▸ iInf₂_le s hspan) (le_iInf₂ fun t ht ↦ ?_)
  have hsurj : (Finset.univ : Finset (G ⧸ H)) ⊆ t.image (QuotientAddGroup.mk (s := H)) := by
    intro q _; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, hx, hyx⟩ := ht y (Set.mem_univ y)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx,
      ((quotient_mk_eq_iff_mem_bowenBall T hdist n hε x y).mpr hyx).symm⟩
  exact_mod_cast (show Nat.card (G ⧸ H) ≤ t.card by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact (Finset.card_le_card hsurj).trans Finset.card_image_le)

/-- **Exact separated cardinality**: for a finite-index Bowen-ball subgroup,
`metricSepMaxcard T Set.univ n ε = Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε)`. -/
theorem metricSepMaxcard_eq_natCard_quotient (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) [Finite (G ⧸ bowenBallAddSubgroup T hdist n hε)] :
    metricSepMaxcard T Set.univ n ε =
      (Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) : ℕ∞) := by
  classical
  let H := bowenBallAddSubgroup T hdist n hε; have _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  obtain ⟨s, hscard, _, hsep⟩ := exists_finset_spanning_and_separated T hdist n hε
  refine le_antisymm (iSup₂_le fun t ht ↦ ?_)
    (hscard ▸ le_iSup₂ (f := fun (u : Finset G) (_ : IsMetricSeparated T Set.univ n ε u) ↦
      (u.card : ℕ∞)) s hsep)
  have hinj : Set.InjOn (QuotientAddGroup.mk (s := H)) (t : Set G) := fun a ha b hb hmk ↦ by
    by_contra hab; obtain ⟨k, hk, hge⟩ := ht.2 ha hb hab
    exact (hge.trans_lt
      (((quotient_mk_eq_iff_mem_bowenBall T hdist n hε b a).mp hmk) k hk)).false
  exact_mod_cast (show t.card ≤ Nat.card (G ⧸ H) by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj)

/-- Spanning and separated cardinalities coincide exactly in an ultrametric group. -/
theorem metricSpanMincard_eq_metricSepMaxcard_of_ultrametric (T : G →+ G)
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) [Finite (G ⧸ bowenBallAddSubgroup T hdist n hε)] :
    metricSpanMincard T Set.univ n ε = metricSepMaxcard T Set.univ n ε :=
  (metricSpanMincard_eq_natCard_quotient T hdist n hε).trans
    (metricSepMaxcard_eq_natCard_quotient T hdist n hε).symm

/-- Exact spanning-cardinality / reciprocal Haar-measure identity in `ℝ≥0∞`:
`(metricSpanMincard T Set.univ n ε : ℝ≥0∞) = (μ (bowenBall T n 0 ε))⁻¹`. -/
theorem metricSpanMincard_coe_eq_inv_measure_bowenBall
    [CompactSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (T : G →+ G) (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (hT : Continuous T) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (metricSpanMincard T Set.univ n ε : ℝ≥0∞) = (μ (bowenBall T n 0 ε))⁻¹ := by
  rw [metricSpanMincard_eq_natCard_quotient T hdist n hε, ← bowenBallAddSubgroup_def T hdist n hε,
    measure_subgroup_eq_inv_natCard _ (isOpen_bowenBallAddSubgroup T hdist hε hT n).measurableSet,
    inv_inv]
  simp
end ExactCardAndRefinement

/-! ### Part 4: Convergence, Main Entropy Equality, and Bowen-Ball Evaluation -/

section MainEntropyTheorems
variable {G : Type*} [AddCommGroup G] [MetricSpace G] [IsUltrametricDist G]
  [CompactSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]

private lemma coe_dynamicalPartitionEntropy_le_ks {μ : Measure G} [IsProbabilityMeasure μ]
    {T : G →+ G} (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y) {ε : ℝ} (hε : 0 < ε) :
    (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε)) : EReal) ≤
      (kolmogorovSinaiEntropy T μ : EReal) := by
  have hnn := dynamicalPartitionEntropy_nonneg (μ := μ) T
    (cosetFinpartition (ballAddSubgroup G hdist hε))
  have hle : ENNReal.ofReal
      (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε))) ≤
      kolmogorovSinaiEntropy T μ :=
    le_iSup₂ (f := fun (P : Finpartition (Set.univ : Set G)) (_ : ∀ A ∈ P.parts, MeasurableSet A) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy T μ P))
      (cosetFinpartition (ballAddSubgroup G hdist hε)) fun _ hA ↦
        measurableSet_of_mem_cosetFinpartition (isOpen_ballAddSubgroup hdist hε).measurableSet hA
  rw [show (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε)) :
      EReal) = (ENNReal.ofReal (dynamicalPartitionEntropy T μ
        (cosetFinpartition (ballAddSubgroup G hdist hε))) : EReal) by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnn]]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle

variable {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {T : G →+ G}
  (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
  (hT_cont : Continuous T) (hT_surj : Function.Surjective T)
include hdist hT_cont hT_surj

/-- Fekete convergence of the Bowen-ball Haar-measure decay rate at fixed scale `ε > 0`. -/
theorem tendsto_neg_log_measureReal_bowenBall_div {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (-Real.log (μ.real (bowenBall T n 0 ε))) / (n : ℝ)) atTop
      (𝓝 (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε)))) := by
  have hmp : MeasurePreserving T μ μ := AddMonoidHom.measurePreserving hT_cont hT_surj rfl
  refine (hmp.tendsto_partitionEntropy_div fun _ hA ↦ measurableSet_of_mem_cosetFinpartition
    (isOpen_ballAddSubgroup hdist hε).measurableSet hA).congr fun n ↦ ?_
  rw [partitionEntropy_dynamicalRefinement_ball T hdist hT_cont n hε]

/-- Equivalent Fekete convergence for `Real.log (Nat.card (G ⧸ bowenBallAddSubgroup T n ε)) / n`. -/
theorem tendsto_log_natCard_bowenBallAddSubgroup_div {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      Real.log (Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) : ℝ) / (n : ℝ)) atTop
      (𝓝 (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε)))) := by
  refine (tendsto_neg_log_measureReal_bowenBall_div (μ := μ) hdist hT_cont hT_surj hε).congr
    fun n ↦ ?_
  rw [← bowenBallAddSubgroup_def T hdist n hε, measureReal_subgroup_eq_inv_natCard _
    (isOpen_bowenBallAddSubgroup T hdist hε hT_cont n).measurableSet, Real.log_inv, neg_neg]

private lemma tendsto_log_metricSpan_div_ereal {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ENNReal.log (metricSpanMincard T Set.univ n ε : ℝ≥0∞) / (n : EReal))
      atTop (𝓝 (dynamicalPartitionEntropy T μ
        (cosetFinpartition (ballAddSubgroup G hdist hε)) : EReal)) := by
  have ht := EReal.tendsto_coe.mpr
    (tendsto_log_natCard_bowenBallAddSubgroup_div (μ := μ) hdist hT_cont hT_surj hε)
  refine ht.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  have hpos : (0 : ℝ) < Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) :=
    Nat.cast_pos.mpr Nat.card_pos
  dsimp only [Function.comp_apply]
  rw [metricSpanMincard_eq_natCard_quotient T hdist n hε,
    show ((Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) : ℕ∞) : ℝ≥0∞) =
      ENNReal.ofReal (Nat.card (G ⧸ bowenBallAddSubgroup T hdist n hε) : ℝ) by simp,
    ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_natCast, ← EReal.coe_div]

/-- `expGrowthSup` of `metricSpanMincard` equals `dynamicalPartitionEntropy` of the `ε`-ball
coset partition. -/
theorem expGrowthSup_metricSpanMincard_eq_dynamicalPartitionEntropy {ε : ℝ} (hε : 0 < ε) :
    expGrowthSup (fun n ↦ (metricSpanMincard T Set.univ n ε : ℝ≥0∞)) =
      (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε)) : EReal) :=
  (tendsto_log_metricSpan_div_ereal (μ := μ) hdist hT_cont hT_surj hε).limsup_eq

/-- `expGrowthInf` of `metricSpanMincard` equals `dynamicalPartitionEntropy` of the `ε`-ball
coset partition. -/
theorem expGrowthInf_metricSpanMincard_eq_dynamicalPartitionEntropy {ε : ℝ} (hε : 0 < ε) :
    expGrowthInf (fun n ↦ (metricSpanMincard T Set.univ n ε : ℝ≥0∞)) =
      (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε)) : EReal) :=
  (tendsto_log_metricSpan_div_ereal (μ := μ) hdist hT_cont hT_surj hε).liminf_eq

/-- `expGrowthSup (n ↦ (μ (bowenBall T n 0 ε))⁻¹)` equals the scale-`ε` partition entropy. -/
theorem expGrowthSup_inv_measure_bowenBall_eq_dynamicalPartitionEntropy {ε : ℝ} (hε : 0 < ε) :
    expGrowthSup (fun n ↦ (μ (bowenBall T n 0 ε))⁻¹) =
      (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε)) : EReal) := by
  rw [← expGrowthSup_metricSpanMincard_eq_dynamicalPartitionEntropy
    (μ := μ) hdist hT_cont hT_surj hε]
  exact expGrowthSup_congr (Eventually.of_forall fun n ↦
    (metricSpanMincard_coe_eq_inv_measure_bowenBall T hdist hT_cont n hε).symm)

/-- `expGrowthInf (n ↦ (μ (bowenBall T n 0 ε))⁻¹)` equals the scale-`ε` partition entropy. -/
theorem expGrowthInf_inv_measure_bowenBall_eq_dynamicalPartitionEntropy {ε : ℝ} (hε : 0 < ε) :
    expGrowthInf (fun n ↦ (μ (bowenBall T n 0 ε))⁻¹) =
      (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε)) : EReal) := by
  rw [← expGrowthInf_metricSpanMincard_eq_dynamicalPartitionEntropy
    (μ := μ) hdist hT_cont hT_surj hε]
  exact expGrowthInf_congr (Eventually.of_forall fun n ↦
    (metricSpanMincard_coe_eq_inv_measure_bowenBall T hdist hT_cont n hε).symm)

/-- `limsup (-log (μ.real (bowenBall T n 0 ε)) / n)` in `EReal` equals the scale-`ε` entropy. -/
theorem limsup_neg_log_bowenBall_div_eq_dynamicalPartitionEntropy {ε : ℝ} (hε : 0 < ε) :
    limsup (fun n : ℕ ↦ ((-Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ) : ℝ) : EReal)) atTop =
      (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε)) : EReal) :=
  (EReal.tendsto_coe.mpr
    (tendsto_neg_log_measureReal_bowenBall_div (μ := μ) hdist hT_cont hT_surj hε)).limsup_eq

/-- `liminf (-log (μ.real (bowenBall T n 0 ε)) / n)` in `EReal` equals the scale-`ε` entropy. -/
theorem liminf_neg_log_bowenBall_div_eq_dynamicalPartitionEntropy {ε : ℝ} (hε : 0 < ε) :
    liminf (fun n : ℕ ↦ ((-Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ) : ℝ) : EReal)) atTop =
      (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε)) : EReal) :=
  (EReal.tendsto_coe.mpr
    (tendsto_neg_log_measureReal_bowenBall_div (μ := μ) hdist hT_cont hT_surj hε)).liminf_eq

/-- **Main Theorem**: for any continuous surjective endomorphism `T : G →+ G` of a compact abelian
ultrametric group `G` with a translation-invariant ultrametric and probability Haar measure `μ`,
`(kolmogorovSinaiEntropy T μ : EReal) = coverEntropy T Set.univ` (including when both are `⊤`). -/
theorem kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric :
    (kolmogorovSinaiEntropy T μ : EReal) = coverEntropy T Set.univ := by
  have hmp : MeasurePreserving T μ μ := AddMonoidHom.measurePreserving hT_cont hT_surj rfl
  refine le_antisymm (kolmogorovSinaiEntropy_le_coverEntropy_metric hT_cont hmp) ?_
  rw [coverEntropy_eq_sSup_metricSpan, sSup_image]; refine iSup₂_le fun ε hε ↦ ?_
  have hε' : 0 < ε := hε
  rw [expGrowthSup_metricSpanMincard_eq_dynamicalPartitionEntropy
    (μ := μ) hdist hT_cont hT_surj hε']
  exact coe_dynamicalPartitionEntropy_le_ks hdist hε'

/-- Upper and lower Bowen–Dinaburg topological entropies coincide for continuous surjective
endomorphisms of compact abelian ultrametric groups. -/
theorem coverEntropyInf_eq_coverEntropy_of_ultrametric :
    coverEntropyInf T Set.univ = coverEntropy T Set.univ := by
  let ν : Measure G := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_addHaarMeasure_top
  rw [coverEntropyInf_eq_sSup_metricSpan, coverEntropy_eq_sSup_metricSpan, sSup_image, sSup_image]
  refine biSup_congr fun ε hε ↦ ?_; have hε' : 0 < ε := hε
  rw [expGrowthInf_metricSpanMincard_eq_dynamicalPartitionEntropy
      (μ := ν) hdist hT_cont hT_surj hε',
    expGrowthSup_metricSpanMincard_eq_dynamicalPartitionEntropy
      (μ := ν) hdist hT_cont hT_surj hε']

/-- Kolmogorov–Sinai entropy in `ℝ≥0∞` is the exact supremum over `ε > 0` of the dynamical
partition entropies of the `ε`-ball coset partitions. -/
theorem kolmogorovSinaiEntropy_eq_iSup_cosetFinpartition :
    kolmogorovSinaiEntropy T μ =
      ⨆ (ε : ℝ) (hε : 0 < ε), ENNReal.ofReal
        (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε))) := by
  refine le_antisymm ?_ (iSup₂_le fun ε hε ↦ le_iSup₂
    (f := fun (P : Finpartition (Set.univ : Set G)) (_ : ∀ A ∈ P.parts, MeasurableSet A) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy T μ P))
    (cosetFinpartition (ballAddSubgroup G hdist hε)) fun _ hA ↦
      measurableSet_of_mem_cosetFinpartition (isOpen_ballAddSubgroup hdist hε).measurableSet hA)
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff,
    kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric (μ := μ) hdist hT_cont hT_surj,
    coverEntropy_eq_sSup_metricSpan, sSup_image]
  refine iSup₂_le fun ε hε ↦ ?_; have hε' : 0 < ε := hε
  rw [expGrowthSup_metricSpanMincard_eq_dynamicalPartitionEntropy
    (μ := μ) hdist hT_cont hT_surj hε']
  have hnn := dynamicalPartitionEntropy_nonneg (μ := μ) T
    (cosetFinpartition (ballAddSubgroup G hdist hε'))
  rw [show (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hε')) :
      EReal) = (ENNReal.ofReal (dynamicalPartitionEntropy T μ
        (cosetFinpartition (ballAddSubgroup G hdist hε'))) : EReal) by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnn]]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup₂
    (f := fun (r : ℝ) (hr : 0 < r) ↦ ENNReal.ofReal
      (dynamicalPartitionEntropy T μ (cosetFinpartition (ballAddSubgroup G hdist hr)))) ε hε')

/-- Right-hand limit as `ε → 0⁺` of `expGrowthSup (n ↦ (μ (bowenBall T n 0 ε))⁻¹)` equals
`(kolmogorovSinaiEntropy T μ : EReal)`. -/
theorem tendsto_expGrowthSup_inv_measure_bowenBall :
    Tendsto (fun ε : ℝ ↦ expGrowthSup fun n ↦ (μ (bowenBall T n 0 ε))⁻¹)
      (𝓝[>] 0) (𝓝 (kolmogorovSinaiEntropy T μ : EReal)) := by
  rw [kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric (μ := μ) hdist hT_cont hT_surj]
  refine (tendsto_metricSpan_coverEntropy T Set.univ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact expGrowthSup_congr (Eventually.of_forall fun n ↦
    metricSpanMincard_coe_eq_inv_measure_bowenBall T hdist hT_cont n hε)

/-- Right-hand limit as `ε → 0⁺` of `limsup (-log (μ.real (bowenBall T n 0 ε)) / n)` equals
`(kolmogorovSinaiEntropy T μ : EReal)`. -/
theorem tendsto_limsup_neg_log_bowenBall_div :
    Tendsto (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
      ((-Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ) : ℝ) : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (kolmogorovSinaiEntropy T μ : EReal)) := by
  rw [kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric (μ := μ) hdist hT_cont hT_surj]
  refine (tendsto_metricSpan_coverEntropy T Set.univ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [expGrowthSup_metricSpanMincard_eq_dynamicalPartitionEntropy (μ := μ) hdist hT_cont hT_surj hε,
    limsup_neg_log_bowenBall_div_eq_dynamicalPartitionEntropy (μ := μ) hdist hT_cont hT_surj hε]

/-- Right-hand limit as `ε → 0⁺` of `liminf (-log (μ.real (bowenBall T n 0 ε)) / n)` equals
`(kolmogorovSinaiEntropy T μ : EReal)`. -/
theorem tendsto_liminf_neg_log_bowenBall_div :
    Tendsto (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
      ((-Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ) : ℝ) : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (kolmogorovSinaiEntropy T μ : EReal)) := by
  rw [kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric (μ := μ) hdist hT_cont hT_surj]
  refine (tendsto_metricSpan_coverEntropy T Set.univ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [expGrowthSup_metricSpanMincard_eq_dynamicalPartitionEntropy (μ := μ) hdist hT_cont hT_surj hε,
    liminf_neg_log_bowenBall_div_eq_dynamicalPartitionEntropy (μ := μ) hdist hT_cont hT_surj hε]

/-! ### Part 5: Ergonomic Bowen-Ball Evaluation Criteria -/

/-- If `limsup (-log (μ.real (bowenBall T n 0 ε)) / n) → h` as `ε → 0⁺` (`0 ≤ h`), then
`kolmogorovSinaiEntropy T μ = ENNReal.ofReal h` and `coverEntropy T Set.univ = h`. -/
theorem entropies_eq_of_tendsto_limsup_bowenBall {h : ℝ} (hh : 0 ≤ h)
    (ht : Tendsto (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
      ((-Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ) : ℝ) : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (h : EReal))) :
    kolmogorovSinaiEntropy T μ = ENNReal.ofReal h ∧ coverEntropy T Set.univ = (h : EReal) := by
  have heq : (kolmogorovSinaiEntropy T μ : EReal) = (h : EReal) :=
    tendsto_nhds_unique (tendsto_limsup_neg_log_bowenBall_div (μ := μ) hdist hT_cont hT_surj) ht
  exact ⟨EReal.coe_ennreal_injective (by rw [heq, EReal.coe_ennreal_ofReal, max_eq_left hh]),
    (kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric
      (μ := μ) hdist hT_cont hT_surj).symm.trans heq⟩

/-- Upper entropy bound from frequent asymptotic Bowen-ball measure estimates on small scales. -/
theorem entropies_le_of_frequently_bowenBall_measure {h : ℝ}
    (h_upper : ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ᶠ n : ℕ in atTop,
      -Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ) ≤ h + δ) :
    (kolmogorovSinaiEntropy T μ : EReal) ≤ (h : EReal) ∧ coverEntropy T Set.univ ≤ (h : EReal) := by
  have htop : (kolmogorovSinaiEntropy T μ : EReal) ≤ (h : EReal) := by
    have hlt_add : ∀ δ > 0, (kolmogorovSinaiEntropy T μ : EReal) ≤ ((h + δ : ℝ) : EReal) := by
      intro δ hδ; obtain ⟨ε₀, hε₀, hbd⟩ := h_upper δ hδ
      refine le_of_tendsto (tendsto_limsup_neg_log_bowenBall_div (μ := μ) hdist hT_cont hT_surj) ?_
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      rw [limsup_neg_log_bowenBall_div_eq_dynamicalPartitionEntropy
        (μ := μ) hdist hT_cont hT_surj hε.1, EReal.coe_le_coe_iff]
      exact isClosed_Iic.mem_of_frequently_of_tendsto (hbd ε hε)
        (tendsto_neg_log_measureReal_bowenBall_div (μ := μ) hdist hT_cont hT_surj hε.1)
    by_contra! hgt; obtain ⟨q, hhq, hqlt⟩ := EReal.exists_between_coe_real hgt
    have hq_real : h < q := EReal.coe_lt_coe_iff.mp hhq
    exact ((hlt_add ((q - h) / 2) (half_pos (sub_pos.mpr hq_real))).trans_lt
      (EReal.coe_lt_coe_iff.mpr (by linarith))).not_gt hqlt
  exact ⟨htop,
    (kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric (μ := μ) hdist hT_cont hT_surj) ▸ htop⟩

/-- Lower entropy bound from frequent asymptotic Bowen-ball measure estimates. -/
theorem le_entropies_of_frequently_bowenBall_measure {h : ℝ}
    (h_lower : ∀ δ > 0, ∃ ε > 0, ∃ᶠ n : ℕ in atTop,
      h - δ ≤ -Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ)) :
    (h : EReal) ≤ (kolmogorovSinaiEntropy T μ : EReal) ∧ (h : EReal) ≤ coverEntropy T Set.univ := by
  have hlow : (h : EReal) ≤ (kolmogorovSinaiEntropy T μ : EReal) := by
    have hsub_le : ∀ δ > 0, ((h - δ : ℝ) : EReal) ≤ (kolmogorovSinaiEntropy T μ : EReal) := by
      intro δ hδ; obtain ⟨ε, hε, hbd⟩ := h_lower δ hδ
      exact (EReal.coe_le_coe_iff.mpr (isClosed_Ici.mem_of_frequently_of_tendsto hbd
        (tendsto_neg_log_measureReal_bowenBall_div (μ := μ) hdist hT_cont hT_surj hε))).trans
        (coe_dynamicalPartitionEntropy_le_ks (μ := μ) hdist hε)
    by_contra! hlt; obtain ⟨q, hqgt, hqh⟩ := EReal.exists_between_coe_real hlt
    have hq_real : q < h := EReal.coe_lt_coe_iff.mp hqh
    exact ((EReal.coe_lt_coe_iff.mpr (show q < h - (h - q) / 2 by linarith)).trans_le
      (hsub_le ((h - q) / 2) (half_pos (sub_pos.mpr hq_real)))).not_gt hqgt
  exact ⟨hlow,
    (kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric (μ := μ) hdist hT_cont hT_surj) ▸ hlow⟩

/-- **Two-sided Bowen-ball sandwich evaluation theorem**: eventual upper and lower Bowen-ball
Haar-measure bounds evaluate both `kolmogorovSinaiEntropy T μ` and `coverEntropy T Set.univ`. -/
theorem entropies_eq_of_bowenBall_measure_bounds {h : ℝ} (hh : 0 ≤ h)
    (h_upper : ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ᶠ n : ℕ in atTop,
      -Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ) ≤ h + δ)
    (h_lower : ∀ δ > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop,
      h - δ ≤ -Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ)) :
    kolmogorovSinaiEntropy T μ = ENNReal.ofReal h ∧ coverEntropy T Set.univ = (h : EReal) := by
  have hu := (entropies_le_of_frequently_bowenBall_measure (μ := μ) hdist hT_cont hT_surj
    fun δ hδ ↦ let ⟨ε₀, hε₀, hbd⟩ := h_upper δ hδ
      ⟨ε₀, hε₀, fun ε hε ↦ (hbd ε hε).frequently⟩).1
  have hl := (le_entropies_of_frequently_bowenBall_measure (μ := μ) hdist hT_cont hT_surj
    fun δ hδ ↦ let ⟨ε, hε, hbd⟩ := h_lower δ hδ; ⟨ε, hε, hbd.frequently⟩).1
  have heq : (kolmogorovSinaiEntropy T μ : EReal) = (h : EReal) := le_antisymm hu hl
  exact ⟨EReal.coe_ennreal_injective (by rw [heq, EReal.coe_ennreal_ofReal, max_eq_left hh]),
    (kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric
      (μ := μ) hdist hT_cont hT_surj).symm.trans heq⟩

/-- Constant small-scale limit evaluation: if `-Real.log (μ.real (bowenBall T n 0 ε)) / n → h`
for every `ε ∈ Set.Ioo 0 ε₀` (`0 ≤ h`, `0 < ε₀`), then `kolmogorovSinaiEntropy T μ = .ofReal h`
and `coverEntropy T Set.univ = h`. -/
theorem entropies_eq_of_tendsto_bowenBall_eventually {h : ℝ} (hh : 0 ≤ h) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (ht : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      Tendsto (fun n : ℕ ↦ -Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ)) atTop (𝓝 h)) :
    kolmogorovSinaiEntropy T μ = ENNReal.ofReal h ∧ coverEntropy T Set.univ = (h : EReal) := by
  refine entropies_eq_of_tendsto_limsup_bowenBall (μ := μ) hdist hT_cont hT_surj hh
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  exact (EReal.tendsto_coe.mpr (ht ε hε)).limsup_eq.symm
end MainEntropyTheorems

/-! ### Part 6: Nontrivial Witnesses (Zero Entropy and Positive Entropy) -/

section Witnesses

/-- Non-vacuity witness with zero entropy: the identity endomorphism on `ZMod 2` equipped with the
discrete translation-invariant ultrametric and normalized Haar probability measure has
`kolmogorovSinaiEntropy = 0` and `coverEntropy = 0`. -/
theorem exists_nontrivial_ultrametric_group_entropy_eq_zero :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : MetricSpace G) (_ : IsUltrametricDist G)
      (_ : CompactSpace G) (_ : IsTopologicalAddGroup G) (_ : Nontrivial G)
      (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsAddHaarMeasure) (_ : IsProbabilityMeasure μ) (T : G →+ G),
      (∀ x y z : G, dist (x + z) (y + z) = dist x y) ∧ Continuous T ∧ Function.Surjective T ∧
      kolmogorovSinaiEntropy T μ = 0 ∧ coverEntropy T Set.univ = 0 := by
  let d : ZMod 2 → ZMod 2 → ℝ := fun x y ↦ if x = y then 0 else 1
  have hd_nn : ∀ x y, 0 ≤ d x y := fun x y ↦ by by_cases h : x = y <;> simp [d, h]
  have hd_ultra : ∀ x y z, d x z ≤ max (d x y) (d y z) := fun x y z ↦ by
    by_cases hxz : x = z
    · subst hxz; simp only [d, ↓reduceIte]; exact le_max_of_le_left (hd_nn x y)
    · by_cases hxy : x = y
      · subst hxy; simp [d, hxz]
      · simp [d, hxz, hxy]
  let _ : TopologicalSpace (ZMod 2) := ⊥; have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  let _ : MetricSpace (ZMod 2) := MetricSpace.ofDistTopology d (fun x ↦ by simp [d])
    (fun x y ↦ by by_cases h : x = y <;> simp [d, h, eq_comm])
    (fun x y z ↦ (hd_ultra x y z).trans (max_le_add_of_nonneg (hd_nn x y) (hd_nn y z)))
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
      by_cases hxy : x = y
      · exact hxy ▸ hx
      · simp [d, hxy] at hy; linarith⟩, fun _ ↦ trivial⟩)
    (fun x y h ↦ by by_contra hne; simp [d, hne] at h)
  have _ : IsUltrametricDist (ZMod 2) := ⟨hd_ultra⟩
  have _ : ContinuousAdd (ZMod 2) := ⟨continuous_of_discreteTopology⟩
  have _ : ContinuousNeg (ZMod 2) := ⟨continuous_of_discreteTopology⟩
  have _ : IsTopologicalAddGroup (ZMod 2) := ⟨⟩
  have _ : CompactSpace (ZMod 2) := Finite.compactSpace
  let _ : MeasurableSpace (ZMod 2) := borel (ZMod 2)
  have _ : BorelSpace (ZMod 2) := ⟨rfl⟩
  let μ : Measure (ZMod 2) :=
    Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (ZMod 2))
  have hProb : IsProbabilityMeasure μ := isProbabilityMeasure_addHaarMeasure_top
  have hdist : ∀ x y z : ZMod 2, dist (x + z) (y + z) = dist x y := fun x y z ↦ by
    change d (x + z) (y + z) = d x y; by_cases h : x = y <;> simp [d, h]
  have hks : kolmogorovSinaiEntropy (AddMonoidHom.id (ZMod 2)) μ = 0 := kolmogorovSinaiEntropy_id
  have hcov : coverEntropy (AddMonoidHom.id (ZMod 2)) Set.univ = 0 := by
    rw [← kolmogorovSinaiEntropy_eq_coverEntropy_of_ultrametric (μ := μ) hdist continuous_id
      Function.surjective_id, hks]; rfl
  exact ⟨ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, μ, inferInstance, hProb,
    AddMonoidHom.id (ZMod 2), hdist, continuous_id, Function.surjective_id, hks, hcov⟩

/-- Non-vacuity witness with strictly positive entropy: the one-sided left shift on `ℕ → ZMod 2`
equipped with the Cantor ultrametric `dist x y = (1 / 2) ^ firstDiff x y` and normalized Haar
probability measure satisfies `kolmogorovSinaiEntropy = ENNReal.ofReal (Real.log 2)` and
`coverEntropy = Real.log 2`. -/
theorem exists_nontrivial_ultrametric_group_entropy_pos :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : MetricSpace G) (_ : IsUltrametricDist G)
      (_ : CompactSpace G) (_ : IsTopologicalAddGroup G) (_ : Nontrivial G)
      (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsAddHaarMeasure) (_ : IsProbabilityMeasure μ) (T : G →+ G),
      (∀ x y z : G, dist (x + z) (y + z) = dist x y) ∧ Continuous T ∧ Function.Surjective T ∧
      kolmogorovSinaiEntropy T μ = ENNReal.ofReal (Real.log 2) ∧
      coverEntropy T Set.univ = (Real.log 2 : EReal) ∧ 0 < kolmogorovSinaiEntropy T μ := by
  let _ : TopologicalSpace (ZMod 2) := ⊥; have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  let _ : MetricSpace (ℕ → ZMod 2) := PiNat.metricSpace
  have _ : IsUltrametricDist (ℕ → ZMod 2) := ⟨PiNat.dist_triangle_nonarch⟩
  have _ : ContinuousAdd (ZMod 2) := ⟨continuous_of_discreteTopology⟩
  have _ : ContinuousNeg (ZMod 2) := ⟨continuous_of_discreteTopology⟩
  have _ : IsTopologicalAddGroup (ZMod 2) := ⟨⟩
  have _ : CompactSpace (ZMod 2) := Finite.compactSpace
  have _ : Nontrivial (ℕ → ZMod 2) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩
  let _ : MeasurableSpace (ℕ → ZMod 2) := borel (ℕ → ZMod 2)
  have _ : BorelSpace (ℕ → ZMod 2) := ⟨rfl⟩
  let μ : Measure (ℕ → ZMod 2) :=
    Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (ℕ → ZMod 2))
  have hProb : IsProbabilityMeasure μ := isProbabilityMeasure_addHaarMeasure_top
  have hdist : ∀ x y z : ℕ → ZMod 2, dist (x + z) (y + z) = dist x y := fun x y z ↦ by
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x + z ≠ y + z := fun h ↦ hxy (add_right_cancel h)
      have hfd : PiNat.firstDiff (x + z) (y + z) = PiNat.firstDiff x y := by
        refine le_antisymm ?_ ?_
        · by_contra! hlt
          have heq : x (PiNat.firstDiff x y) + z (PiNat.firstDiff x y) =
              y (PiNat.firstDiff x y) + z (PiNat.firstDiff x y) :=
            PiNat.apply_eq_of_lt_firstDiff hlt
          exact PiNat.apply_firstDiff_ne hxy (add_right_cancel heq)
        · by_contra! hlt
          exact PiNat.apply_firstDiff_ne hne (by simp [PiNat.apply_eq_of_lt_firstDiff hlt])
      rw [show dist (x + z) (y + z) = (1 / 2 : ℝ) ^ PiNat.firstDiff (x + z) (y + z) from
          PiNat.dist_eq_of_ne hne,
        show dist x y = (1 / 2 : ℝ) ^ PiNat.firstDiff x y from PiNat.dist_eq_of_ne hxy, hfd]
  let T : (ℕ → ZMod 2) →+ (ℕ → ZMod 2) :=
    { toFun := fun x n ↦ x (n + 1), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hT_cont : Continuous T := continuous_pi fun n ↦ continuous_apply (n + 1)
  have hT_surj : Function.Surjective T := fun y ↦
    ⟨fun k ↦ match k with | 0 => 0 | k + 1 => y k, funext fun _ ↦ rfl⟩
  have hT_iter : ∀ (k : ℕ) (x : ℕ → ZMod 2) (i : ℕ), T^[k] x i = x (i + k) := fun k ↦ by
    induction k with
    | zero => intro x i; simp
    | succ k ih => intro x i; rw [Function.iterate_succ_apply',
        show T (T^[k] x) i = T^[k] x (i + 1) from rfl, ih]; congr 1; omega
  have h_eval : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ -Real.log (μ.real (bowenBall T n 0 ε)) / (n : ℝ))
        atTop (𝓝 (Real.log 2)) := by
    intro ε hε; classical
    have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < ε := exists_pow_lt_of_lt_one hε.1 (by norm_num)
    let m : ℕ := Nat.find hex; have hm_lt : (1 / 2 : ℝ) ^ m < ε := Nat.find_spec hex
    have hm_pos : 1 ≤ m := by
      by_contra! hm0; have h1 : (1 : ℝ) < ε := by simpa [show m = 0 by omega] using hm_lt
      linarith [hε.2]
    have hm_prev : ε ≤ (1 / 2 : ℝ) ^ (m - 1) := by
      by_contra! hlt; exact Nat.find_min hex (show m - 1 < m by omega) hlt
    have hball_iff : ∀ x : ℕ → ZMod 2, dist x 0 < ε ↔ ∀ i < m, x i = 0 := fun x ↦ by
      refine ⟨fun hx i hi ↦ ?_, fun hx ↦ ?_⟩
      · by_cases hx0 : x = 0
        · simp [hx0]
        · have hdist_eq : dist x 0 = (1 / 2 : ℝ) ^ PiNat.firstDiff x 0 := PiNat.dist_eq_of_ne hx0
          have hfd : m - 1 < PiNat.firstDiff x 0 := by
            by_contra! hle
            linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hle,
              hdist_eq ▸ hx, hm_prev]
          exact PiNat.apply_eq_of_lt_firstDiff (show i < PiNat.firstDiff x 0 by omega)
      · by_cases hx0 : x = 0
        · simp [hx0, hε.1]
        · have hle : m ≤ PiNat.firstDiff x 0 := by
            by_contra! hlt; exact PiNat.apply_firstDiff_ne hx0 (hx _ hlt)
          exact ((PiNat.dist_eq_of_ne hx0).trans_le
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)).trans_lt hm_lt
    have hcard_eq : ∀ n : ℕ, 1 ≤ n →
        Nat.card ((ℕ → ZMod 2) ⧸ bowenBallAddSubgroup T hdist n hε.1) = 2 ^ (n + m - 1) := by
      intro n hn
      let φ : (ℕ → ZMod 2) →+ (Fin (n + m - 1) → ZMod 2) :=
        { toFun := fun x j ↦ x j.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have hφ_surj : Function.Surjective φ := fun w ↦
        ⟨fun i ↦ if hi : i < n + m - 1 then w ⟨i, hi⟩ else 0, funext fun j ↦ by simp [φ, j.isLt]⟩
      have hker : φ.ker = bowenBallAddSubgroup T hdist n hε.1 := by
        ext x; simp only [AddMonoidHom.mem_ker, funext_iff, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Pi.zero_apply, mem_bowenBallAddSubgroup_iff, hball_iff, hT_iter]
        refine ⟨fun hx k hk i hi ↦ hx ⟨i + k, by omega⟩, fun hx j ↦ ?_⟩
        rcases lt_or_ge j.val n with hj | hj
        · simpa using hx j.val hj 0 (by omega)
        · simpa [show j.val - (n - 1) + (n - 1) = j.val by omega] using
            hx (n - 1) (by omega) (j.val - (n - 1)) (by omega)
      have hequiv := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)
      rw [Nat.card_congr hequiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
    have hrat : Tendsto (fun n : ℕ ↦ ((n + m - 1 : ℕ) : ℝ) / (n : ℝ) * Real.log 2)
        atTop (𝓝 (Real.log 2)) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 + ((m - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      have h2 : Tendsto (fun n : ℕ ↦ ((n + m - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
        h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
          dsimp only; rw [show n + m - 1 = n + (m - 1) by omega, Nat.cast_add, add_div,
            div_self (Nat.cast_ne_zero.mpr (by omega))])
      simpa only [one_mul] using h2.mul_const (Real.log 2)
    refine hrat.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only; rw [← bowenBallAddSubgroup_def T hdist n hε.1,
        measureReal_subgroup_eq_inv_natCard _
          (isOpen_bowenBallAddSubgroup T hdist hε.1 hT_cont n).measurableSet,
        hcard_eq n hn, Real.log_inv, neg_neg, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        mul_div_right_comm])
  obtain ⟨hks, hcov⟩ := entropies_eq_of_tendsto_bowenBall_eventually
    (μ := μ) hdist hT_cont hT_surj (Real.log_nonneg one_le_two) zero_lt_one h_eval
  exact ⟨ℕ → ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, μ, inferInstance, hProb, T,
    hdist, hT_cont, hT_surj, hks, hcov, hks ▸ ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)⟩

end Witnesses

end Dynamics
