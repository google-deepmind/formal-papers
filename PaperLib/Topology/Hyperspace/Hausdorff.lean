module

public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.Hyperspace.HitMissTopology
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Excess Quasipseudometrics, Hausdorff Hypertopologies, and Vietoris Comparisons

This module develops the asymmetric extended excess `Metric.excess`, a general quasi-emetric
topology constructor `TopologicalSpace.ofQuasiEMetric`, the lower/upper/full Hausdorff
hypertopologies on `TopologicalSpace.NonemptyCloseds X` ($\mathrm{CL}(X)$) and
`TopologicalSpace.NonemptyCompacts X` ($\mathcal{K}(X)$), Hausdorff hypertopologies and pushforward
maps on the canonical closed-bounded hyperspace `Metric.ClosedBoundeds X` (aliased as
`Metric.BoundedCloseds X`, $\mathrm{BC}(X)$) from `PaperLib.Topology.FixedPoint.Nadler`, and the
five Vietoris–Hausdorff comparison theorems.

## Main declarations

- `Metric.excess`, `TopologicalSpace.ofQuasiEMetric`,
  `TopologicalSpace.NonemptyCloseds.lowerHausdorff`,
  `TopologicalSpace.NonemptyCloseds.upperHausdorff`,
  `TopologicalSpace.NonemptyCloseds.hausdorff`,
  `TopologicalSpace.NonemptyCompacts.lowerHausdorff`,
  `TopologicalSpace.NonemptyCompacts.upperHausdorff`,
  `TopologicalSpace.NonemptyCompacts.hausdorff`: extended excess $e(A, B)$, general
  quasi-emetric topology constructor, and lower/upper/full Hausdorff hypertopologies.
- `Metric.BoundedCloseds`, `Metric.BoundedCloseds.map`,
  `Metric.BoundedCloseds.lowerHausdorff`, `Metric.BoundedCloseds.upperHausdorff`,
  `Metric.BoundedCloseds.hausdorff`, `Metric.BoundedCloseds.topologicalSpace_eq_hausdorff`:
  nonempty closed bounded subsets $\mathrm{BC}(X)$ (aliased to `Metric.ClosedBoundeds X`) with
  split Hausdorff topologies and identification with the Hausdorff metric topology.
- `TopologicalSpace.NonemptyCloseds.lowerHausdorff_le_lowerVietoris`,
  `TopologicalSpace.NonemptyCloseds.upperVietoris_le_upperHausdorff`,
  `TopologicalSpace.NonemptyCompacts.lowerHausdorff_eq_lowerVietoris`,
  `TopologicalSpace.NonemptyCompacts.upperHausdorff_eq_upperVietoris`,
  `TopologicalSpace.NonemptyCompacts.hausdorff_eq_vietoris`: the five comparison relations
  between Vietoris and Hausdorff topologies on $\mathrm{CL}(X)$ and $\mathcal{K}(X)$.
- `Metric.BoundedCloseds.nontrivial_real`, `Metric.excess_unitInterval_twoPoint_real`: concrete
  nontriviality and evaluation witnesses on `ℝ`.

## References

* Victor Donjuán, Natalia Jonard-Pérez, Ananda López-Poo, *Some notes on induced functions and
  group actions on hyperspaces*, arXiv:2104.12904 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal Topology

/-! ### Part 1: Excess, Quasi-Emetric Topologies, and Hausdorff Topologies -/

namespace Metric

section Excess
variable {X : Type*} [PseudoEMetricSpace X]

/-- The **excess** of a set `A` over `B` in a pseudo-emetric space:
$e(A, B) = \sup_{a \in A} \mathrm{infEDist}(a, B) \in [0, \infty]$. -/
@[expose] noncomputable def excess (A B : Set X) : ℝ≥0∞ := ⨆ a ∈ A, Metric.infEDist a B

/-- Definitional unfolding of `Metric.excess`. -/
theorem excess_def (A B : Set X) : excess A B = ⨆ a ∈ A, Metric.infEDist a B := rfl

@[simp, grind =] theorem excess_self (A : Set X) : excess A A = 0 := by
  simp only [excess, ENNReal.iSup_eq_zero]
  exact fun _ ha ↦ Metric.infEDist_zero_of_mem ha

@[simp, grind =] theorem excess_empty_left (B : Set X) : excess ∅ B = 0 := by simp [excess]

/-- Upper bound characterization of `Metric.excess`. -/
theorem excess_le_iff {A B : Set X} {r : ℝ≥0∞} :
    excess A B ≤ r ↔ ∀ a ∈ A, Metric.infEDist a B ≤ r := by simp [excess]

/-- Pointwise bound by `Metric.excess`. -/
theorem infEDist_le_excess {a : X} {A B : Set X} (ha : a ∈ A) :
    Metric.infEDist a B ≤ excess A B := by
  rw [excess]
  exact le_iSup₂ (f := fun a _ ↦ Metric.infEDist a B) a ha

/-- Strict upper bound implication for `Metric.excess`. -/
theorem infEDist_lt_of_excess_lt {a : X} {A B : Set X} {r : ℝ≥0∞}
    (ha : a ∈ A) (h : excess A B < r) : Metric.infEDist a B < r :=
  (infEDist_le_excess ha).trans_lt h

/-- Characterization of `excess A B < r` via existence of a strictly smaller uniform bound. -/
theorem excess_lt_iff {A B : Set X} {r : ℝ≥0∞} :
    excess A B < r ↔ ∃ t < r, ∀ a ∈ A, Metric.infEDist a B ≤ t :=
  ⟨fun h ↦ ⟨excess A B, h, fun _ ha ↦ infEDist_le_excess ha⟩,
   fun ⟨_, htr, ht⟩ ↦ (excess_le_iff.mpr ht).trans_lt htr⟩

/-- Monotonicity of `Metric.excess` in the first argument and antitonicity in the second. -/
theorem excess_mono {A₁ A₂ B₁ B₂ : Set X} (hA : A₁ ⊆ A₂) (hB : B₂ ⊆ B₁) :
    excess A₁ B₁ ≤ excess A₂ B₂ :=
  excess_le_iff.mpr fun _ ha ↦ (Metric.infEDist_anti hB).trans (infEDist_le_excess (hA ha))

/-- Replacing the second argument by its closure does not change `Metric.excess`. -/
@[simp, grind =] theorem excess_closure_right (A B : Set X) :
    excess A (closure B) = excess A B := by simp only [excess, Metric.infEDist_closure]

/-- Replacing the first argument by its closure does not change `Metric.excess`. -/
@[simp, grind =] theorem excess_closure_left (A B : Set X) :
    excess (closure A) B = excess A B := by
  refine le_antisymm ?_ (excess_mono subset_closure Subset.rfl)
  rw [excess_le_iff]
  intro x hx
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨a, haA, hax⟩ := EMetric.mem_closure_iff.mp hx (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε)
  calc Metric.infEDist x B ≤ Metric.infEDist a B + edist x a :=
      Metric.infEDist_le_infEDist_add_edist
    _ ≤ excess A B + ε := add_le_add (infEDist_le_excess haA) hax.le

/-- Replacing both arguments by their closures does not change `Metric.excess`. -/
theorem excess_closure (A B : Set X) :
    excess (closure A) (closure B) = excess A B := by
  rw [excess_closure_left, excess_closure_right]

/-- Triangle inequality for `Metric.excess`. -/
theorem excess_triangle (A B C : Set X) : excess A C ≤ excess A B + excess B C := by
  rw [excess_le_iff]
  intro a ha
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hε' : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.mpr hε
  have ha_lt : Metric.infEDist a B < excess A B + ε :=
    lt_of_le_of_lt (infEDist_le_excess ha)
      (ENNReal.lt_add_right (lt_of_le_of_lt le_self_add htop).ne hε'.ne')
  obtain ⟨b, hbB, hab⟩ := Metric.infEDist_lt_iff.mp ha_lt
  calc Metric.infEDist a C ≤ Metric.infEDist b C + edist a b :=
      Metric.infEDist_le_infEDist_add_edist
    _ ≤ excess B C + (excess A B + ε) := add_le_add (infEDist_le_excess hbB) hab.le
    _ = excess A B + excess B C + ε := by ac_rfl

/-- `Metric.hausdorffEDist` is the maximum of `excess A B` and `excess B A`. -/
theorem hausdorffEDist_eq_max_excess (A B : Set X) :
    Metric.hausdorffEDist A B = max (excess A B) (excess B A) := by
  refine le_antisymm ?_ ?_
  · exact Metric.hausdorffEDist_le_of_infEDist
      (fun a ha ↦ (infEDist_le_excess ha).trans (le_max_left _ _))
      (fun b hb ↦ (infEDist_le_excess hb).trans (le_max_right _ _))
  · exact max_le (excess_le_iff.mpr fun _ ha ↦ Metric.infEDist_le_hausdorffEDist_of_mem ha)
      (excess_le_iff.mpr fun _ hb ↦ by
        rw [Metric.hausdorffEDist_comm]; exact Metric.infEDist_le_hausdorffEDist_of_mem hb)

/-- `excess A B` is bounded above by `Metric.hausdorffEDist A B`. -/
theorem excess_le_hausdorffEDist (A B : Set X) : excess A B ≤ Metric.hausdorffEDist A B := by
  rw [hausdorffEDist_eq_max_excess]; exact le_max_left _ _

/-- `excess B A` is bounded above by `Metric.hausdorffEDist A B`. -/
theorem excess_swap_le_hausdorffEDist (A B : Set X) : excess B A ≤ Metric.hausdorffEDist A B := by
  rw [hausdorffEDist_eq_max_excess]; exact le_max_right _ _

/-- Zero-excess characterization: `excess A B = 0 ↔ A ⊆ closure B`. -/
theorem excess_eq_zero_iff {A B : Set X} : excess A B = 0 ↔ A ⊆ closure B := by
  simp only [excess, ENNReal.iSup_eq_zero, ← Metric.mem_closure_iff_infEDist_zero, Set.subset_def]

end Excess

section ExcessPseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

/-- Thickening characterization of `Metric.excess` in a pseudometric space. -/
theorem excess_eq_iInf_thickening (A B : Set X) :
    excess A B = ⨅ (t : ℝ) (_ : 0 < t) (_ : A ⊆ Metric.thickening t B), ENNReal.ofReal t := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun t _ ↦ le_iInf fun hsub ↦ excess_le_iff.mpr fun a ha ↦ ?_
    exact (Metric.mem_thickening_iff_infEDist_lt.mp (hsub ha)).le
  · refine le_of_forall_gt fun r hr ↦ ?_
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr with ⟨t, _, ht_pos_ofReal, htr⟩
    have ht_pos : 0 < t := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le ht_pos_ofReal)
    have hsub : A ⊆ Metric.thickening t B := fun a ha ↦
      Metric.mem_thickening_iff_infEDist_lt.mpr ((infEDist_le_excess ha).trans_lt ht_pos_ofReal)
    exact (iInf₂_le_of_le t ht_pos (iInf_le_of_le hsub le_rfl)).trans_lt htr

end ExcessPseudoMetric

end Metric

namespace TopologicalSpace

section QuasiEMetric

/-- Topology generated by an extended quasi-pseudometric `q : α → α → ℝ≥0∞` satisfying
`q x x = 0` and the triangle inequality `q x z ≤ q x y + q y z`. -/
@[expose, instance_reducible]
def ofQuasiEMetric {α : Type*} (q : α → α → ℝ≥0∞)
    (_ : ∀ x, q x x = 0) (_ : ∀ x y z, q x z ≤ q x y + q y z) :
    TopologicalSpace α where
  IsOpen U := ∀ x ∈ U, ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ y, q x y < ε → y ∈ U
  isOpen_univ _ _ := ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨ε₁, hε₁, hU₁⟩ := hU x hx.1
    obtain ⟨ε₂, hε₂, hV₂⟩ := hV x hx.2
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy ↦
      ⟨hU₁ y (hy.trans_le (min_le_left _ _)), hV₂ y (hy.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨U, hUS, hxU⟩ := hx; obtain ⟨ε, hε, hUε⟩ := hS U hUS x hxU
    exact ⟨ε, hε, fun y hy ↦ Set.mem_sUnion_of_mem (hUε y hy) hUS⟩

/-- Characterization of open sets in `TopologicalSpace.ofQuasiEMetric`. -/
theorem isOpen_ofQuasiEMetric_iff {α : Type*} {q : α → α → ℝ≥0∞}
    (q_self : ∀ x, q x x = 0) (q_tri : ∀ x y z, q x z ≤ q x y + q y z) {U : Set α} :
    @IsOpen α (ofQuasiEMetric q q_self q_tri) U ↔
      ∀ x ∈ U, ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ y, q x y < ε → y ∈ U := Iff.rfl

/-- Forward open balls `{y | q x y < ε}` are open in `TopologicalSpace.ofQuasiEMetric`. -/
theorem isOpen_ball_ofQuasiEMetric {α : Type*} {q : α → α → ℝ≥0∞}
    (q_self : ∀ x, q x x = 0) (q_tri : ∀ x y z, q x z ≤ q x y + q y z)
    (x : α) (ε : ℝ≥0∞) :
    @IsOpen α (ofQuasiEMetric q q_self q_tri) {y | q x y < ε} := by
  rw [isOpen_ofQuasiEMetric_iff]
  intro y hy
  refine ⟨ε - q x y, tsub_pos_iff_lt.mpr hy, fun z hz ↦ (q_tri x y z).trans_lt ?_⟩
  exact lt_of_lt_of_le (ENNReal.add_lt_add_left hy.ne_top hz) (add_tsub_cancel_of_le hy.le).le

/-- Characterization of neighborhoods in `TopologicalSpace.ofQuasiEMetric`. -/
theorem mem_nhds_ofQuasiEMetric_iff {α : Type*} {q : α → α → ℝ≥0∞}
    (q_self : ∀ x, q x x = 0) (q_tri : ∀ x y z, q x z ≤ q x y + q y z)
    {x : α} {N : Set α} :
    N ∈ @nhds α (ofQuasiEMetric q q_self q_tri) x ↔
      ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ y, q x y < ε → y ∈ N := by
  let t : TopologicalSpace α := ofQuasiEMetric q q_self q_tri
  constructor
  · intro hN
    obtain ⟨U, hUN, hUopen, hxU⟩ := (@_root_.mem_nhds_iff α t x N).mp hN
    obtain ⟨ε, hε, hUε⟩ := (isOpen_ofQuasiEMetric_iff q_self q_tri).mp hUopen x hxU
    exact ⟨ε, hε, fun y hy ↦ hUN (hUε y hy)⟩
  · rintro ⟨ε, hε, hNε⟩
    refine (@_root_.mem_nhds_iff α t x N).mpr
      ⟨{y | q x y < ε}, hNε, isOpen_ball_ofQuasiEMetric q_self q_tri x ε, ?_⟩
    change q x x < ε; rwa [q_self]

/-- Continuity criterion into `TopologicalSpace.ofQuasiEMetric`. -/
theorem continuous_ofQuasiEMetric_iff {α β : Type*} [TopologicalSpace α] {q : β → β → ℝ≥0∞}
    (q_self : ∀ x, q x x = 0) (q_tri : ∀ x y z, q x z ≤ q x y + q y z) {f : α → β} :
    Continuous[‹TopologicalSpace α›, ofQuasiEMetric q q_self q_tri] f ↔
      ∀ a : α, ∀ ε > 0, ∀ᶠ x in 𝓝 a, q (f a) (f x) < ε := by
  let t : TopologicalSpace β := ofQuasiEMetric q q_self q_tri
  rw [@continuous_iff_continuousAt α β _ t]
  refine forall_congr' fun a ↦ ?_
  rw [ContinuousAt.eq_1, tendsto_def]
  exact ⟨fun h ε hε ↦ h {y | q (f a) y < ε}
      ((mem_nhds_ofQuasiEMetric_iff q_self q_tri).mpr ⟨ε, hε, fun _ hq ↦ hq⟩),
    fun h N hN ↦ let ⟨ε, hε, hNε⟩ := (mem_nhds_ofQuasiEMetric_iff q_self q_tri).mp hN
      (h ε hε).mono fun _ hx ↦ hNε _ hx⟩

/-- Pullback of `ofQuasiEMetric` along a map equals `ofQuasiEMetric` of the pulled-back
quasi-emetric. -/
theorem induced_ofQuasiEMetric {α β : Type*} {q : β → β → ℝ≥0∞}
    (q_self : ∀ x, q x x = 0) (q_tri : ∀ x y z, q x z ≤ q x y + q y z) (f : α → β) :
    (ofQuasiEMetric q q_self q_tri).induced f =
      ofQuasiEMetric (fun x y ↦ q (f x) (f y)) (fun x ↦ q_self (f x))
        (fun x y z ↦ q_tri (f x) (f y) (f z)) := by
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  let tβ : TopologicalSpace β := ofQuasiEMetric q q_self q_tri
  rw [@isOpen_induced_iff _ _ tβ, isOpen_ofQuasiEMetric_iff]
  constructor
  · rintro ⟨V, hV, rfl⟩ x hx
    obtain ⟨ε, hε, hVε⟩ := (isOpen_ofQuasiEMetric_iff q_self q_tri).mp hV (f x) hx
    exact ⟨ε, hε, fun y hy ↦ hVε (f y) hy⟩
  · intro hU
    let idx (x : U) := {ε : ℝ≥0∞ // 0 < ε ∧ ∀ y, q (f x.val) (f y) < ε → y ∈ U}
    refine ⟨⋃ (x : U) (ε : idx x), {z | q (f x.val) z < ε.val},
      @isOpen_iUnion _ _ tβ _ fun x ↦ @isOpen_iUnion _ _ tβ _ fun ε ↦
        isOpen_ball_ofQuasiEMetric q_self q_tri (f x.val) ε.val, ?_⟩
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ε, hxy⟩ ↦ ε.property.2 x hxy, fun hxU ↦
      let ⟨ε, hε, hsub⟩ := hU x hxU; ⟨⟨x, hxU⟩, ⟨ε, hε, hsub⟩, by simpa only [q_self] using hε⟩⟩

end QuasiEMetric

private lemma inf_ofQuasiEMetric_eq_hausdorff {α : Type*}
    (hP : PseudoEMetricSpace α) (q₁ q₂ : α → α → ℝ≥0∞)
    (q₁_self : ∀ x, q₁ x x = 0) (q₁_tri : ∀ x y z, q₁ x z ≤ q₁ x y + q₁ y z)
    (q₂_self : ∀ x, q₂ x x = 0) (q₂_tri : ∀ x y z, q₂ x z ≤ q₂ x y + q₂ y z)
    (hed : ∀ x y, @edist α hP.toEDist x y = max (q₁ x y) (q₂ x y)) :
    ofQuasiEMetric q₁ q₁_self q₁_tri ⊓ ofQuasiEMetric q₂ q₂_self q₂_tri =
      hP.toUniformSpace.toTopologicalSpace := by
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  rw [@nhds_inf _ (ofQuasiEMetric q₁ q₁_self q₁_tri) (ofQuasiEMetric q₂ q₂_self q₂_tri)]
  refine Filter.ext fun U ↦ ?_
  rw [Filter.mem_inf_iff, @EMetric.mem_nhds_iff α x U hP]
  constructor
  · rintro ⟨N₁, hN₁, N₂, hN₂, rfl⟩
    obtain ⟨ε₁, hε₁, h₁⟩ := (mem_nhds_ofQuasiEMetric_iff q₁_self q₁_tri).mp hN₁
    obtain ⟨ε₂, hε₂, h₂⟩ := (mem_nhds_ofQuasiEMetric_iff q₂_self q₂_tri).mp hN₂
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy ↦ ?_⟩
    rw [Metric.mem_eball, edist_comm, hed] at hy
    exact ⟨h₁ y ((le_max_left _ _).trans_lt (hy.trans_le (min_le_left _ _))),
      h₂ y ((le_max_right _ _).trans_lt (hy.trans_le (min_le_right _ _)))⟩
  · rintro ⟨ε, hε, hU⟩
    refine ⟨{y | q₁ x y < ε} ∪ U,
      Filter.mem_of_superset ((mem_nhds_ofQuasiEMetric_iff q₁_self q₁_tri).mpr
        ⟨ε, hε, fun _ h ↦ h⟩) Set.subset_union_left,
      {y | q₂ x y < ε} ∪ U,
      Filter.mem_of_superset ((mem_nhds_ofQuasiEMetric_iff q₂_self q₂_tri).mpr
        ⟨ε, hε, fun _ h ↦ h⟩) Set.subset_union_left, ?_⟩
    refine Set.ext fun y ↦ ⟨fun hyU ↦ ⟨Or.inr hyU, Or.inr hyU⟩, ?_⟩
    rintro ⟨h₁ | hyU, h₂ | hyU'⟩
    · exact hU (by rw [Metric.mem_eball, edist_comm, hed]; exact max_lt h₁ h₂)
    · exact hyU'
    · exact hyU
    · exact hyU

namespace NonemptyCloseds

section HausdorffTopologies
variable (X : Type*) [PseudoEMetricSpace X]

/-- The **lower Hausdorff topology** on `NonemptyCloseds X`, induced by `Metric.excess A B`. -/
@[expose, instance_reducible]
noncomputable def lowerHausdorff : TopologicalSpace (NonemptyCloseds X) :=
  ofQuasiEMetric (fun A B : NonemptyCloseds X ↦ Metric.excess (A : Set X) B)
    (fun A ↦ Metric.excess_self (A : Set X))
    (fun A B C ↦ Metric.excess_triangle (A : Set X) B C)

/-- The **upper Hausdorff topology** on `NonemptyCloseds X`, induced by `Metric.excess B A`. -/
@[expose, instance_reducible]
noncomputable def upperHausdorff : TopologicalSpace (NonemptyCloseds X) :=
  ofQuasiEMetric (fun A B : NonemptyCloseds X ↦ Metric.excess (B : Set X) A)
    (fun A ↦ Metric.excess_self (A : Set X))
    (fun A B C ↦ by simpa [add_comm] using Metric.excess_triangle (C : Set X) B A)

/-- The **Hausdorff topology** on `NonemptyCloseds X`, induced from Mathlib's
`PseudoEMetricSpace.hausdorff`. -/
@[expose, instance_reducible]
noncomputable def hausdorff : TopologicalSpace (NonemptyCloseds X) :=
  (PseudoEMetricSpace.hausdorff.induced
    ((↑) : NonemptyCloseds X → Set X)).toUniformSpace.toTopologicalSpace

variable {X}

/-- Neighborhood characterization in `NonemptyCloseds.lowerHausdorff`. -/
theorem mem_nhds_lowerHausdorff_iff {A : NonemptyCloseds X} {N : Set (NonemptyCloseds X)} :
    N ∈ @nhds _ (lowerHausdorff X) A ↔
      ∃ ε > 0, ∀ B : NonemptyCloseds X, Metric.excess (A : Set X) B < ε → B ∈ N :=
  mem_nhds_ofQuasiEMetric_iff _ _

/-- Neighborhood characterization in `NonemptyCloseds.upperHausdorff`. -/
theorem mem_nhds_upperHausdorff_iff {A : NonemptyCloseds X} {N : Set (NonemptyCloseds X)} :
    N ∈ @nhds _ (upperHausdorff X) A ↔
      ∃ ε > 0, ∀ B : NonemptyCloseds X, Metric.excess (B : Set X) A < ε → B ∈ N :=
  mem_nhds_ofQuasiEMetric_iff _ _

/-- Open-set characterization in `NonemptyCloseds.lowerHausdorff`. -/
theorem isOpen_lowerHausdorff_iff {U : Set (NonemptyCloseds X)} :
    IsOpen[lowerHausdorff X] U ↔
      ∀ A ∈ U, ∃ ε > 0, ∀ B : NonemptyCloseds X, Metric.excess (A : Set X) B < ε → B ∈ U := Iff.rfl

/-- Open-set characterization in `NonemptyCloseds.upperHausdorff`. -/
theorem isOpen_upperHausdorff_iff {U : Set (NonemptyCloseds X)} :
    IsOpen[upperHausdorff X] U ↔
      ∀ A ∈ U, ∃ ε > 0, ∀ B : NonemptyCloseds X, Metric.excess (B : Set X) A < ε → B ∈ U := Iff.rfl

/-- Neighborhood characterization in `NonemptyCloseds.hausdorff`. -/
theorem mem_nhds_hausdorff_iff {A : NonemptyCloseds X} {N : Set (NonemptyCloseds X)} :
    N ∈ @nhds _ (hausdorff X) A ↔
      ∃ ε > 0, ∀ B : NonemptyCloseds X, Metric.hausdorffEDist (A : Set X) B < ε → B ∈ N := by
  let hP : PseudoEMetricSpace (NonemptyCloseds X) :=
    PseudoEMetricSpace.hausdorff.induced ((↑) : NonemptyCloseds X → Set X)
  change N ∈ @nhds _ hP.toUniformSpace.toTopologicalSpace A ↔ _
  rw [@EMetric.mem_nhds_iff (NonemptyCloseds X) A N hP]
  exact exists_congr fun ε ↦ and_congr_right fun _ ↦
    ⟨fun h B hB ↦ h (by
        change Metric.hausdorffEDist (B : Set X) A < ε; rwa [Metric.hausdorffEDist_comm]),
      fun h B hB ↦ h B (by
        change Metric.hausdorffEDist (B : Set X) A < ε at hB
        rwa [Metric.hausdorffEDist_comm] at hB)⟩

/-- The join of `lowerHausdorff X` and `upperHausdorff X` equals `hausdorff X`. -/
theorem lowerHausdorff_inf_upperHausdorff_eq_hausdorff :
    lowerHausdorff X ⊓ upperHausdorff X = hausdorff X :=
  inf_ofQuasiEMetric_eq_hausdorff
    (PseudoEMetricSpace.hausdorff.induced ((↑) : NonemptyCloseds X → Set X))
    (fun A B ↦ Metric.excess (A : Set X) B) (fun A B ↦ Metric.excess (B : Set X) A)
    _ _ _ _ (fun A B ↦ Metric.hausdorffEDist_eq_max_excess (A : Set X) B)

/-- `NonemptyCloseds.hausdorff X` is finer than `NonemptyCloseds.lowerHausdorff X`. -/
theorem hausdorff_le_lowerHausdorff : hausdorff X ≤ lowerHausdorff X := by
  rw [← lowerHausdorff_inf_upperHausdorff_eq_hausdorff]; exact inf_le_left

/-- `NonemptyCloseds.hausdorff X` is finer than `NonemptyCloseds.upperHausdorff X`. -/
theorem hausdorff_le_upperHausdorff : hausdorff X ≤ upperHausdorff X := by
  rw [← lowerHausdorff_inf_upperHausdorff_eq_hausdorff]; exact inf_le_right

end HausdorffTopologies
end NonemptyCloseds

namespace NonemptyCompacts
section HausdorffTopologies
variable (X : Type*) [PseudoEMetricSpace X]

/-- The **lower Hausdorff topology** on `NonemptyCompacts X`, induced by `Metric.excess K L`. -/
@[expose, instance_reducible]
noncomputable def lowerHausdorff : TopologicalSpace (NonemptyCompacts X) :=
  TopologicalSpace.ofQuasiEMetric (fun K L : NonemptyCompacts X ↦ Metric.excess (K : Set X) L)
    (fun K ↦ Metric.excess_self (K : Set X))
    (fun K L M ↦ Metric.excess_triangle (K : Set X) L M)

/-- The **upper Hausdorff topology** on `NonemptyCompacts X`, induced by `Metric.excess L K`. -/
@[expose, instance_reducible]
noncomputable def upperHausdorff : TopologicalSpace (NonemptyCompacts X) :=
  TopologicalSpace.ofQuasiEMetric (fun K L : NonemptyCompacts X ↦ Metric.excess (L : Set X) K)
    (fun K ↦ Metric.excess_self (K : Set X))
    (fun K L M ↦ by simpa [add_comm] using Metric.excess_triangle (M : Set X) L K)

/-- The **Hausdorff topology** on `NonemptyCompacts X`, induced from Mathlib's
`PseudoEMetricSpace.hausdorff`. -/
@[expose, instance_reducible]
noncomputable def hausdorff : TopologicalSpace (NonemptyCompacts X) :=
  (PseudoEMetricSpace.hausdorff.induced
    ((↑) : NonemptyCompacts X → Set X)).toUniformSpace.toTopologicalSpace

variable {X}

/-- Neighborhood characterization in `NonemptyCompacts.lowerHausdorff`. -/
theorem mem_nhds_lowerHausdorff_iff {K : NonemptyCompacts X} {N : Set (NonemptyCompacts X)} :
    N ∈ @nhds _ (lowerHausdorff X) K ↔
      ∃ ε > 0, ∀ L : NonemptyCompacts X, Metric.excess (K : Set X) L < ε → L ∈ N :=
  TopologicalSpace.mem_nhds_ofQuasiEMetric_iff _ _

/-- Neighborhood characterization in `NonemptyCompacts.upperHausdorff`. -/
theorem mem_nhds_upperHausdorff_iff {K : NonemptyCompacts X} {N : Set (NonemptyCompacts X)} :
    N ∈ @nhds _ (upperHausdorff X) K ↔
      ∃ ε > 0, ∀ L : NonemptyCompacts X, Metric.excess (L : Set X) K < ε → L ∈ N :=
  TopologicalSpace.mem_nhds_ofQuasiEMetric_iff _ _

/-- Neighborhood characterization in `NonemptyCompacts.hausdorff`. -/
theorem mem_nhds_hausdorff_iff {K : NonemptyCompacts X} {N : Set (NonemptyCompacts X)} :
    N ∈ @nhds _ (hausdorff X) K ↔
      ∃ ε > 0, ∀ L : NonemptyCompacts X, Metric.hausdorffEDist (K : Set X) L < ε → L ∈ N := by
  let hP : PseudoEMetricSpace (NonemptyCompacts X) :=
    PseudoEMetricSpace.hausdorff.induced ((↑) : NonemptyCompacts X → Set X)
  change N ∈ @nhds _ hP.toUniformSpace.toTopologicalSpace K ↔ _
  rw [@EMetric.mem_nhds_iff (NonemptyCompacts X) K N hP]
  exact exists_congr fun ε ↦ and_congr_right fun _ ↦
    ⟨fun h L hL ↦ h (by
        change Metric.hausdorffEDist (L : Set X) K < ε; rwa [Metric.hausdorffEDist_comm]),
      fun h L hL ↦ h L (by
        change Metric.hausdorffEDist (L : Set X) K < ε at hL
        rwa [Metric.hausdorffEDist_comm] at hL)⟩

/-- The join of `NonemptyCompacts.lowerHausdorff X` and `NonemptyCompacts.upperHausdorff X` equals
`NonemptyCompacts.hausdorff X`. -/
theorem lowerHausdorff_inf_upperHausdorff_eq_hausdorff :
    lowerHausdorff X ⊓ upperHausdorff X = hausdorff X :=
  TopologicalSpace.inf_ofQuasiEMetric_eq_hausdorff
    (PseudoEMetricSpace.hausdorff.induced ((↑) : NonemptyCompacts X → Set X))
    (fun K L ↦ Metric.excess (K : Set X) L) (fun K L ↦ Metric.excess (L : Set X) K)
    _ _ _ _ (fun K L ↦ Metric.hausdorffEDist_eq_max_excess (K : Set X) L)

/-- For any Hausdorff pseudo-emetric space, `NonemptyCompacts.lowerHausdorff` is the subspace
topology induced from `NonemptyCloseds.lowerHausdorff`. -/
theorem lowerHausdorff_eq_induced_toNonemptyCloseds [T2Space X] :
    lowerHausdorff X = (NonemptyCloseds.lowerHausdorff X).induced toNonemptyCloseds := by
  rw [NonemptyCloseds.lowerHausdorff, TopologicalSpace.induced_ofQuasiEMetric]; rfl

/-- For any Hausdorff pseudo-emetric space, `NonemptyCompacts.upperHausdorff` is the subspace
topology induced from `NonemptyCloseds.upperHausdorff`. -/
theorem upperHausdorff_eq_induced_toNonemptyCloseds [T2Space X] :
    upperHausdorff X = (NonemptyCloseds.upperHausdorff X).induced toNonemptyCloseds := by
  rw [NonemptyCloseds.upperHausdorff, TopologicalSpace.induced_ofQuasiEMetric]; rfl

/-- For any Hausdorff pseudo-emetric space, `NonemptyCompacts.hausdorff` is the subspace topology
induced from `NonemptyCloseds.hausdorff`. -/
theorem hausdorff_eq_induced_toNonemptyCloseds [T2Space X] :
    hausdorff X = (NonemptyCloseds.hausdorff X).induced toNonemptyCloseds := by
  rw [← lowerHausdorff_inf_upperHausdorff_eq_hausdorff,
    ← NonemptyCloseds.lowerHausdorff_inf_upperHausdorff_eq_hausdorff, induced_inf,
    lowerHausdorff_eq_induced_toNonemptyCloseds, upperHausdorff_eq_induced_toNonemptyCloseds]

end HausdorffTopologies

end NonemptyCompacts

end TopologicalSpace

/-! ### Part 2: Bounded Nonempty Closed Subsets -/

namespace Metric

/-- Backward-compatible alias for `Metric.ClosedBoundeds`
(`TopologicalSpace.NonemptyBoundedCloseds`). -/
abbrev BoundedCloseds (X : Type*) [PseudoMetricSpace X] : Type _ :=
  ClosedBoundeds X

namespace BoundedCloseds

section Carrier
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Construct a `ClosedBoundeds X` from a `TopologicalSpace.NonemptyCloseds X` and a
boundedness proof. -/
@[expose] def mk (C : TopologicalSpace.NonemptyCloseds X)
    (h : Bornology.IsBounded (C : Set X)) : BoundedCloseds X :=
  ⟨C, ⟨C.nonempty, C.isClosed, h⟩⟩

/-- Every element of `BoundedCloseds X` is closed in `X`. -/
theorem isClosed (A : BoundedCloseds X) : IsClosed (A : Set X) :=
  ClosedBoundeds.isClosed A

/-- Every element of `BoundedCloseds X` is nonempty. -/
theorem nonempty (A : BoundedCloseds X) : (A : Set X).Nonempty :=
  ClosedBoundeds.nonempty A

/-- Every element of `BoundedCloseds X` is bounded. -/
theorem isBounded (A : BoundedCloseds X) : Bornology.IsBounded (A : Set X) :=
  ClosedBoundeds.isBounded A

protected theorem ext {A B : BoundedCloseds X} (h : (A : Set X) = B) : A = B :=
  ClosedBoundeds.ext h

protected theorem ext_iff {A B : BoundedCloseds X} : A = B ↔ (A : Set X) = B :=
  SetLike.coe_injective.eq_iff.symm

@[simp, grind =] theorem coe_mk (C : TopologicalSpace.NonemptyCloseds X)
    (h : Bornology.IsBounded (C : Set X)) : ((mk C h : BoundedCloseds X) : Set X) = C := rfl

@[simp, grind =] theorem mem_mk {C : TopologicalSpace.NonemptyCloseds X}
    {h : Bornology.IsBounded (C : Set X)} {x : X} :
    x ∈ (mk C h : BoundedCloseds X) ↔ x ∈ C := Iff.rfl

/-- Forget boundedness to view a `ClosedBoundeds X` as a `TopologicalSpace.NonemptyCloseds X`. -/
@[expose] def toNonemptyCloseds (A : BoundedCloseds X) : TopologicalSpace.NonemptyCloseds X :=
  ⟨A.toCloseds, A.nonempty⟩

@[simp, grind =] theorem coe_toNonemptyCloseds (A : BoundedCloseds X) :
    (A.toNonemptyCloseds : Set X) = A := rfl

@[simp, grind =] theorem mem_toNonemptyCloseds {x : X} {A : BoundedCloseds X} :
    x ∈ A.toNonemptyCloseds ↔ x ∈ A := Iff.rfl

/-- The forgetful map `BoundedCloseds.toNonemptyCloseds` is injective. -/
theorem toNonemptyCloseds_injective : Function.Injective (toNonemptyCloseds (X := X)) :=
  fun _ _ h ↦ ClosedBoundeds.ext
    (congrArg (SetLike.coe : TopologicalSpace.NonemptyCloseds X → Set X) h)

@[simp, grind =] theorem toNonemptyCloseds_inj {A B : BoundedCloseds X} :
    A.toNonemptyCloseds = B.toNonemptyCloseds ↔ A = B := toNonemptyCloseds_injective.eq_iff

/-- Coercion of `A ⊔ B` in `BoundedCloseds X` equals `(A : Set X) ∪ B`. -/
theorem coe_sup (A B : BoundedCloseds X) :
    ((A ⊔ B : BoundedCloseds X) : Set X) = (A : Set X) ∪ B :=
  ClosedBoundeds.coe_sup A B

end Carrier

section CarrierMetric
variable {X : Type*} [MetricSpace X]

/-- Closed bounded singleton `{x}` in `BoundedCloseds X` when `X` is a metric space. -/
@[expose] def singleton (x : X) : BoundedCloseds X :=
  ClosedBoundeds.singleton x

/-- Definitional unfolding of `BoundedCloseds.singleton`. -/
theorem singleton_def (x : X) :
    singleton x =
      mk (TopologicalSpace.NonemptyCloseds.singleton x) Bornology.isBounded_singleton := rfl

@[simp, grind =] theorem coe_singleton (x : X) :
    ((singleton x : BoundedCloseds X) : Set X) = {x} := rfl

@[simp, grind =] theorem mem_singleton {x y : X} : x ∈ singleton y ↔ x = y := Iff.rfl

/-- `BoundedCloseds.singleton` is injective on any metric space. -/
theorem singleton_injective : Function.Injective (singleton (X := X)) :=
  ClosedBoundeds.singleton_injective

end CarrierMetric

section Map
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Induced map on `BoundedCloseds` along a boundedness-preserving function `f : X → Y`. -/
@[expose] def map (f : X → Y)
    (hf : ∀ A : Set X, Bornology.IsBounded A → Bornology.IsBounded (f '' A))
    (A : BoundedCloseds X) : BoundedCloseds Y :=
  mk (TopologicalSpace.NonemptyCloseds.map f A.toNonemptyCloseds) (hf A A.isBounded).closure

/-- Definitional unfolding of `BoundedCloseds.map`. -/
theorem map_def (f : X → Y)
    (hf : ∀ A : Set X, Bornology.IsBounded A → Bornology.IsBounded (f '' A))
    (A : BoundedCloseds X) :
    map f hf A =
      mk (TopologicalSpace.NonemptyCloseds.map f A.toNonemptyCloseds) (hf A A.isBounded).closure :=
  rfl

@[simp, grind =] theorem coe_map (f : X → Y)
    (hf : ∀ A : Set X, Bornology.IsBounded A → Bornology.IsBounded (f '' A))
    (A : BoundedCloseds X) :
    ((map f hf A : BoundedCloseds Y) : Set Y) = closure (f '' A) := rfl

@[simp, grind =] theorem toNonemptyCloseds_map (f : X → Y)
    (hf : ∀ A : Set X, Bornology.IsBounded A → Bornology.IsBounded (f '' A))
    (A : BoundedCloseds X) :
    (map f hf A).toNonemptyCloseds =
      TopologicalSpace.NonemptyCloseds.map f A.toNonemptyCloseds := rfl

end Map

section Topologies
variable (X : Type*) [PseudoMetricSpace X]

/-- The **lower Hausdorff topology** on `BoundedCloseds X`, induced from
`NonemptyCloseds.lowerHausdorff X`. -/
@[expose, instance_reducible]
noncomputable def lowerHausdorff : TopologicalSpace (BoundedCloseds X) :=
  (TopologicalSpace.NonemptyCloseds.lowerHausdorff X).induced toNonemptyCloseds

/-- The **upper Hausdorff topology** on `BoundedCloseds X`, induced from
`NonemptyCloseds.upperHausdorff X`. -/
@[expose, instance_reducible]
noncomputable def upperHausdorff : TopologicalSpace (BoundedCloseds X) :=
  (TopologicalSpace.NonemptyCloseds.upperHausdorff X).induced toNonemptyCloseds

/-- The **Hausdorff topology** on `BoundedCloseds X`, induced from
`NonemptyCloseds.hausdorff X`. -/
@[expose, instance_reducible]
noncomputable def hausdorff : TopologicalSpace (BoundedCloseds X) :=
  (TopologicalSpace.NonemptyCloseds.hausdorff X).induced toNonemptyCloseds

variable {X}

/-- `BoundedCloseds.lowerHausdorff X` coincides with the `ofQuasiEMetric` topology for
`Metric.excess A B`. -/
theorem lowerHausdorff_eq_ofQuasiEMetric :
    lowerHausdorff X =
      TopologicalSpace.ofQuasiEMetric (fun A B : BoundedCloseds X ↦ Metric.excess (A : Set X) B)
        (fun A ↦ Metric.excess_self (A : Set X))
        (fun A B C ↦ Metric.excess_triangle (A : Set X) B C) := by
  rw [lowerHausdorff, TopologicalSpace.NonemptyCloseds.lowerHausdorff,
    TopologicalSpace.induced_ofQuasiEMetric]; rfl

/-- `BoundedCloseds.upperHausdorff X` coincides with the `ofQuasiEMetric` topology for
`Metric.excess B A`. -/
theorem upperHausdorff_eq_ofQuasiEMetric :
    upperHausdorff X =
      TopologicalSpace.ofQuasiEMetric (fun A B : BoundedCloseds X ↦ Metric.excess (B : Set X) A)
        (fun A ↦ Metric.excess_self (A : Set X))
        (fun A B C ↦ by simpa [add_comm] using Metric.excess_triangle (C : Set X) B A) := by
  rw [upperHausdorff, TopologicalSpace.NonemptyCloseds.upperHausdorff,
    TopologicalSpace.induced_ofQuasiEMetric]; rfl

/-- The join of `BoundedCloseds.lowerHausdorff X` and `BoundedCloseds.upperHausdorff X` equals
`BoundedCloseds.hausdorff X`. -/
theorem lowerHausdorff_inf_upperHausdorff_eq_hausdorff :
    lowerHausdorff X ⊓ upperHausdorff X = hausdorff X := by
  rw [lowerHausdorff, upperHausdorff, hausdorff, ← induced_inf,
    TopologicalSpace.NonemptyCloseds.lowerHausdorff_inf_upperHausdorff_eq_hausdorff]

/-- Every pair of elements in `BoundedCloseds X` has finite Hausdorff edistance. -/
theorem hausdorffEDist_ne_top (A B : BoundedCloseds X) :
    Metric.hausdorffEDist (A : Set X) B ≠ ⊤ :=
  ClosedBoundeds.hausdorffEDist_ne_top A B

end Topologies

section MetricTopologies
variable {X : Type*} [MetricSpace X]

/-- On `BoundedCloseds X` (for `MetricSpace X`), `dist A B = Metric.hausdorffDist A B`. -/
theorem dist_eq (A B : BoundedCloseds X) :
    dist A B = Metric.hausdorffDist (A : Set X) B :=
  ClosedBoundeds.dist_eq

/-- The topology of `ClosedBoundeds.instMetricSpace` coincides with
`BoundedCloseds.hausdorff X`. -/
theorem topologicalSpace_eq_hausdorff :
    (inferInstance : TopologicalSpace (BoundedCloseds X)) = hausdorff X := by
  refine TopologicalSpace.ext_nhds fun A ↦ Filter.ext fun N ↦ ?_
  rw [EMetric.mem_nhds_iff, hausdorff,
    @nhds_induced _ _ (TopologicalSpace.NonemptyCloseds.hausdorff X), Filter.mem_comap]
  constructor
  · rintro ⟨ε, hε, hN⟩
    refine ⟨{B : TopologicalSpace.NonemptyCloseds X |
      Metric.hausdorffEDist (A.toNonemptyCloseds : Set X) B < ε}, ?_, ?_⟩
    · exact TopologicalSpace.NonemptyCloseds.mem_nhds_hausdorff_iff.mpr ⟨ε, hε, fun _ hB ↦ hB⟩
    · intro B hB
      refine hN ?_
      rw [Metric.mem_eball, ClosedBoundeds.edist_eq, Metric.hausdorffEDist_comm]
      exact hB
  · rintro ⟨M, hM, hMN⟩
    obtain ⟨ε, hε, hMε⟩ := TopologicalSpace.NonemptyCloseds.mem_nhds_hausdorff_iff.mp hM
    refine ⟨ε, hε, fun B hB ↦ hMN (hMε B.toNonemptyCloseds ?_)⟩
    rw [Metric.mem_eball, ClosedBoundeds.edist_eq, Metric.hausdorffEDist_comm] at hB
    exact hB

/-- Canonical embedding `NonemptyCompacts X → BoundedCloseds X` over a metric space. -/
@[expose] def ofNonemptyCompacts (K : TopologicalSpace.NonemptyCompacts X) : BoundedCloseds X :=
  K.toClosedBoundeds

@[simp, grind =] theorem coe_ofNonemptyCompacts (K : TopologicalSpace.NonemptyCompacts X) :
    (ofNonemptyCompacts K : Set X) = K :=
  K.coe_toClosedBoundeds

end MetricTopologies

end BoundedCloseds

end Metric

/-! ### Part 3: Vietoris–Hausdorff Comparison Theorems -/

namespace TopologicalSpace

namespace NonemptyCloseds

section Comparison
variable {X : Type*} [PseudoMetricSpace X]

/-- On `NonemptyCloseds X`, the lower Hausdorff topology is finer than the lower Vietoris topology
(`lowerHausdorff X ≤ lowerVietoris X`). -/
theorem lowerHausdorff_le_lowerVietoris : lowerHausdorff X ≤ lowerVietoris X := by
  rw [lowerVietoris_def, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨U, hU, rfl⟩
  change IsOpen[lowerHausdorff X] (hit U)
  rw [isOpen_lowerHausdorff_iff]
  intro A hAU
  obtain ⟨x, hxA, hxU⟩ := hAU
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr_pos, fun B hAB ↦ ?_⟩
  obtain ⟨y, hyB, hxy⟩ := Metric.infEDist_lt_iff.mp (Metric.infEDist_lt_of_excess_lt hxA hAB)
  rw [edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr_pos] at hxy
  exact ⟨y, hyB, hr_ball hxy⟩

/-- On `NonemptyCloseds X`, the upper Vietoris topology is finer than the upper Hausdorff topology
(`upperVietoris X ≤ upperHausdorff X`). -/
theorem upperVietoris_le_upperHausdorff : upperVietoris X ≤ upperHausdorff X := by
  intro W hW
  rw [@isOpen_iff_mem_nhds _ (upperVietoris X)]
  intro A hAW
  obtain ⟨ε, hε_pos, hball⟩ := (isOpen_upperHausdorff_iff.mp hW) A hAW
  rcases ENNReal.lt_iff_exists_real_btwn.mp hε_pos with ⟨r, -, hr_pos_ofReal, hr_lt⟩
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr_pos_ofReal
  let U : Set X := Metric.thickening r (A : Set X)
  have hAU : A ∈ miss U := Metric.self_subset_thickening hr_pos (A : Set X)
  refine Filter.mem_of_superset
    (@IsOpen.mem_nhds _ (upperVietoris X) _ (miss U)
      (isOpen_upperVietoris_miss Metric.isOpen_thickening) hAU) ?_
  intro B hBU
  exact hball B ((Metric.excess_le_iff.mpr fun _ hb ↦
    (Metric.mem_thickening_iff_infEDist_lt.mp (hBU hb)).le).trans_lt hr_lt)

end Comparison

end NonemptyCloseds

namespace NonemptyCompacts

section Comparison
variable {X : Type*} [PseudoMetricSpace X]

/-- On `NonemptyCompacts X`, the lower Hausdorff topology coincides with the lower Vietoris
topology (`lowerHausdorff X = lowerVietoris X`). -/
theorem lowerHausdorff_eq_lowerVietoris : lowerHausdorff X = lowerVietoris X := by
  refine le_antisymm ?_ ?_
  · rw [← @continuous_id_iff_le _ (lowerHausdorff X) (lowerVietoris X),
      @continuous_lowerVietoris_iff _ _ (NonemptyCompacts X) (lowerHausdorff X)]
    intro V hV
    rw [TopologicalSpace.isOpen_ofQuasiEMetric_iff]
    intro K hKV
    obtain ⟨x, hxK, hxV⟩ := hKV
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV x hxV
    refine ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr_pos, fun L hKL ↦ ?_⟩
    obtain ⟨y, hyL, hxy⟩ := Metric.infEDist_lt_iff.mp (Metric.infEDist_lt_of_excess_lt hxK hKL)
    rw [edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr_pos] at hxy
    exact ⟨y, hyL, hr_ball hxy⟩
  · intro W hW
    rw [@isOpen_iff_mem_nhds _ (lowerVietoris X)]
    intro K hKW
    obtain ⟨ε, hε_pos, hball⟩ := (TopologicalSpace.isOpen_ofQuasiEMetric_iff _ _).mp hW K hKW
    rcases ENNReal.lt_iff_exists_real_btwn.mp hε_pos with ⟨r, -, hr_pos_ofReal, hr_lt⟩
    have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr_pos_ofReal
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp K.isCompact.totallyBounded (r / 2) (half_pos hr_pos)
    let t' : Set X := {x ∈ t | ((K : Set X) ∩ Metric.ball x (r / 2)).Nonempty}
    have ht'_fin : t'.Finite := ht_fin.subset (Set.sep_subset _ _)
    have ht'_cov : (K : Set X) ⊆ ⋃ x ∈ t', Metric.ball x (r / 2) := fun k hkK ↦ by
      obtain ⟨x, hxt, hkx⟩ := Set.mem_iUnion₂.mp (ht_cov hkK)
      exact Set.mem_iUnion₂.mpr ⟨x, ⟨hxt, k, hkK, hkx⟩, hkx⟩
    let hitSet := ⋂ x ∈ t', {L : NonemptyCompacts X |
      ((L : Set X) ∩ Metric.ball x (r / 2)).Nonempty}
    have hit_open : IsOpen[lowerVietoris X] hitSet :=
      @Set.Finite.isOpen_biInter _ _ (lowerVietoris X) t' _ ht'_fin fun _ _ ↦
        (@continuous_lowerVietoris_iff _ _ (NonemptyCompacts X) (lowerVietoris X)).mp
          (@continuous_id _ (lowerVietoris X)) _ Metric.isOpen_ball
    have hK_mem : K ∈ hitSet := by
      simp only [hitSet, Set.mem_iInter, Set.mem_ofPred_eq]; exact fun _ hx ↦ hx.2
    refine Filter.mem_of_superset (@IsOpen.mem_nhds _ (lowerVietoris X) _ hitSet hit_open hK_mem) ?_
    intro L hL
    refine hball L ((Metric.excess_le_iff.mpr fun k hkK ↦ ?_).trans_lt hr_lt)
    obtain ⟨x, hx_t', hkx⟩ := Set.mem_iUnion₂.mp (ht'_cov hkK)
    simp only [hitSet, Set.mem_iInter, Set.mem_ofPred_eq] at hL
    obtain ⟨y, hyL, hyx⟩ := hL x hx_t'
    have hky : dist k y < r := by
      calc dist k y ≤ dist k x + dist y x := dist_triangle_right k y x
        _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp hkx) (Metric.mem_ball.mp hyx)
        _ = r := add_halves r
    exact (Metric.infEDist_le_edist_of_mem hyL).trans
      (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hky.le)

/-- On `NonemptyCompacts X`, the upper Hausdorff topology coincides with the upper Vietoris
topology (`upperHausdorff X = upperVietoris X`). -/
theorem upperHausdorff_eq_upperVietoris : upperHausdorff X = upperVietoris X := by
  refine le_antisymm ?_ ?_
  · rw [← @continuous_id_iff_le _ (upperHausdorff X) (upperVietoris X),
      @continuous_upperVietoris_iff _ _ (NonemptyCompacts X) (upperHausdorff X)]
    intro U hU
    rw [TopologicalSpace.isOpen_ofQuasiEMetric_iff]
    intro K hKU
    obtain ⟨r, hr_pos, hr_sub⟩ := K.isCompact.exists_thickening_subset_open hU hKU
    refine ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr_pos, fun L hLK _ hlL ↦ ?_⟩
    exact hr_sub (Metric.mem_thickening_iff_infEDist_lt.mpr
      (Metric.infEDist_lt_of_excess_lt hlL hLK))
  · intro W hW
    rw [@isOpen_iff_mem_nhds _ (upperVietoris X)]
    intro K hKW
    obtain ⟨ε, hε_pos, hball⟩ := (TopologicalSpace.isOpen_ofQuasiEMetric_iff _ _).mp hW K hKW
    rcases ENNReal.lt_iff_exists_real_btwn.mp hε_pos with ⟨r, -, hr_pos_ofReal, hr_lt⟩
    have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr_pos_ofReal
    let U : Set X := Metric.thickening r (K : Set X)
    let missSet : Set (NonemptyCompacts X) := {L | (L : Set X) ⊆ U}
    have hKU : K ∈ missSet := Metric.self_subset_thickening hr_pos (K : Set X)
    have hU_mem : IsOpen[upperVietoris X] missSet :=
      (@continuous_upperVietoris_iff _ _ (NonemptyCompacts X) (upperVietoris X)).mp
        (@continuous_id _ (upperVietoris X)) U Metric.isOpen_thickening
    refine Filter.mem_of_superset (@IsOpen.mem_nhds _ (upperVietoris X) _ missSet hU_mem hKU) ?_
    intro L hLU
    exact hball L ((Metric.excess_le_iff.mpr fun _ hlL ↦
      (Metric.mem_thickening_iff_infEDist_lt.mp (hLU hlL)).le).trans_lt hr_lt)

/-- On `NonemptyCompacts X`, the Hausdorff topology coincides with the Vietoris topology
(`hausdorff X = NonemptyCompacts.topology`). -/
theorem hausdorff_eq_vietoris : hausdorff X = NonemptyCompacts.topology := by
  rw [← lowerHausdorff_inf_upperHausdorff_eq_hausdorff,
    ← lowerVietoris_inf_upperVietoris_eq_topology,
    lowerHausdorff_eq_lowerVietoris, upperHausdorff_eq_upperVietoris]

end Comparison

end NonemptyCompacts

end TopologicalSpace

/-! ### Part 4: Concrete Benchmark Witnesses on ℝ -/

namespace Metric

/-- Non-vacuity witness on `ℝ`: `BoundedCloseds ℝ` is a nontrivial metric space (`{0} ≠ {1}`). -/
theorem BoundedCloseds.nontrivial_real : Nontrivial (BoundedCloseds ℝ) := inferInstance

/-- Sample excess evaluation on `ℝ`: `excess {0, 2} {0} = 2` while `excess {0} {0, 2} = 0`,
witnessing strict asymmetry of `Metric.excess` on `BoundedCloseds ℝ`. -/
theorem excess_unitInterval_twoPoint_real :
    excess ({0, 2} : Set ℝ) {0} = 2 ∧ excess ({0} : Set ℝ) {0, 2} = 0 := by
  constructor
  · refine le_antisymm ?_ ?_
    · refine excess_le_iff.mpr fun a ha ↦ ?_
      rcases ha with rfl | rfl
      · simp
      · simp [edist_dist, Real.dist_eq]
    · have hmem : (2 : ℝ) ∈ ({0, 2} : Set ℝ) := Set.mem_insert_of_mem 0 rfl
      simpa [edist_dist, Real.dist_eq] using infEDist_le_excess (B := ({0} : Set ℝ)) hmem
  · rw [excess_eq_zero_iff]
    exact subset_closure.trans' (Set.singleton_subset_iff.mpr (Set.mem_insert 0 {2}))

end Metric
