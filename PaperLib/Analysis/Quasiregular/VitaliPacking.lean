module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Vitali Exact Open-Ball Packings and Iterated Annular Exhaustions

This module develops countable exact open-ball packings on finite-dimensional real normed spaces
equipped with an additive Haar volume measure, together with uniform-radius Euclidean grid ball
packings and iterated residual-measure-decay towers.

An exact open-ball packing of an open set $U \subseteq E$ is a sequence of open balls
$\{B(c_j, r_j)\}_{j \in \mathbb{N}}$ with positive radii, contained in $U$, pairwise disjoint, and
exhausting full volume measure in $U$:
$$\mathrm{vol}\!\left(U \setminus \bigcup_{j = 0}^{\infty} B(c_j, r_j)\right) = 0.$$

## Main declarations

- `MeasureTheory.IsExactBallPacking`, `MeasureTheory.isExactBallPacking_def`,
  `MeasureTheory.isExactBallPacking_iff`: countable exact open-ball packings of $U \subseteq E$.
- `MeasureTheory.IsExactBallPacking.volume_iUnion_eq`,
  `MeasureTheory.IsExactBallPacking.tsum_volume_ball_eq`,
  `MeasureTheory.isOpen_iUnion_scaled_ball`,
  `MeasureTheory.IsExactBallPacking.volume_iUnion_scaled_ball_eq`,
  `MeasureTheory.IsExactBallPacking.volume_sdiff_scaled_ball_union_annuli_eq_zero`:
  volume identities, homogeneous scaling of concentric core balls, and full-measure annular
  decompositions.
- `MeasureTheory.exists_isExactBallPacking_of_isOpen`,
  `MeasureTheory.exists_isExactBallPacking_extending`:
  Vitali exact open-ball exhaustion of nonempty open sets with prescribed radius cap $\delta_0 > 0$,
  and extension of any finite pairwise-disjoint family of closed balls inside $U$.
- `MeasureTheory.exists_fin_disjoint_closedBall_subset_ball`,
  `MeasureTheory.exists_fin_disjoint_closedBall_subset_ball_of_le`:
  uniform-radius Euclidean grid packing of $m^n$ well-separated closed balls inside $B(x_0, R)$
  with explicit cardinality lower bound $\lfloor R / (3 \sqrt{n} \rho) \rfloor^n \ge
  (R / (6 \sqrt{n} \rho))^n$.
- `MeasureTheory.isOpen_iteratedPacking`, `MeasureTheory.antitone_iteratedPacking`,
  `MeasureTheory.volume_iteratedPacking_eq`,
  `MeasureTheory.pairwise_disjoint_iteratedPacking_annuli`,
  `MeasureTheory.volume_diff_iUnion_iteratedPacking_annuli_eq_zero`:
  iterated exact ball-packing towers, geometric volume decay
  $\mathrm{vol}(U_k) = a^{k n}\,\mathrm{vol}(\Omega)$, pairwise disjointness of all concentric
  annuli across levels and indices, and full-measure exhaustion of $\Omega$ by the annuli.
- `MeasureTheory.exists_isExactBallPacking_euclidean_ball_two`,
  `MeasureTheory.not_isExactBallPacking_constant_half_ball_two`,
  `MeasureTheory.volume_ball_one_sdiff_ball_half_pos_two`:
  concrete positive and negative witnesses on the unit disk in $\mathbb{R}^2$.

## References

* Stanislav Hencl, Yi Ru-Ya Zhang, *Bounded continuous weak quasiregular mappings that fail to
  be quasiregular*, arXiv:2605.01535 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Exact Open-Ball Packings -/

section ExactBallPackingBasic

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- A countable family of open balls $\{B(c_j, r_j)\}_{j \in \mathbb{N}}$ is an *exact open-ball
packing* of $U \subseteq E$ if every radius $r_j$ is strictly positive, every ball $B(c_j, r_j)$ is
contained in $U$, the balls are pairwise disjoint, and the complement
$U \setminus \bigcup_j B(c_j, r_j)$ has volume zero. -/
def IsExactBallPacking (U : Set E) (c : ℕ → E) (r : ℕ → ℝ) : Prop :=
  (∀ j, 0 < r j) ∧ (∀ j, ball (c j) (r j) ⊆ U) ∧
    Pairwise (Function.onFun Disjoint fun j ↦ ball (c j) (r j)) ∧
    volume (U \ ⋃ j, ball (c j) (r j)) = 0

/-- Definitional unfolding of `MeasureTheory.IsExactBallPacking`. -/
theorem isExactBallPacking_def (U : Set E) (c : ℕ → E) (r : ℕ → ℝ) :
    IsExactBallPacking U c r =
      ((∀ j, 0 < r j) ∧ (∀ j, ball (c j) (r j) ⊆ U) ∧
        Pairwise (Function.onFun Disjoint fun j ↦ ball (c j) (r j)) ∧
        volume (U \ ⋃ j, ball (c j) (r j)) = 0) := rfl

@[simp, grind =]
theorem isExactBallPacking_iff {U : Set E} {c : ℕ → E} {r : ℕ → ℝ} :
    IsExactBallPacking U c r ↔
      (∀ j, 0 < r j) ∧ (∀ j, ball (c j) (r j) ⊆ U) ∧
        Pairwise (Function.onFun Disjoint fun j ↦ ball (c j) (r j)) ∧
        volume (U \ ⋃ j, ball (c j) (r j)) = 0 := Iff.rfl

/-- Every radius in an exact open-ball packing is strictly positive. -/
theorem IsExactBallPacking.radius_pos {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (h : IsExactBallPacking U c r) (j : ℕ) : 0 < r j := h.1 j

/-- Every open ball in an exact open-ball packing is contained in `U`. -/
theorem IsExactBallPacking.ball_subset {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (h : IsExactBallPacking U c r) (j : ℕ) : ball (c j) (r j) ⊆ U := h.2.1 j

/-- The open balls in an exact open-ball packing are pairwise disjoint. -/
theorem IsExactBallPacking.pairwise_disjoint {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (h : IsExactBallPacking U c r) :
    Pairwise (Function.onFun Disjoint fun j ↦ ball (c j) (r j)) := h.2.2.1

/-- The complement of the union of balls in an exact open-ball packing has volume zero. -/
theorem IsExactBallPacking.volume_sdiff_iUnion_eq_zero {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (h : IsExactBallPacking U c r) : volume (U \ ⋃ j, ball (c j) (r j)) = 0 := h.2.2.2

/-- The union of the balls in an exact open-ball packing is contained in `U`. -/
theorem IsExactBallPacking.iUnion_ball_subset {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (h : IsExactBallPacking U c r) : (⋃ j, ball (c j) (r j)) ⊆ U :=
  iUnion_subset h.ball_subset

/-- The union of the balls in an exact open-ball packing has the same volume as `U`. -/
theorem IsExactBallPacking.volume_iUnion_eq {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (h : IsExactBallPacking U c r) : volume (⋃ j, ball (c j) (r j)) = volume U := by
  refine le_antisymm (measure_mono h.iUnion_ball_subset) ?_
  calc
    volume U ≤ volume ((U \ ⋃ j, ball (c j) (r j)) ∪ ⋃ j, ball (c j) (r j)) :=
      measure_mono (subset_sdiff_union U (⋃ j, ball (c j) (r j)))
    _ ≤ volume (U \ ⋃ j, ball (c j) (r j)) + volume (⋃ j, ball (c j) (r j)) :=
      measure_union_le _ _
    _ = volume (⋃ j, ball (c j) (r j)) := by rw [h.volume_sdiff_iUnion_eq_zero, zero_add]

/-- The scaled open balls `B(c j, a * r j)` are pairwise disjoint when `a ≤ 1`. -/
theorem IsExactBallPacking.pairwise_disjoint_scaled_ball {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (h : IsExactBallPacking U c r) {a : ℝ} (ha : a ≤ 1) :
    Pairwise (Function.onFun Disjoint fun j ↦ ball (c j) (a * r j)) := by
  intro i j hij
  refine (h.pairwise_disjoint hij).mono (ball_subset_ball ?_) (ball_subset_ball ?_)
  · nlinarith [h.radius_pos i]
  · nlinarith [h.radius_pos j]

/-- When `a ≤ 1`, the scaled inner balls are subsets of `U`. -/
theorem IsExactBallPacking.iUnion_scaled_ball_subset {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (h : IsExactBallPacking U c r) {a : ℝ} (ha : a ≤ 1) :
    (⋃ j, ball (c j) (a * r j)) ⊆ U :=
  iUnion_subset fun j ↦
    (ball_subset_ball (by nlinarith [h.radius_pos j])).trans (h.ball_subset j)

/-- The sum of the volumes of the balls in an exact open-ball packing equals `volume U`. -/
theorem IsExactBallPacking.tsum_volume_ball_eq [BorelSpace E] {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (h : IsExactBallPacking U c r) : (∑' j, volume (ball (c j) (r j))) = volume U := by
  rw [← measure_iUnion h.pairwise_disjoint (fun _ ↦ measurableSet_ball), h.volume_iUnion_eq]

end ExactBallPackingBasic

section ExactBallPackingHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- For `0 < a < 1`, scaling every ball of an exact open-ball packing of `U` by `a` rescales the
volume of the union by `a ^ finrank ℝ E`. -/
theorem IsExactBallPacking.volume_iUnion_scaled_ball_eq {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (h : IsExactBallPacking U c r) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    volume (⋃ j, ball (c j) (a * r j)) =
      ENNReal.ofReal (a ^ finrank ℝ E) * volume U := by
  rw [measure_iUnion (h.pairwise_disjoint_scaled_ball ha1.le) (fun _ ↦ measurableSet_ball)]
  have hscale : ∀ j, volume (ball (c j) (a * r j)) =
      ENNReal.ofReal (a ^ finrank ℝ E) * volume (ball (c j) (r j)) := fun j ↦ by
    rw [Measure.addHaar_ball_mul_of_pos volume (c j) ha0 (r j),
      Measure.addHaar_ball_center volume (c j) (r j)]
  simp_rw [hscale]
  rw [ENNReal.tsum_mul_left, h.tsum_volume_ball_eq]

/-- On a nontrivial space `E`, decomposing each ball `B(c j, r j)` of an exact open-ball packing
into the inner ball `B(c j, a * r j)` and the open annulus
`B(c j, r j) \ closedBall (c j) (a * r j)` exhausts `U` up to a null set. -/
theorem IsExactBallPacking.volume_sdiff_scaled_ball_union_annuli_eq_zero [Nontrivial E]
    {U : Set E} {c : ℕ → E} {r : ℕ → ℝ} (h : IsExactBallPacking U c r) (a : ℝ) :
    volume (U \ ((⋃ j, ball (c j) (a * r j)) ∪
      ⋃ j, (ball (c j) (r j) \ closedBall (c j) (a * r j)))) = 0 := by
  have hsub :
      U \ ((⋃ j, ball (c j) (a * r j)) ∪
          ⋃ j, (ball (c j) (r j) \ closedBall (c j) (a * r j))) ⊆
        (U \ ⋃ j, ball (c j) (r j)) ∪ ⋃ j, sphere (c j) (a * r j) := by
    intro x hx
    rcases hx with ⟨hxU, hxnot⟩
    by_cases hmem : x ∈ ⋃ j, ball (c j) (r j)
    · right
      rcases mem_iUnion.mp hmem with ⟨j, hxj⟩
      refine mem_iUnion.mpr ⟨j, ?_⟩
      have hnot_ball : x ∉ ball (c j) (a * r j) := fun hb ↦
        hxnot (Or.inl (mem_iUnion.mpr ⟨j, hb⟩))
      have hnot_ann : x ∉ ball (c j) (r j) \ closedBall (c j) (a * r j) := fun ha ↦
        hxnot (Or.inr (mem_iUnion.mpr ⟨j, ha⟩))
      have hcb : x ∈ closedBall (c j) (a * r j) := by
        by_contra hncb
        exact hnot_ann ⟨hxj, hncb⟩
      rw [← closedBall_sdiff_ball]
      exact ⟨hcb, hnot_ball⟩
    · exact Or.inl ⟨hxU, hmem⟩
  refine measure_mono_null hsub (measure_union_null h.volume_sdiff_iUnion_eq_zero ?_)
  exact measure_iUnion_null fun j ↦ Measure.addHaar_sphere volume (c j) (a * r j)

end ExactBallPackingHaar

/-! ### Vitali Exact Ball-Packing Existence and Extension -/

section VitaliExtension

/-- A finite union of closed balls cannot cover a nonempty open set in a nontrivial real normed
space, hence its complement inside the open set is nonempty. -/
private lemma exists_mem_sdiff_biUnion_closedBall_of_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {W : Set E} (hW : IsOpen W)
    (hWne : W.Nonempty) {ι : Type*} {u : Set ι} (hu : u.Finite) {c : ι → E} {r : ι → ℝ}
    (hsub : ∀ a ∈ u, closedBall (c a) (r a) ⊆ W) :
    (W \ ⋃ a ∈ u, closedBall (c a) (r a)).Nonempty := by
  let K : Set E := ⋃ a ∈ u, closedBall (c a) (r a)
  have hK_closed : IsClosed K := hu.isClosed_biUnion fun _ _ ↦ isClosed_closedBall
  have hK_bdd : Bornology.IsBounded K :=
    (Bornology.isBounded_biUnion hu).2 fun _ _ ↦ isBounded_closedBall
  have hK_sub : K ⊆ W := iUnion₂_subset hsub
  by_contra hEmpty
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hEmpty
  have hKW : K = W := subset_antisymm hK_sub hEmpty
  have hclopen : IsClopen W := ⟨hKW ▸ hK_closed, hW⟩
  have hWuniv : W = univ := (isClopen_iff.mp hclopen).resolve_left hWne.ne_empty
  have huniv_bdd : Bornology.IsBounded (univ : Set E) := by
    rw [← hWuniv, ← hKW]
    exact hK_bdd
  obtain ⟨R, hR⟩ := huniv_bdd.subset_closedBall (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have ht : 0 < t := div_pos (by linarith [le_max_right R 0]) hvn
  have hmem : t • v ∈ closedBall (0 : E) R := hR (mem_univ _)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.le] at hmem
  have hval : t * ‖v‖ = max R 0 + 1 := div_mul_cancel₀ _ hvn.ne'
  linarith [le_max_left R 0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Vitali exact ball-packing exhaustion of any nonempty open set `U` in a nontrivial
finite-dimensional real normed space, with all radii bounded by `δ₀ > 0`, closed balls contained in
`U`, and pairwise disjoint closed balls. -/
theorem exists_isExactBallPacking_of_isOpen {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (c : ℕ → E) (r : ℕ → ℝ),
      IsExactBallPacking U c r ∧
        (∀ j, r j ≤ δ₀) ∧
        (∀ j, closedBall (c j) (r j) ⊆ U) ∧
        Pairwise (Function.onFun Disjoint fun j ↦ closedBall (c j) (r j)) := by
  classical
  let t : Set (E × ℝ) := { p | 0 < p.2 ∧ p.2 ≤ δ₀ ∧ closedBall p.1 p.2 ⊆ U }
  let C : ℝ≥0 := (3 : ℝ≥0) ^ finrank ℝ E
  have hμB : ∀ p ∈ t,
      volume (closedBall p.1 (3 * p.2)) ≤ (C : ℝ≥0∞) * volume (closedBall p.1 p.2) := by
    intro p _
    have h3 : (0 : ℝ) < 3 := by norm_num
    rw [Measure.addHaar_closedBall_mul_of_pos volume p.1 h3 p.2,
      Measure.addHaar_closedBall_center volume p.1 p.2]
    have hC : ENNReal.ofReal ((3 : ℝ) ^ finrank ℝ E) = (C : ℝ≥0∞) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      simp [C]
    rw [hC]
  have hInt : ∀ p ∈ t, (interior (closedBall p.1 p.2)).Nonempty := fun p hp ↦
    (nonempty_ball.mpr hp.1).mono ball_subset_interior_closedBall
  have hFine : ∀ x ∈ U, ∀ ε > (0 : ℝ), ∃ p ∈ t, p.2 ≤ ε ∧ p.1 = x := by
    intro x hx ε hε
    obtain ⟨ρ, hρpos, hρsub⟩ := Metric.isOpen_iff.mp hU x hx
    let s : ℝ := min (min (ρ / 2) δ₀) ε
    have hspos : 0 < s := lt_min (lt_min (half_pos hρpos) hδ₀) hε
    refine ⟨(x, s), ⟨hspos, (min_le_left _ _).trans (min_le_right _ _), ?_⟩,
      min_le_right _ _, rfl⟩
    have hs_lt : s < ρ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
      (half_lt_self hρpos)
    exact (closedBall_subset_ball hs_lt).trans hρsub
  obtain ⟨u, hut, hu_count, hu_disj, hu_ae⟩ :=
    Vitali.exists_disjoint_covering_ae (volume : Measure E) U t (fun _ ↦ C) Prod.snd Prod.fst
      (fun p ↦ closedBall p.1 p.2) (fun _ _ ↦ Subset.rfl) hμB hInt
      (fun _ _ ↦ isClosed_closedBall) hFine
  have hu_inf : u.Infinite := by
    intro hu_fin
    have hne : (U \ ⋃ p ∈ u, closedBall p.1 p.2).Nonempty :=
      exists_mem_sdiff_biUnion_closedBall_of_finite hU hUne hu_fin (fun p hp ↦ (hut hp).2.2)
    have hopen : IsOpen (U \ ⋃ p ∈ u, closedBall p.1 p.2) :=
      hU.sdiff (hu_fin.isClosed_biUnion fun _ _ ↦ isClosed_closedBall)
    have hpos : 0 < volume (U \ ⋃ p ∈ u, closedBall p.1 p.2) := hopen.measure_pos volume hne
    exact hpos.ne' hu_ae
  have : Countable u := hu_count.to_subtype
  have : Infinite u := hu_inf.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := u)
  refine ⟨fun j ↦ (e j).val.1, fun j ↦ (e j).val.2, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun j ↦ (hut (e j).property).1,
      fun j ↦ ball_subset_closedBall.trans (hut (e j).property).2.2, ?_, ?_⟩
    · intro i j hij
      have hne : (e i : E × ℝ) ≠ (e j : E × ℝ) := fun h ↦ hij (e.injective (Subtype.ext h))
      exact (hu_disj (e i).property
        (e j).property hne).mono ball_subset_closedBall ball_subset_closedBall
    · have hEqUnion : (⋃ j, closedBall (e j).val.1 (e j).val.2) = ⋃ p ∈ u, closedBall p.1 p.2 := by
        ext x
        simp only [mem_iUnion, exists_prop]
        constructor
        · rintro ⟨j, hj⟩
          exact ⟨(e j).val, (e j).property, hj⟩
        · rintro ⟨p, hp, hxp⟩
          exact ⟨e.symm ⟨p, hp⟩, by simpa using hxp⟩
      have hsub : U \ ⋃ j, ball (e j).val.1 (e j).val.2 ⊆
          (U \ ⋃ p ∈ u, closedBall p.1 p.2) ∪ ⋃ j, sphere (e j).val.1 (e j).val.2 := by
        intro x hx
        rcases hx with ⟨hxU, hxnot⟩
        by_cases hcb : x ∈ ⋃ p ∈ u, closedBall p.1 p.2
        · right
          rw [← hEqUnion] at hcb
          rcases mem_iUnion.mp hcb with ⟨j, hxj⟩
          refine mem_iUnion.mpr ⟨j, ?_⟩
          rw [← closedBall_sdiff_ball]
          exact ⟨hxj, fun hb ↦ hxnot (mem_iUnion.mpr ⟨j, hb⟩)⟩
        · exact Or.inl ⟨hxU, hcb⟩
      exact measure_mono_null hsub (measure_union_null hu_ae
        (measure_iUnion_null fun j ↦ Measure.addHaar_sphere volume _ _))
  · exact fun j ↦ (hut (e j).property).2.1
  · exact fun j ↦ (hut (e j).property).2.2
  · intro i j hij
    have hne : (e i : E × ℝ) ≠ (e j : E × ℝ) := fun h ↦ hij (e.injective (Subtype.ext h))
    exact hu_disj (e i).property (e j).property hne

/-- Vitali exact ball-packing extension: any finite pairwise-disjoint family of closed balls
`closedBall (z i) (ρ i) ⊆ U` with `0 < ρ i ≤ δ₀` whose union leaves a nonempty complement in the
open set `U` extends (as the initial indices `0, ..., m - 1`) to a countable exact open-ball packing
of `U` with pairwise disjoint closed balls contained in `U` and radii at most `δ₀`. -/
theorem exists_isExactBallPacking_extending {U : Set E} (hU : IsOpen U) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {m : ℕ} (z : Fin m → E) (ρ : Fin m → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ δ₀)
    (hsub : ∀ i, closedBall (z i) (ρ i) ⊆ U)
    (hdisj : Pairwise (Function.onFun Disjoint fun i ↦ closedBall (z i) (ρ i)))
    (hrem : (U \ ⋃ i, closedBall (z i) (ρ i)).Nonempty) :
    ∃ (c : ℕ → E) (r : ℕ → ℝ),
      (∀ i : Fin m, c i.val = z i ∧ r i.val = ρ i) ∧
        IsExactBallPacking U c r ∧
        (∀ j, r j ≤ δ₀) ∧
        (∀ j, closedBall (c j) (r j) ⊆ U) ∧
        Pairwise (Function.onFun Disjoint fun j ↦ closedBall (c j) (r j)) := by
  let W : Set E := U \ ⋃ i, closedBall (z i) (ρ i)
  have hW_open : IsOpen W :=
    hU.sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall)
  obtain ⟨c', r', hpack', hr'_le, hcb'_sub, hcb'_disj⟩ :=
    exists_isExactBallPacking_of_isOpen hW_open hrem hδ₀
  let c : ℕ → E := fun j ↦
    match (finSumNatEquiv m).symm j with
    | Sum.inl i => z i
    | Sum.inr k => c' k
  let r : ℕ → ℝ := fun j ↦
    match (finSumNatEquiv m).symm j with
    | Sum.inl i => ρ i
    | Sum.inr k => r' k
  have hc_lt : ∀ i : Fin m, c i.val = z i := fun i ↦ by simp [c]
  have hr_lt : ∀ i : Fin m, r i.val = ρ i := fun i ↦ by simp [r]
  have hc_ge : ∀ k : ℕ, c (m + k) = c' k := fun k ↦ by simp [c]
  have hr_ge : ∀ k : ℕ, r (m + k) = r' k := fun k ↦ by simp [r]
  have hcb_disj : Pairwise (Function.onFun Disjoint fun j ↦ closedBall (c j) (r j)) := by
    intro j₁ j₂ hne
    change Disjoint (closedBall (c j₁) (r j₁)) (closedBall (c j₂) (r j₂))
    rcases lt_or_ge j₁ m with h₁ | h₁ <;> rcases lt_or_ge j₂ m with h₂ | h₂
    · let i₁ : Fin m := ⟨j₁, h₁⟩
      let i₂ : Fin m := ⟨j₂, h₂⟩
      have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Fin.val h)
      have hc1 : c j₁ = z i₁ := hc_lt i₁
      have hr1 : r j₁ = ρ i₁ := hr_lt i₁
      have hc2 : c j₂ = z i₂ := hc_lt i₂
      have hr2 : r j₂ = ρ i₂ := hr_lt i₂
      rw [hc1, hr1, hc2, hr2]
      exact hdisj hi
    · let i₁ : Fin m := ⟨j₁, h₁⟩
      have hj₂ : j₂ = m + (j₂ - m) := (Nat.add_sub_of_le h₂).symm
      rw [show c j₁ = z i₁ from hc_lt i₁, show r j₁ = ρ i₁ from hr_lt i₁,
        hj₂, hc_ge (j₂ - m), hr_ge (j₂ - m)]
      refine disjoint_right.mpr fun x hx ↦ ?_
      have hxW : x ∈ W := hcb'_sub (j₂ - m) hx
      exact fun hmem ↦ hxW.2 (mem_iUnion.mpr ⟨i₁, hmem⟩)
    · let i₂ : Fin m := ⟨j₂, h₂⟩
      have hj₁ : j₁ = m + (j₁ - m) := (Nat.add_sub_of_le h₁).symm
      rw [hj₁, hc_ge (j₁ - m), hr_ge (j₁ - m),
        show c j₂ = z i₂ from hc_lt i₂, show r j₂ = ρ i₂ from hr_lt i₂]
      refine disjoint_left.mpr fun x hx ↦ ?_
      have hxW : x ∈ W := hcb'_sub (j₁ - m) hx
      exact fun hmem ↦ hxW.2 (mem_iUnion.mpr ⟨i₂, hmem⟩)
    · have hj₁ : j₁ = m + (j₁ - m) := (Nat.add_sub_of_le h₁).symm
      have hj₂ : j₂ = m + (j₂ - m) := (Nat.add_sub_of_le h₂).symm
      have hk : j₁ - m ≠ j₂ - m := fun h ↦ hne (by omega)
      rw [hj₁, hj₂, hc_ge (j₁ - m), hr_ge (j₁ - m), hc_ge (j₂ - m), hr_ge (j₂ - m)]
      exact hcb'_disj hk
  have hcb_sub : ∀ j, closedBall (c j) (r j) ⊆ U := by
    intro j
    rcases lt_or_ge j m with hj | hj
    · let i : Fin m := ⟨j, hj⟩
      rw [show c j = z i from hc_lt i, show r j = ρ i from hr_lt i]
      exact hsub i
    · have hj' : j = m + (j - m) := (Nat.add_sub_of_le hj).symm
      rw [hj', hc_ge (j - m), hr_ge (j - m)]
      exact (hcb'_sub (j - m)).trans sdiff_subset
  refine ⟨c, r, fun i ↦ ⟨hc_lt i, hr_lt i⟩, ?_, ?_, hcb_sub, hcb_disj⟩
  · refine ⟨?_, fun j ↦ ball_subset_closedBall.trans (hcb_sub j),
      fun i j hij ↦ (hcb_disj hij).mono ball_subset_closedBall ball_subset_closedBall, ?_⟩
    · intro j
      rcases lt_or_ge j m with hj | hj
      · let i : Fin m := ⟨j, hj⟩
        rw [show r j = ρ i from hr_lt i]
        exact hρ_pos i
      · have hj' : j = m + (j - m) := (Nat.add_sub_of_le hj).symm
        rw [hj', hr_ge (j - m)]
        exact hpack'.radius_pos (j - m)
    · have hsub_null :
          U \ ⋃ j, ball (c j) (r j) ⊆
            (W \ ⋃ k, ball (c' k) (r' k)) ∪ ⋃ i : Fin m, sphere (z i) (ρ i) := by
        intro x hx
        rcases hx with ⟨hxU, hxnot⟩
        by_cases hxW : x ∈ W
        · left
          refine ⟨hxW, fun hmem ↦ ?_⟩
          rcases mem_iUnion.mp hmem with ⟨k, hxk⟩
          exact hxnot (mem_iUnion.mpr ⟨m + k, by rwa [hc_ge k, hr_ge k]⟩)
        · right
          have hmem : x ∈ ⋃ i, closedBall (z i) (ρ i) := by
            by_contra hnot
            exact hxW ⟨hxU, hnot⟩
          rcases mem_iUnion.mp hmem with ⟨i, hxi⟩
          refine mem_iUnion.mpr ⟨i, ?_⟩
          rw [← closedBall_sdiff_ball]
          refine ⟨hxi, fun hb ↦ ?_⟩
          exact hxnot (mem_iUnion.mpr ⟨i.val, by rwa [hc_lt i, hr_lt i]⟩)
      exact measure_mono_null hsub_null (measure_union_null hpack'.volume_sdiff_iUnion_eq_zero
        (measure_iUnion_null fun i ↦ Measure.addHaar_sphere volume (z i) (ρ i)))
  · intro j
    rcases lt_or_ge j m with hj | hj
    · let i : Fin m := ⟨j, hj⟩
      rw [show r j = ρ i from hr_lt i]
      exact hρ_le i
    · have hj' : j = m + (j - m) := (Nat.add_sub_of_le hj).symm
      rw [hj', hr_ge (j - m)]
      exact hr'_le (j - m)

end VitaliExtension

/-! ### Uniform-Radius Euclidean Grid Ball Packing -/

section UniformGridPacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform-radius Euclidean grid ball packing: in an $n$-dimensional real inner product space
($n \ge 1$), if $m \ge 1$ and $3 m \sqrt{n}\,\rho \le R$ with $\rho > 0$, then the open ball
$B(x_0, R)$ contains $m^n$ points whose pairwise distances are at least $3 \rho$, whose closed
balls of radius $\frac{3}{2} \rho$ lie inside $B(x_0, R)$, and whose closed balls of radius $\rho$
leave a nonempty complement in $B(x_0, R)$. -/
theorem exists_fin_disjoint_closedBall_subset_ball (hn : 1 ≤ finrank ℝ E) (x₀ : E)
    {R ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 1 ≤ m)
    (hR : 3 * (m : ℝ) * Real.sqrt (finrank ℝ E : ℝ) * ρ ≤ R) :
    ∃ z : Fin (m ^ finrank ℝ E) → E,
      (∀ i, closedBall (z i) (3 / 2 * ρ) ⊆ ball x₀ R) ∧
      (∀ i, closedBall (z i) ρ ⊆ ball x₀ R) ∧
      Pairwise (fun i j ↦ 3 * ρ ≤ dist (z i) (z j)) ∧
      Pairwise (Function.onFun Disjoint fun i ↦ closedBall (z i) ρ) ∧
      (ball x₀ R \ ⋃ i, closedBall (z i) ρ).Nonempty := by
  classical
  set n : ℕ := finrank ℝ E
  have hn_pos : 0 < n := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let b : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  have hcard : Fintype.card (Fin n → Fin m) = m ^ n := by
    simp [Fintype.card_fin]
  let e : Fin (m ^ n) ≃ (Fin n → Fin m) := (Fintype.equivFinOfCardEq hcard).symm
  let coord : Fin m → ℝ := fun k ↦ (3 * ρ) * ((k.val : ℝ) - ((m : ℝ) - 1) / 2)
  let gridVec : (Fin n → Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun f ↦ WithLp.toLp 2 (fun d ↦ coord (f d))
  let z : Fin (m ^ n) → E := fun i ↦ x₀ + b.repr.symm (gridVec (e i))
  have hcoord_abs : ∀ k : Fin m, |coord k| ≤ (3 / 2) * ((m : ℝ) - 1) * ρ := by
    intro k
    have hk_le : (k.val : ℝ) ≤ (m : ℝ) - 1 := by
      have : k.val + 1 ≤ m := k.isLt
      have : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have hk_nonneg : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hdiff : |(k.val : ℝ) - ((m : ℝ) - 1) / 2| ≤ ((m : ℝ) - 1) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    calc
      |coord k| = |3 * ρ| * |(k.val : ℝ) - ((m : ℝ) - 1) / 2| := abs_mul _ _
      _ = (3 * ρ) * |(k.val : ℝ) - ((m : ℝ) - 1) / 2| := by rw [abs_of_pos (by positivity)]
      _ ≤ (3 * ρ) * (((m : ℝ) - 1) / 2) := by gcongr
      _ = (3 / 2) * ((m : ℝ) - 1) * ρ := by ring
  have hdist_center : ∀ i, dist (z i) x₀ ≤ (3 / 2) * ((m : ℝ) - 1) * Real.sqrt (n : ℝ) * ρ := by
    intro i
    rw [dist_eq_norm, show z i - x₀ = b.repr.symm (gridVec (e i)) by simp [z],
      b.repr.symm.norm_map, EuclideanSpace.norm_eq]
    have hsum : (∑ d : Fin n, ‖gridVec (e i) d‖ ^ 2) ≤
        ((3 / 2) * ((m : ℝ) - 1) * Real.sqrt (n : ℝ) * ρ) ^ 2 := by
      have hterm : ∀ d : Fin n, ‖gridVec (e i) d‖ ^ 2 ≤ ((3 / 2) * ((m : ℝ) - 1) * ρ) ^ 2 := by
        intro d
        have hd : ‖gridVec (e i) d‖ = |coord (e i d)| := Real.norm_eq_abs _
        rw [hd]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_abs (e i d)) 2
      calc
        ∑ d : Fin n, ‖gridVec (e i) d‖ ^ 2 ≤
            ∑ _d : Fin n, ((3 / 2) * ((m : ℝ) - 1) * ρ) ^ 2 :=
          Finset.sum_le_sum fun d _ ↦ hterm d
        _ = (n : ℝ) * ((3 / 2) * ((m : ℝ) - 1) * ρ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((3 / 2) * ((m : ℝ) - 1) * Real.sqrt (n : ℝ) * ρ) ^ 2 := by
          have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          calc
            (n : ℝ) * ((3 / 2) * ((m : ℝ) - 1) * ρ) ^ 2 =
                (Real.sqrt (n : ℝ)) ^ 2 * ((3 / 2) * ((m : ℝ) - 1) * ρ) ^ 2 := by rw [hsq]
            _ = ((3 / 2) * ((m : ℝ) - 1) * Real.sqrt (n : ℝ) * ρ) ^ 2 := by ring
    have hrhs_nn : 0 ≤ (3 / 2) * ((m : ℝ) - 1) * Real.sqrt (n : ℝ) * ρ := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
      positivity
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hrhs_nn)
  have hcb_big : ∀ i, closedBall (z i) (3 / 2 * ρ) ⊆ ball x₀ R := by
    intro i y hy
    rw [mem_ball]
    have hdy : dist y (z i) ≤ 3 / 2 * ρ := mem_closedBall.mp hy
    have htri : dist y x₀ ≤ dist y (z i) + dist (z i) x₀ := dist_triangle y (z i) x₀
    have hstrict : (3 / 2) * ρ + (3 / 2) * ((m : ℝ) - 1) * Real.sqrt (n : ℝ) * ρ <
        3 * (m : ℝ) * Real.sqrt (n : ℝ) * ρ := by
      have hm1 : (0 : ℝ) < (m : ℝ) * Real.sqrt (n : ℝ) * ρ := by positivity
      have h1 : (3 / 2) * ρ ≤ (3 / 2) * Real.sqrt (n : ℝ) * ρ := by nlinarith
      nlinarith
    linarith [hdist_center i]
  have hcb_small : ∀ i, closedBall (z i) ρ ⊆ ball x₀ R := fun i ↦
    (closedBall_subset_closedBall (by linarith)).trans (hcb_big i)
  have hsep : Pairwise (fun i j ↦ 3 * ρ ≤ dist (z i) (z j)) := by
    intro i j hij
    have hene : e i ≠ e j := fun h ↦ hij (e.injective h)
    obtain ⟨d₀, hd₀⟩ : ∃ d : Fin n, e i d ≠ e j d := by
      by_contra hall
      push Not at hall
      exact hene (funext hall)
    have hdist_eq : dist (z i) (z j) = dist (gridVec (e i)) (gridVec (e j)) := by
      simp only [z, dist_add_left]
      exact b.repr.symm.dist_map _ _
    rw [hdist_eq, EuclideanSpace.dist_eq]
    have hcoord_sep : 3 * ρ ≤ dist (gridVec (e i) d₀) (gridVec (e j) d₀) := by
      have hval_ne : (e i d₀).val ≠ (e j d₀).val := fun h ↦ hd₀ (Fin.ext h)
      have habs_ge : (1 : ℝ) ≤ |((e i d₀).val : ℝ) - ((e j d₀).val : ℝ)| := by
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hle : (e i d₀).val + 1 ≤ (e j d₀).val := hlt
          have : ((e i d₀).val : ℝ) + 1 ≤ ((e j d₀).val : ℝ) := by exact_mod_cast hle
          rw [abs_of_neg (by linarith)]
          linarith
        · have hle : (e j d₀).val + 1 ≤ (e i d₀).val := hgt
          have : ((e j d₀).val : ℝ) + 1 ≤ ((e i d₀).val : ℝ) := by exact_mod_cast hle
          rw [abs_of_pos (by linarith)]
          linarith
      have hdiff : coord (e i d₀) - coord (e j d₀) =
          (3 * ρ) * (((e i d₀).val : ℝ) - ((e j d₀).val : ℝ)) := by
        simp only [coord]
        ring
      change 3 * ρ ≤ dist (coord (e i d₀)) (coord (e j d₀))
      rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    have hsq_le : (3 * ρ) ^ 2 ≤ ∑ d : Fin n, dist (gridVec (e i) d) (gridVec (e j) d) ^ 2 := by
      have hsingle : dist (gridVec (e i) d₀) (gridVec (e j) d₀) ^ 2 ≤
          ∑ d : Fin n, dist (gridVec (e i) d) (gridVec (e j) d) ^ 2 :=
        Finset.single_le_sum
          (f := fun d : Fin n ↦ dist (gridVec (e i) d) (gridVec (e j) d) ^ 2)
          (fun d _ ↦ sq_nonneg _) (Finset.mem_univ d₀)
      exact (pow_le_pow_left₀ (by positivity) hcoord_sep 2).trans hsingle
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ closedBall (z i) ρ) := by
    intro i j hij
    refine disjoint_left.mpr fun y hyi hyj ↦ ?_
    have h1 : dist (z i) y ≤ ρ := mem_closedBall'.mp hyi
    have h2 : dist y (z j) ≤ ρ := mem_closedBall.mp hyj
    have h3 : 3 * ρ ≤ dist (z i) (z j) := hsep hij
    linarith [dist_triangle (z i) y (z j)]
  have hrem : (ball x₀ R \ ⋃ i, closedBall (z i) ρ).Nonempty := by
    let d₀ : Fin n := ⟨0, hn_pos⟩
    let p : E := x₀ + ((3 / 2) * (m : ℝ) * Real.sqrt (n : ℝ) * ρ + (1 / 2) * ρ) • b d₀
    refine ⟨p, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, show p - x₀ =
          ((3 / 2) * (m : ℝ) * Real.sqrt (n : ℝ) * ρ + (1 / 2) * ρ) • b d₀ by simp [p],
        norm_smul, b.orthonormal.1 d₀, mul_one,
        Real.norm_of_nonneg (by positivity)]
      have h1 : (1 / 2) * ρ < (3 / 2) * (m : ℝ) * Real.sqrt (n : ℝ) * ρ := by
        have : (1 : ℝ) ≤ (m : ℝ) * Real.sqrt (n : ℝ) := by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          nlinarith
        nlinarith
      linarith
    · intro hmem
      rcases mem_iUnion.mp hmem with ⟨i, hi⟩
      have hdist_p : dist p x₀ =
          (3 / 2) * (m : ℝ) * Real.sqrt (n : ℝ) * ρ + (1 / 2) * ρ := by
        rw [dist_eq_norm, show p - x₀ =
            ((3 / 2) * (m : ℝ) * Real.sqrt (n : ℝ) * ρ + (1 / 2) * ρ) • b d₀ by simp [p],
          norm_smul, b.orthonormal.1 d₀, mul_one, Real.norm_of_nonneg (by positivity)]
      have hpi : dist p (z i) ≤ ρ := mem_closedBall.mp hi
      have htri : dist p x₀ ≤ dist p (z i) + dist (z i) x₀ := dist_triangle p (z i) x₀
      have hzi : dist (z i) x₀ ≤ (3 / 2) * ((m : ℝ) - 1) * Real.sqrt (n : ℝ) * ρ :=
        hdist_center i
      nlinarith
  exact ⟨z, hcb_big, hcb_small, hsep, hdisj, hrem⟩

/-- Explicit-count Euclidean ball packing corollary: whenever `6 * √n * ρ ≤ R` with `ρ > 0` in an
$n$-dimensional real inner product space ($n \ge 1$), there exists `M : ℕ` with
`(R / (6 * √n * ρ)) ^ n ≤ M` and `M` centers in `B(x₀, R)` whose closed balls of radius
`(3/2) * ρ` lie in `B(x₀, R)`, whose centers are `3 * ρ`-separated, and whose closed balls of
radius `ρ` leave a nonempty complement in `B(x₀, R)`. -/
theorem exists_fin_disjoint_closedBall_subset_ball_of_le (hn : 1 ≤ finrank ℝ E) (x₀ : E)
    {R ρ : ℝ} (hρ : 0 < ρ)
    (hR : 6 * Real.sqrt (finrank ℝ E : ℝ) * ρ ≤ R) :
    ∃ (M : ℕ) (z : Fin M → E),
      (R / (6 * Real.sqrt (finrank ℝ E : ℝ) * ρ)) ^ finrank ℝ E ≤ (M : ℝ) ∧
      (∀ i, closedBall (z i) (3 / 2 * ρ) ⊆ ball x₀ R) ∧
      (∀ i, closedBall (z i) ρ ⊆ ball x₀ R) ∧
      Pairwise (fun i j ↦ 3 * ρ ≤ dist (z i) (z j)) ∧
      Pairwise (Function.onFun Disjoint fun i ↦ closedBall (z i) ρ) ∧
      (ball x₀ R \ ⋃ i, closedBall (z i) ρ).Nonempty := by
  set n : ℕ := finrank ℝ E
  have hn_pos : 0 < n := by omega
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  set t : ℝ := R / (3 * Real.sqrt (n : ℝ) * ρ)
  have hdenom_pos : 0 < 3 * Real.sqrt (n : ℝ) * ρ := by positivity
  have ht_ge_two : (2 : ℝ) ≤ t := by
    rw [le_div_iff₀ hdenom_pos]
    linarith
  let m : ℕ := Nat.floor t
  have hm_ge_two : 2 ≤ m := Nat.le_floor ht_ge_two
  have hm_ge_one : 1 ≤ m := by omega
  have hm_le_t : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hRm : 3 * (m : ℝ) * Real.sqrt (n : ℝ) * ρ ≤ R := by
    have := (le_div_iff₀ hdenom_pos).mp hm_le_t
    linarith
  obtain ⟨z, hcb_big, hcb_small, hsep, hdisj, hrem⟩ :=
    exists_fin_disjoint_closedBall_subset_ball hn x₀ hρ hm_ge_one hRm
  refine ⟨m ^ n, z, ?_, hcb_big, hcb_small, hsep, hdisj, hrem⟩
  have hbase : R / (6 * Real.sqrt (n : ℝ) * ρ) ≤ (m : ℝ) := by
    have ht_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_two
    have hhalf : t / 2 ≤ (m : ℝ) := by linarith
    have heq : R / (6 * Real.sqrt (n : ℝ) * ρ) = t / 2 := by
      simp only [t]
      field_simp
      ring
    rwa [heq]
  have hbase_nn : 0 ≤ R / (6 * Real.sqrt (n : ℝ) * ρ) :=
    div_nonneg (by linarith [show (0 : ℝ) < 6 * Real.sqrt (n : ℝ) * ρ by positivity])
      (by positivity)
  calc
    (R / (6 * Real.sqrt (n : ℝ) * ρ)) ^ n ≤ (m : ℝ) ^ n :=
      pow_le_pow_left₀ hbase_nn hbase n
    _ = ((m ^ n : ℕ) : ℝ) := by push_cast; rfl

end UniformGridPacking

/-! ### Iterated Exact Ball-Packing Towers and Residual Measure Decay -/

section IteratedPackingBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- The union of concentric scaled open balls `B(c j, a * r j)` is open. -/
theorem isOpen_iUnion_scaled_ball (c : ℕ → E) (r : ℕ → ℝ) (a : ℝ) :
    IsOpen (⋃ j, ball (c j) (a * r j)) :=
  isOpen_iUnion fun _ ↦ isOpen_ball

/-- Every level `U k` of an iterated exact ball-packing tower starting from an open set `Ω` is
open. -/
theorem isOpen_iteratedPacking {Ω : Set E} (hΩ : IsOpen Ω) {a : ℝ}
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hU0 : U 0 = Ω)
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j)) :
    ∀ k, IsOpen (U k) := by
  intro k
  cases k with
  | zero => rwa [hU0]
  | succ k =>
    rw [hUsucc k]
    exact isOpen_iUnion fun _ ↦ isOpen_ball

variable [MeasureSpace E]

/-- The levels of an iterated exact ball-packing tower are antitone when `a ≤ 1`. -/
theorem antitone_iteratedPacking {a : ℝ} (ha : a ≤ 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k)) :
    Antitone U :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [hUsucc k]
    exact (hpack k).iUnion_scaled_ball_subset ha

/-- The concentric open annuli `B(c k j, r k j) \ closedBall (c k j) (a * r k j)` produced by an
iterated exact ball-packing tower are pairwise disjoint across all `(k, j) : ℕ × ℕ`. -/
theorem pairwise_disjoint_iteratedPacking_annuli {a : ℝ} (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k)) :
    Pairwise (Function.onFun Disjoint fun p : ℕ × ℕ ↦
      ball (c p.1 p.2) (r p.1 p.2) \ closedBall (c p.1 p.2) (a * r p.1 p.2)) := by
  have hanti : Antitone U := antitone_iteratedPacking ha1.le hUsucc hpack
  have hcross : ∀ {k₁ k₂ j₁ j₂ : ℕ}, k₁ < k₂ →
      Disjoint
        (ball (c k₁ j₁) (r k₁ j₁) \ closedBall (c k₁ j₁) (a * r k₁ j₁))
        (ball (c k₂ j₂) (r k₂ j₂) \ closedBall (c k₂ j₂) (a * r k₂ j₂)) := by
    intro k₁ k₂ j₁ j₂ hlt
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hxUk₂ : x ∈ U k₂ := (hpack k₂).ball_subset j₂ hx₂.1
    have hxUk₁_succ : x ∈ U (k₁ + 1) := hanti (Nat.succ_le_of_lt hlt) hxUk₂
    rw [hUsucc k₁] at hxUk₁_succ
    rcases mem_iUnion.mp hxUk₁_succ with ⟨j, hxj⟩
    by_cases hjj : j = j₁
    · subst hjj
      exact hx₁.2 (ball_subset_closedBall hxj)
    · have hxj_big : x ∈ ball (c k₁ j) (r k₁ j) :=
        ball_subset_ball (by nlinarith [(hpack k₁).radius_pos j]) hxj
      exact disjoint_left.mp ((hpack k₁).pairwise_disjoint hjj) hxj_big hx₁.1
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hne
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hcross hlt
  · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg (k₁, ·) h)
    exact ((hpack k₁).pairwise_disjoint hj).mono sdiff_subset sdiff_subset
  · exact (hcross hgt).symm

end IteratedPackingBasic

section IteratedPackingHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Geometric volume decay along an iterated exact ball-packing tower:
`volume (U k) = ENNReal.ofReal (a ^ (k * finrank ℝ E)) * volume Ω`. -/
theorem volume_iteratedPacking_eq {Ω : Set E} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hU0 : U 0 = Ω)
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k)) :
    ∀ k, volume (U k) = ENNReal.ofReal (a ^ (k * finrank ℝ E)) * volume Ω := by
  intro k
  induction k with
  | zero =>
    simp [hU0]
  | succ k ih =>
    rw [hUsucc k, (hpack k).volume_iUnion_scaled_ball_eq ha0 ha1, ih, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg ha0.le _), ← pow_add]
    congr 2
    ring

/-- When `Ω` has finite volume and `0 < a < 1` on a nontrivial space `E`, the union of all
concentric open annuli `B(c k j, r k j) \ closedBall (c k j) (a * r k j)` across all levels `k`
and indices `j` exhausts `Ω` up to a null set. -/
theorem volume_diff_iUnion_iteratedPacking_annuli_eq_zero [Nontrivial E]
    {Ω : Set E} (hΩfin : volume Ω ≠ ⊤) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hU0 : U 0 = Ω)
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k)) :
    volume (Ω \ ⋃ k, ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))) = 0 := by
  let A : ℕ → Set E := fun k ↦
    ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))
  let N : ℕ → Set E := fun k ↦ U k \ (U (k + 1) ∪ A k)
  have hN_null : ∀ k, volume (N k) = 0 := fun k ↦ by
    simp only [N, hUsucc k, A]
    exact (hpack k).volume_sdiff_scaled_ball_union_annuli_eq_zero a
  have hstep : ∀ n : ℕ, Ω \ (⋃ k, A k) ⊆ U n ∪ ⋃ k, N k := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact Or.inl (hU0.symm ▸ hx.1)
    | succ n ih =>
      intro x hx
      rcases ih hx with hxUn | hxN
      · by_cases hxSucc : x ∈ U (n + 1)
        · exact Or.inl hxSucc
        · refine Or.inr (mem_iUnion.mpr ⟨n, hxUn, ?_⟩)
          rintro (h1 | h2)
          · exact hxSucc h1
          · exact hx.2 (mem_iUnion.mpr ⟨n, h2⟩)
      · exact Or.inr hxN
  have hbound : ∀ n : ℕ,
      volume (Ω \ ⋃ k, A k) ≤ ENNReal.ofReal (a ^ (n * finrank ℝ E)) * volume Ω := fun n ↦ by
    calc
      volume (Ω \ ⋃ k, A k) ≤ volume (U n ∪ ⋃ k, N k) := measure_mono (hstep n)
      _ ≤ volume (U n) + volume (⋃ k, N k) := measure_union_le _ _
      _ = volume (U n) := by rw [measure_iUnion_null hN_null, add_zero]
      _ = ENNReal.ofReal (a ^ (n * finrank ℝ E)) * volume Ω :=
        volume_iteratedPacking_eq ha0 ha1 hU0 hUsucc hpack n
  have hdim_pos : 0 < finrank ℝ E := finrank_pos
  have ha_pow_lt : a ^ finrank ℝ E < 1 := pow_lt_one₀ ha0.le ha1 hdim_pos.ne'
  have htend_real : Tendsto (fun n : ℕ ↦ (a ^ finrank ℝ E) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg ha0.le _) ha_pow_lt
  have htend_enn :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (a ^ (n * finrank ℝ E)) * volume Ω) atTop (𝓝 0) := by
    have hpow : ∀ n : ℕ, a ^ (n * finrank ℝ E) = (a ^ finrank ℝ E) ^ n := fun n ↦ by
      rw [mul_comm, pow_mul]
    simp_rw [hpow]
    simpa only [ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal htend_real) (Or.inr hΩfin)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend_enn hbound)

end IteratedPackingHaar

/-! ### Concrete Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

/-- Positive witness: the open unit disk `ball 0 1` in `EuclideanSpace ℝ (Fin 2)` admits an exact
open-ball packing with radii bounded by `1 / 2` and pairwise disjoint closed balls inside the
disk. -/
theorem exists_isExactBallPacking_euclidean_ball_two :
    ∃ (c : ℕ → EuclideanSpace ℝ (Fin 2)) (r : ℕ → ℝ),
      IsExactBallPacking (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) c r ∧
        (∀ j, r j ≤ 1 / 2) ∧
        (∀ j, closedBall (c j) (r j) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
        Pairwise (Function.onFun Disjoint fun j ↦ closedBall (c j) (r j)) :=
  exists_isExactBallPacking_of_isOpen isOpen_ball (nonempty_ball.mpr zero_lt_one)
    (show (0 : ℝ) < 1 / 2 by norm_num)

/-- Negative witness: placing a single open ball `ball 0 (1 / 2)` inside `ball 0 1` in
`EuclideanSpace ℝ (Fin 2)` repeatedly fails `IsExactBallPacking`. -/
theorem not_isExactBallPacking_constant_half_ball_two :
    ¬ IsExactBallPacking (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (1 / 2 : ℝ)) := by
  intro h
  have hdisj : Disjoint (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :=
    h.pairwise_disjoint Nat.zero_ne_one
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) :=
    mem_ball_self (by norm_num)
  exact disjoint_left.mp hdisj hmem hmem

/-- Measure-exhaustion negative witness: even a single small ball `B(0, 1/2)` inside `B(0, 1)` in
`EuclideanSpace ℝ (Fin 2)` leaves a complement of strictly positive volume, showing that the
full-measure condition in `IsExactBallPacking` is non-vacuous. -/
theorem volume_ball_one_sdiff_ball_half_pos_two :
    0 < volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆
      ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := ball_subset_ball (by norm_num)
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
  have hlt : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) <
      volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_ball_fin_two]
    have hpi : ENNReal.ofReal Real.pi ≠ 0 :=
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
    have hpi_top : ENNReal.ofReal Real.pi ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 : (ENNReal.ofReal (1 / 2 : ℝ)) ^ 2 < (ENNReal.ofReal (1 : ℝ)) ^ 2 := by
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact ENNReal.mul_lt_mul_left hpi hpi_top h1
  exact tsub_pos_of_lt hlt

end ConcreteWitnesses

end MeasureTheory
