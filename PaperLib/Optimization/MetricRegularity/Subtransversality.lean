/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Set Subtransversality, Polyhedral Hoffman Regularity, and Hausdorff Excess Calculus

Local and global linear subtransversality for pairs of sets; extended directed Hausdorff excess
`VariationalAnalysis.eExcess`; convex-cone invariance and positive-excess ball-thickening
additivity; minimax support-function representation of `Metric.directedHausdorffDist`; and concrete
witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `VariationalAnalysis.AreSubtransversalAt`, `areSubtransversalAt_def`, `areSubtransversalAt_iff`,
  `areSubtransversalAt_symm`, `AreGloballySubtransversal`, `areGloballySubtransversal_def`,
  `areGloballySubtransversal_iff`, `areGloballySubtransversal_symm`,
  `AreGloballySubtransversal.nonempty_inter`, `AreGloballySubtransversal.areSubtransversalAt`,
  `areSubtransversalAt_iff_enlargement_infDist`, `areSubtransversalAt_iff_enlargement`,
  `areSubtransversalAt_of_mem_interior`, `areSubtransversalAt_of_convex_zero_mem_interior_sub`,
  `areGloballySubtransversal_of_isConvexPolyhedron`: subtransversality API and criteria.
* `VariationalAnalysis.eExcess`, `eExcess_def`, `eExcess_empty_left`,
  `eExcess_of_nonempty_empty_right`, `infEDist_le_eExcess`, `eExcess_le_iff`, `eExcess_mono_left`,
  `eExcess_antitone_right`, `eExcess_closure_right`, `eExcess_eq_zero_iff_subset`,
  `eExcess_ne_top_of_isBounded`, `toReal_eExcess_eq_directedHausdorffDist_of_ne_top`,
  `toReal_eExcess_eq_directedHausdorffDist`, `isClosed_add_of_isCompact`,
  `closedThickening_eq_add_smul_closedBall_of_nonneg`, `closedThickening_eq_add_smul_closedBall`,
  `eExcess_add_right_of_cone`, `directedHausdorffDist_add_right_of_cone`,
  `eExcess_add_smul_closedBall_of_pos`, `eExcess_closedThickening_of_pos`,
  `directedHausdorffDist_add_smul_closedBall_of_pos`,
  `directedHausdorffDist_eq_iSup_supportFun_sub`: excess calculus, thickening identities, and
  minimax support-function representation.
* `VariationalAnalysis.areGloballySubtransversal_nonpos_coord_finTwo_witness`,
  `not_areSubtransversalAt_tangent_closedBall_finTwo`: `EuclideanSpace ℝ (Fin 2)` witnesses.

## References

* Amos Uderzo, *On a robust approach to "split" feasibility problems: solvability and global
  error bound conditions*, arXiv:2505.01787 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Local and global subtransversality -/

section SubtransversalityDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Two subsets `S₁, S₂ : Set X` of a pseudometric space are **subtransversal at `s`** if there
exist `κ > 0` and `δ > 0` such that
`Metric.infDist x (S₁ ∩ S₂) ≤ κ * (Metric.infDist x S₁ + Metric.infDist x S₂)` for all
`x ∈ Metric.closedBall s δ`. -/
def AreSubtransversalAt (S₁ S₂ : Set X) (s : X) : Prop :=
  ∃ κ > 0, ∃ δ > 0, ∀ x ∈ Metric.closedBall s δ,
    Metric.infDist x (S₁ ∩ S₂) ≤ κ * (Metric.infDist x S₁ + Metric.infDist x S₂)

/-- Definitional unfolding of `VariationalAnalysis.AreSubtransversalAt`. -/
theorem areSubtransversalAt_def (S₁ S₂ : Set X) (s : X) :
    AreSubtransversalAt S₁ S₂ s =
      (∃ κ > 0, ∃ δ > 0, ∀ x ∈ Metric.closedBall s δ,
        Metric.infDist x (S₁ ∩ S₂) ≤ κ * (Metric.infDist x S₁ + Metric.infDist x S₂)) := rfl

/-- Logical characterization of `VariationalAnalysis.AreSubtransversalAt`. -/
@[simp, grind =]
theorem areSubtransversalAt_iff {S₁ S₂ : Set X} {s : X} :
    AreSubtransversalAt S₁ S₂ s ↔
      ∃ κ > 0, ∃ δ > 0, ∀ x ∈ Metric.closedBall s δ,
        Metric.infDist x (S₁ ∩ S₂) ≤ κ * (Metric.infDist x S₁ + Metric.infDist x S₂) := Iff.rfl

/-- Symmetry of local subtransversality in the two sets. -/
theorem areSubtransversalAt_symm {S₁ S₂ : Set X} {s : X} (h : AreSubtransversalAt S₁ S₂ s) :
    AreSubtransversalAt S₂ S₁ s := by
  rcases h with ⟨κ, hκ, δ, hδ, hbound⟩
  refine ⟨κ, hκ, δ, hδ, fun x hx ↦ ?_⟩
  rw [Set.inter_comm, add_comm (Metric.infDist x S₂)]; exact hbound x hx

/-- Two subsets `S₁, S₂ : Set X` of a pseudometric space are **globally subtransversal** if
`S₁ ∩ S₂` is nonempty and there exists `κ > 0` such that `Metric.infDist x (S₁ ∩ S₂) ≤ κ *
(Metric.infDist x S₁ + Metric.infDist x S₂)` for all `x : X`. -/
def AreGloballySubtransversal (S₁ S₂ : Set X) : Prop :=
  (S₁ ∩ S₂).Nonempty ∧ ∃ κ > 0, ∀ x : X,
    Metric.infDist x (S₁ ∩ S₂) ≤ κ * (Metric.infDist x S₁ + Metric.infDist x S₂)

/-- Definitional unfolding of `VariationalAnalysis.AreGloballySubtransversal`. -/
theorem areGloballySubtransversal_def (S₁ S₂ : Set X) :
    AreGloballySubtransversal S₁ S₂ =
      ((S₁ ∩ S₂).Nonempty ∧ ∃ κ > 0, ∀ x : X,
        Metric.infDist x (S₁ ∩ S₂) ≤ κ * (Metric.infDist x S₁ + Metric.infDist x S₂)) := rfl

/-- Logical characterization of `VariationalAnalysis.AreGloballySubtransversal`. -/
@[simp, grind =]
theorem areGloballySubtransversal_iff {S₁ S₂ : Set X} :
    AreGloballySubtransversal S₁ S₂ ↔
      (S₁ ∩ S₂).Nonempty ∧ ∃ κ > 0, ∀ x : X,
        Metric.infDist x (S₁ ∩ S₂) ≤ κ * (Metric.infDist x S₁ + Metric.infDist x S₂) := Iff.rfl

/-- Symmetry of global subtransversality in the two sets. -/
theorem areGloballySubtransversal_symm {S₁ S₂ : Set X}
    (h : AreGloballySubtransversal S₁ S₂) : AreGloballySubtransversal S₂ S₁ := by
  rcases h with ⟨hne, κ, hκ, hbound⟩
  refine ⟨Set.inter_comm S₁ S₂ ▸ hne, κ, hκ, fun x ↦ ?_⟩
  rw [Set.inter_comm, add_comm (Metric.infDist x S₂)]; exact hbound x

/-- Global subtransversality implies nonemptiness of `S₁ ∩ S₂`. -/
theorem AreGloballySubtransversal.nonempty_inter {S₁ S₂ : Set X}
    (h : AreGloballySubtransversal S₁ S₂) : (S₁ ∩ S₂).Nonempty := h.1

/-- Global subtransversality implies local subtransversality at every point `s : X`. -/
theorem AreGloballySubtransversal.areSubtransversalAt {S₁ S₂ : Set X}
    (h : AreGloballySubtransversal S₁ S₂) (s : X) : AreSubtransversalAt S₁ S₂ s :=
  let ⟨_, κ, hκ, hbound⟩ := h; ⟨κ, hκ, 1, zero_lt_one, fun x _ ↦ hbound x⟩

/-- Enlargement characterization of local subtransversality via `Metric.infDist` sublevel sets
whenever `S₁ ∩ S₂` is nonempty. -/
theorem areSubtransversalAt_iff_enlargement_infDist {S₁ S₂ : Set X} {s : X}
    (hne : (S₁ ∩ S₂).Nonempty) :
    AreSubtransversalAt S₁ S₂ s ↔
      ∃ η > 0, ∃ δ > 0, ∀ r ∈ Set.Ico (0 : ℝ) δ,
        {x : X | Metric.infDist x S₁ ≤ η * r} ∩
            {x : X | Metric.infDist x S₂ ≤ η * r} ∩ Metric.closedBall s δ ⊆
          {x : X | Metric.infDist x (S₁ ∩ S₂) ≤ r} := by
  constructor
  · rintro ⟨κ, hκ, δ, hδ, hbound⟩
    refine ⟨(2 * κ)⁻¹, inv_pos.mpr (by positivity), δ, hδ, fun r _ x ⟨⟨hx₁, hx₂⟩, hxB⟩ ↦ ?_⟩
    have hx₁' : Metric.infDist x S₁ ≤ (2 * κ)⁻¹ * r := hx₁
    have hx₂' : Metric.infDist x S₂ ≤ (2 * κ)⁻¹ * r := hx₂
    exact (hbound x hxB).trans ((mul_le_mul_of_nonneg_left (add_le_add hx₁' hx₂') hκ.le).trans_eq
      (by field_simp [hκ.ne']; ring))
  · rintro ⟨η, hη, δ, hδ, henlarge⟩
    by_cases hzero : Metric.infDist s S₁ = 0 ∧ Metric.infDist s S₂ = 0
    · refine ⟨η⁻¹, inv_pos.mpr hη, min (δ / 2) (η * δ / 2), by positivity, fun x hxB ↦ ?_⟩
      have hx_dist : dist x s ≤ min (δ / 2) (η * δ / 2) := Metric.mem_closedBall.mp hxB
      have hd₁ : Metric.infDist x S₁ ≤ η * δ / 2 :=
        (Metric.infDist_le_infDist_add_dist.trans (by rw [hzero.1, zero_add]; exact hx_dist)).trans
          (min_le_right _ _)
      have hd₂ : Metric.infDist x S₂ ≤ η * δ / 2 :=
        (Metric.infDist_le_infDist_add_dist.trans (by rw [hzero.2, zero_add]; exact hx_dist)).trans
          (min_le_right _ _)
      set m : ℝ := max (Metric.infDist x S₁) (Metric.infDist x S₂)
      have hr_mem : m / η ∈ Set.Ico (0 : ℝ) δ :=
        ⟨div_nonneg (le_max_of_le_left Metric.infDist_nonneg) hη.le,
          (div_lt_iff₀ hη).mpr (by linarith [max_le hd₁ hd₂, mul_pos hη hδ])⟩
      have hx_sub : Metric.infDist x (S₁ ∩ S₂) ≤ m / η := henlarge (m / η) hr_mem
        ⟨⟨(by simp only [Set.mem_ofPred_eq, mul_div_cancel₀ _ hη.ne']; exact le_max_left _ _),
          (by simp only [Set.mem_ofPred_eq, mul_div_cancel₀ _ hη.ne']; exact le_max_right _ _)⟩,
          Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (half_le_self hδ.le)) hxB⟩
      exact hx_sub.trans ((div_eq_inv_mul m η).le.trans (mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right Metric.infDist_nonneg)
          (le_add_of_nonneg_left Metric.infDist_nonneg)) (inv_nonneg.mpr hη.le)))
    · set c : ℝ := Metric.infDist s S₁ + Metric.infDist s S₂
      have hc_pos : 0 < c := by
        by_contra hc_np; push Not at hc_np
        exact hzero ⟨le_antisymm (by linarith [Metric.infDist_nonneg (x := s) (s := S₂)])
          Metric.infDist_nonneg,
          le_antisymm (by linarith [Metric.infDist_nonneg (x := s) (s := S₁)])
            Metric.infDist_nonneg⟩
      obtain ⟨z₀, hz₀⟩ := hne
      refine ⟨(c / 4 + dist s z₀ + 1) / (c / 2), by positivity, c / 4, by positivity,
        fun x hxB ↦ ?_⟩
      have hsx : dist s x ≤ c / 4 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hxB
      have h1 := Metric.infDist_le_infDist_add_dist (x := s) (y := x) (s := S₁)
      have h2 := Metric.infDist_le_infDist_add_dist (x := s) (y := x) (s := S₂)
      have hlow : c / 2 ≤ Metric.infDist x S₁ + Metric.infDist x S₂ := by dsimp only [c]; linarith
      have hup : Metric.infDist x (S₁ ∩ S₂) ≤ c / 4 + dist s z₀ + 1 :=
        (Metric.infDist_le_dist_of_mem hz₀).trans
          ((dist_triangle x s z₀).trans (by linarith [dist_comm x s]))
      exact hup.trans ((by rw [div_mul_cancel₀ _ (by positivity)] :
          c / 4 + dist s z₀ + 1 = ((c / 4 + dist s z₀ + 1) / (c / 2)) * (c / 2)).le.trans
        (mul_le_mul_of_nonneg_left hlow (by positivity)))

/-- If `s` lies in the interior of `S₁ ∩ S₂`, then `S₁` and `S₂` are subtransversal at `s`. -/
theorem areSubtransversalAt_of_mem_interior {S₁ S₂ : Set X} {s : X}
    (hs : s ∈ interior (S₁ ∩ S₂)) : AreSubtransversalAt S₁ S₂ s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  exact ⟨1, zero_lt_one, δ, hδ, fun x hx ↦ by
    rw [Metric.infDist_zero_of_mem (hball hx)]
    exact mul_nonneg zero_le_one (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)⟩

end SubtransversalityDefs

/-! ### Closed Minkowski sums and enlargement characterization -/

section ClosedThickeningAndEnlargement

/-- In a topological additive group, the Minkowski sum of a compact set and a closed set is
closed. -/
theorem isClosed_add_of_isCompact {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] {K Q : Set H} (hK : IsCompact K) (hQ : IsClosed Q) :
    IsClosed (K + Q) := hQ.add_left_of_isCompact hK

/-- In a finite-dimensional real normed space, the closed `r`-thickening `{y | infDist y S ≤ r}` of
a nonempty closed set `S` for `0 ≤ r` equals `S + r • Metric.closedBall 0 1`. -/
theorem closedThickening_eq_add_smul_closedBall_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {S : Set H} (hSne : S.Nonempty)
    (hScl : IsClosed S) {r : ℝ} (hr : 0 ≤ r) :
    {y : H | Metric.infDist y S ≤ r} = S + r • Metric.closedBall 0 1 := by
  rw [smul_unitClosedBall_of_nonneg hr]; ext y
  refine ⟨fun hy ↦ ?_, fun ⟨x, hxS, z, hz, hxzy⟩ ↦ hxzy ▸ (Metric.infDist_le_dist_of_mem hxS).trans
    (by simpa [dist_eq_norm, Metric.mem_closedBall] using hz)⟩
  obtain ⟨x, hxS, hxy⟩ := hScl.exists_infDist_eq_dist hSne y
  exact Set.mem_add.mpr ⟨x, hxS, y - x, by
    simpa [Metric.mem_closedBall, dist_eq_norm, hxy, dist_comm] using hy, add_sub_cancel x y⟩

/-- In a finite-dimensional real normed space, the closed `r`-thickening `{y | infDist y S ≤ r}` of
a nonempty closed set `S` for `0 < r` equals `S + r • Metric.closedBall 0 1`. -/
theorem closedThickening_eq_add_smul_closedBall {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {S : Set H} (hSne : S.Nonempty)
    (hScl : IsClosed S) {r : ℝ} (hr : 0 < r) :
    {y : H | Metric.infDist y S ≤ r} = S + r • Metric.closedBall 0 1 :=
  closedThickening_eq_add_smul_closedBall_of_nonneg hSne hScl hr.le

/-- Minkowski-enlargement characterization of local subtransversality for closed sets in a
finite-dimensional real normed space. -/
theorem areSubtransversalAt_iff_enlargement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S₁ S₂ : Set E} {s : E} (hne : (S₁ ∩ S₂).Nonempty)
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) :
    AreSubtransversalAt S₁ S₂ s ↔
      ∃ η > 0, ∃ δ > 0, ∀ r ∈ Set.Ico (0 : ℝ) δ,
        (S₁ + (η * r) • Metric.closedBall 0 1) ∩
            (S₂ + (η * r) • Metric.closedBall 0 1) ∩ Metric.closedBall s δ ⊆
          (S₁ ∩ S₂) + r • Metric.closedBall 0 1 := by
  rw [areSubtransversalAt_iff_enlargement_infDist hne]
  refine exists_congr fun η ↦ and_congr_right fun hη ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ by
      rw [closedThickening_eq_add_smul_closedBall_of_nonneg (hne.mono inter_subset_left) hS₁
          (mul_nonneg hη.le hr.1), closedThickening_eq_add_smul_closedBall_of_nonneg
          (hne.mono inter_subset_right) hS₂ (mul_nonneg hη.le hr.1),
        closedThickening_eq_add_smul_closedBall_of_nonneg hne (hS₁.inter hS₂) hr.1]

end ClosedThickeningAndEnlargement

/-! ### Convex difference-interior and polyhedral Hoffman criteria -/

section SubtransversalityCriteria

private lemma exists_mem_inter_dist_le_of_convex_basis {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (b : Module.Basis (Fin d) ℝ E) {S₁ S₂ : Set E}
    (hS₁ : Convex ℝ S₁) (hS₂ : Convex ℝ S₂) {uPos uNeg vPos vNeg : Fin d → E}
    (huPos : ∀ i, uPos i ∈ S₁) (huNeg : ∀ i, uNeg i ∈ S₁)
    (hvPos : ∀ i, vPos i ∈ S₂) (hvNeg : ∀ i, vNeg i ∈ S₂)
    {ε C K : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hdiffPos : ∀ i, uPos i - vPos i = ε • b i)
    (hdiffNeg : ∀ i, uNeg i - vNeg i = -(ε • b i))
    (hcoord : ∀ w : E, ∑ i : Fin d, |b.coord i w| ≤ C * ‖w‖)
    {x y₁ y₂ : E} (hy₁ : y₁ ∈ S₁) (hy₂ : y₂ ∈ S₂)
    (hx_u : ∀ i, ‖x - uPos i‖ ≤ K ∧ ‖x - uNeg i‖ ≤ K) :
    ∃ z ∈ S₁ ∩ S₂, ‖x - z‖ ≤ (1 + K * (C / ε)) * (dist x y₁ + dist x y₂) := by
  classical
  let w : E := y₂ - y₁
  let σ : ℝ := ∑ i : Fin d, |b.coord i w| / ε
  have hσ_nn : 0 ≤ σ := Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) hε.le
  let t : ℝ := (1 + σ)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith)
  have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let wt : Option (Fin d) → ℝ := fun | none => t | some i => t * (|b.coord i w| / ε)
  let uPt : Fin d → E := fun i ↦ if 0 ≤ b.coord i w then uPos i else uNeg i
  let vPt : Fin d → E := fun i ↦ if 0 ≤ b.coord i w then vPos i else vNeg i
  let p₁ : Option (Fin d) → E := fun | none => y₁ | some i => uPt i
  let p₂ : Option (Fin d) → E := fun | none => y₂ | some i => vPt i
  have hw_nn : ∀ k, 0 ≤ wt k := by
    rintro (_ | i); exacts [ht_pos.le, mul_nonneg ht_pos.le (div_nonneg (abs_nonneg _) hε.le)]
  have hw_sum : ∑ k, wt k = 1 := by
    rw [Fintype.sum_option]
    have hmul : wt none + ∑ i, wt (some i) = t * (1 + σ) := by
      simp only [wt, σ, ← Finset.mul_sum]; ring
    rw [hmul, inv_mul_cancel₀ (by linarith)]
  let z₁ : E := ∑ k, wt k • p₁ k; let z₂ : E := ∑ k, wt k • p₂ k
  have hz₁ : z₁ ∈ S₁ := hS₁.sum_mem (fun k _ ↦ hw_nn k) hw_sum fun k _ ↦ by
    rcases k with _ | i; · exact hy₁
    · dsimp only [p₁, uPt]; split_ifs <;> [exact huPos i; exact huNeg i]
  have hz₂ : z₂ ∈ S₂ := hS₂.sum_mem (fun k _ ↦ hw_nn k) hw_sum fun k _ ↦ by
    rcases k with _ | i; · exact hy₂
    · dsimp only [p₂, vPt]; split_ifs <;> [exact hvPos i; exact hvNeg i]
  have hdiff : ∀ i, wt (some i) • (uPt i - vPt i) = (t * b.coord i w) • b i := fun i ↦ by
    dsimp only [wt, uPt, vPt]
    by_cases hci : 0 ≤ b.coord i w
    · rw [ite_eq_left hci, ite_eq_left hci, hdiffPos i, abs_of_nonneg hci, smul_smul]
      congr 1; field_simp [hε.ne']
    · have hlt := lt_of_not_ge hci
      rw [ite_eq_right hci, ite_eq_right hci, hdiffNeg i, abs_of_neg hlt, smul_neg, smul_smul,
        ← neg_smul]
      congr 1; field_simp [hε.ne']
  have hz_eq : z₁ = z₂ := by
    rw [← sub_eq_zero]
    calc
      z₁ - z₂ = ∑ k, wt k • (p₁ k - p₂ k) := by simp only [z₁, z₂, smul_sub, Finset.sum_sub_distrib]
      _ = t • (-w) + ∑ i, wt (some i) • (uPt i - vPt i) := by
          rw [Fintype.sum_option]; simp only [wt, p₁, p₂, show y₁ - y₂ = -w by
            dsimp only [w]; abel]
      _ = t • (-w) + t • ∑ i, b.coord i w • b i := by simp_rw [hdiff, ← smul_smul, Finset.smul_sum]
      _ = 0 := by
          simp_rw [Module.Basis.coord_apply]; rw [b.sum_repr w, smul_neg, neg_add_cancel]
  have hx_dec : x - z₁ = t • (x - y₁) + ∑ i, wt (some i) • (x - uPt i) := by
    have hx_sum : ∑ k : Option (Fin d), wt k • x = x := by
      rw [← Finset.sum_smul, hw_sum, one_smul]
    calc
      x - z₁ = ∑ k, wt k • (x - p₁ k) := by
          conv_lhs => rw [← hx_sum]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (smul_sub (wt k) x (p₁ k)).symm
      _ = t • (x - y₁) + ∑ i, wt (some i) • (x - uPt i) := by
          rw [Fintype.sum_option]
  have hw_n : ‖w‖ ≤ dist x y₁ + dist x y₂ := by
    rw [show w = (x - y₁) - (x - y₂) by dsimp only [w]; abel]
    exact (norm_sub_le (x - y₁) (x - y₂)).trans_eq (by rw [dist_eq_norm, dist_eq_norm])
  have hσ_bd : σ ≤ (C / ε) * (dist x y₁ + dist x y₂) := by
    calc
      σ = (∑ i, |b.coord i w|) / ε := (Finset.sum_div _ _ _).symm
      _ ≤ (C * ‖w‖) / ε := div_le_div_of_nonneg_right (hcoord w) hε.le
      _ = (C / ε) * ‖w‖ := by ring
      _ ≤ (C / ε) * (dist x y₁ + dist x y₂) :=
          mul_le_mul_of_nonneg_left hw_n (div_nonneg hC hε.le)
  have hsum_c : ∑ i, wt (some i) ≤ σ :=
    (by dsimp only [wt, σ]; rw [← Finset.mul_sum] : ∑ i, wt (some i) = t * σ).trans_le
      ((mul_le_mul_of_nonneg_right ht_le hσ_nn).trans_eq (one_mul σ))
  refine ⟨z₁, ⟨hz₁, hz_eq ▸ hz₂⟩, ?_⟩
  calc
    ‖x - z₁‖ ≤ ‖t • (x - y₁)‖ + ‖∑ i, wt (some i) • (x - uPt i)‖ := by
        rw [hx_dec]; exact norm_add_le _ _
    _ ≤ t * ‖x - y₁‖ + ∑ i, ‖wt (some i) • (x - uPt i)‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; exact add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ dist x y₁ + ∑ i, wt (some i) * K := by
        refine add_le_add
          ((mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)).trans_eq
            (by rw [one_mul, dist_eq_norm]))
          (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hw_nn (some i))]
        exact mul_le_mul_of_nonneg_left
          (by dsimp only [uPt]; split_ifs <;> [exact (hx_u i).1; exact (hx_u i).2])
          (hw_nn (some i))
    _ = dist x y₁ + (∑ i, wt (some i)) * K := by rw [← Finset.sum_mul]
    _ ≤ (dist x y₁ + dist x y₂) + σ * K :=
        add_le_add (le_add_of_nonneg_right dist_nonneg) (mul_le_mul_of_nonneg_right hsum_c hK)
    _ ≤ (dist x y₁ + dist x y₂) + ((C / ε) * (dist x y₁ + dist x y₂)) * K := by gcongr
    _ = (1 + K * (C / ε)) * (dist x y₁ + dist x y₂) := by ring

/-- In a finite-dimensional real normed space, if `S₁` and `S₂` are convex, `s ∈ S₁ ∩ S₂`, and
`0 ∈ interior (S₁ - S₂)`, then `S₁` and `S₂` are subtransversal at `s`. -/
theorem areSubtransversalAt_of_convex_zero_mem_interior_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S₁ S₂ : Set E} {s : E}
    (hS₁ : Convex ℝ S₁) (hS₂ : Convex ℝ S₂) (hs : s ∈ S₁ ∩ S₂)
    (hzero : (0 : E) ∈ interior (S₁ - S₂)) : AreSubtransversalAt S₁ S₂ s := by
  classical
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  let d : ℕ := Module.finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  let denom : ℝ := 1 + ∑ i : Fin d, ‖b i‖
  have hdenom_pos : 0 < denom :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let ε : ℝ := ρ / denom
  have hε_pos : 0 < ε := div_pos hρ hdenom_pos
  have hball_mem : ∀ i : Fin d, ε * ‖b i‖ ≤ ρ := fun i ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ i)
    calc
      ε * ‖b i‖ ≤ ε * denom :=
          mul_le_mul_of_nonneg_left (by dsimp only [denom]; linarith) hε_pos.le
      _ = ρ := div_mul_cancel₀ ρ hdenom_pos.ne'
  have hmem : ∀ v : E, ‖v‖ ≤ ρ → v ∈ S₁ - S₂ :=
    fun v hv ↦ hball (by simpa [Metric.mem_closedBall, dist_zero_right] using hv)
  choose uPos huPos₁ vPos hvPos₂ hdiffPos using fun i : Fin d ↦ Set.mem_sub.mp
    (hmem (ε • b i) (by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]; exact hball_mem i))
  choose uNeg huNeg₁ vNeg hvNeg₂ hdiffNeg using fun i : Fin d ↦ Set.mem_sub.mp
    (hmem (-(ε • b i)) (by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]; exact hball_mem i))
  let coordCLM : Fin d → (E →L[ℝ] ℝ) := fun i ↦
    { toLinearMap := b.coord i, cont := (b.coord i).continuous_of_finiteDimensional }
  let C : ℝ := 1 + ∑ i : Fin d, ‖coordCLM i‖
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hcoord_sum : ∀ w : E, ∑ i : Fin d, |b.coord i w| ≤ C * ‖w‖ := fun w ↦ by
    calc
      ∑ i : Fin d, |b.coord i w| ≤ ∑ i : Fin d, ‖coordCLM i‖ * ‖w‖ := Finset.sum_le_sum fun i _ ↦
        by simpa [coordCLM, Real.norm_eq_abs] using (coordCLM i).le_opNorm w
      _ = (∑ i : Fin d, ‖coordCLM i‖) * ‖w‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg w)
  let K : ℝ := 1 + ∑ i : Fin d, (‖s - uPos i‖ + ‖s - uNeg i‖)
  have hK_pos : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
  let κ : ℝ := 1 + K * (C / ε)
  have hκ_pos : 0 < κ :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hK_pos.le (div_nonneg hC_pos.le hε_pos.le))
  refine ⟨κ, hκ_pos, 1, zero_lt_one, fun x hxBall ↦ ?_⟩
  have hxs : ‖x - s‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxBall
  have hx_u : ∀ i : Fin d, ‖x - uPos i‖ ≤ K ∧ ‖x - uNeg i‖ ≤ K := fun i ↦ by
    have hsum := Finset.single_le_sum
      (fun j _ ↦ add_nonneg (norm_nonneg (s - uPos j)) (norm_nonneg (s - uNeg j)))
      (Finset.mem_univ i)
    have h1 : ‖s - uPos i‖ ≤ ∑ j, (‖s - uPos j‖ + ‖s - uNeg j‖) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hsum
    have h2 : ‖s - uNeg i‖ ≤ ∑ j, (‖s - uPos j‖ + ‖s - uNeg j‖) :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans hsum
    exact ⟨(norm_sub_le_norm_sub_add_norm_sub x s (uPos i)).trans (by dsimp only [K]; linarith),
      (norm_sub_le_norm_sub_add_norm_sub x s (uNeg i)).trans (by dsimp only [K]; linarith)⟩
  have happrox : ∀ η > 0,
      Metric.infDist x (S₁ ∩ S₂) ≤ κ * (Metric.infDist x S₁ + Metric.infDist x S₂) + 2 * κ * η :=
    fun η hη ↦ by
      obtain ⟨y₁, hy₁, hdy₁⟩ := (Metric.infDist_lt_iff ⟨s, hs.1⟩).mp (lt_add_of_pos_right _ hη)
      obtain ⟨y₂, hy₂, hdy₂⟩ := (Metric.infDist_lt_iff ⟨s, hs.2⟩).mp (lt_add_of_pos_right _ hη)
      obtain ⟨z, hz, hxz⟩ := exists_mem_inter_dist_le_of_convex_basis b hS₁ hS₂ huPos₁ huNeg₁
        hvPos₂ hvNeg₂ hε_pos hC_pos.le hK_pos.le hdiffPos hdiffNeg hcoord_sum hy₁ hy₂ hx_u
      calc
        Metric.infDist x (S₁ ∩ S₂) ≤ ‖x - z‖ :=
            (Metric.infDist_le_dist_of_mem hz).trans_eq (dist_eq_norm x z)
        _ ≤ κ * (dist x y₁ + dist x y₂) := hxz
        _ ≤ κ * ((Metric.infDist x S₁ + η) + (Metric.infDist x S₂ + η)) := by gcongr
        _ = κ * (Metric.infDist x S₁ + Metric.infDist x S₂) + 2 * κ * η := by ring
  by_contra hgt; push Not at hgt
  set gap : ℝ := Metric.infDist x (S₁ ∩ S₂) - κ * (Metric.infDist x S₁ + Metric.infDist x S₂)
  have h := happrox (gap / (4 * κ)) (by positivity)
  have h2k : 2 * κ * (gap / (4 * κ)) = gap / 2 := by field_simp [hκ_pos.ne']; ring
  linarith [sub_pos.mpr hgt]

private lemma sum_max_inner_sub_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (a : Fin m → E) (b : Fin m → ℝ) {x y : E} (hy : ∀ i, ⟪a i, y⟫ ≤ b i) :
    ∑ i : Fin m, (max 0 (⟪a i, x⟫ - b i)) ^ 2 ≤ (∑ i : Fin m, ‖a i‖ ^ 2) * dist x y ^ 2 := by
  calc
    ∑ i, (max 0 (⟪a i, x⟫ - b i)) ^ 2 ≤ ∑ i, (‖a i‖ * dist x y) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_le_sq'
          (by linarith [le_max_left 0 (⟪a i, x⟫ - b i),
            mul_nonneg (norm_nonneg (a i)) (dist_nonneg (x := x) (y := y))])
          (max_le (mul_nonneg (norm_nonneg _) dist_nonneg)
            ((by rw [inner_sub_right]; linarith [hy i] : ⟪a i, x⟫ - b i ≤ ⟪a i, x - y⟫).trans
              ((real_inner_le_norm (a i) (x - y)).trans_eq (by rw [← dist_eq_norm]))))
    _ = (∑ i, ‖a i‖ ^ 2) * dist x y ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]

/-- Every pair of convex polyhedra with nonempty intersection in a finite-dimensional real inner
product space is globally subtransversal, via Hoffman's error bound. -/
theorem areGloballySubtransversal_of_isConvexPolyhedron {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P₁ P₂ : Set E}
    (hP₁ : TauCeti.IsConvexPolyhedron P₁) (hP₂ : TauCeti.IsConvexPolyhedron P₂)
    (hne : (P₁ ∩ P₂).Nonempty) : AreGloballySubtransversal P₁ P₂ := by
  obtain ⟨m₁, a₁, b₁, rfl⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hP₁
  obtain ⟨m₂, a₂, b₂, rfl⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hP₂
  let a : Fin m₁ ⊕ Fin m₂ → E := Sum.elim a₁ a₂
  let b : Fin m₁ ⊕ Fin m₂ → ℝ := Sum.elim b₁ b₂
  have hinter_eq :
      {x : E | ∀ i : Fin m₁, ⟪a₁ i, x⟫ ≤ b₁ i} ∩ {x : E | ∀ j : Fin m₂, ⟪a₂ j, x⟫ ≤ b₂ j} =
        {x : E | ∀ k : Fin m₁ ⊕ Fin m₂, ⟪a k, x⟫ ≤ b k} := by ext x; simp [a, b, Sum.forall]
  have hne' : ({x : E | ∀ k : Fin m₁ ⊕ Fin m₂, ⟪a k, x⟫ ≤ b k}).Nonempty := by rwa [← hinter_eq]
  obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound a b hne'
  let M₁ : ℝ := ∑ i : Fin m₁, ‖a₁ i‖ ^ 2; let M₂ : ℝ := ∑ j : Fin m₂, ‖a₂ j‖ ^ 2
  let M : ℝ := Real.sqrt (M₁ + M₂) + 1
  have hM₁ : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM₂ : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  refine ⟨hne, c * M, mul_pos hc_pos hM_pos, fun x ↦ ?_⟩
  obtain ⟨y₁, hy₁, hdy₁⟩ := hP₁.isClosed.exists_infDist_eq_dist (hne.mono Set.inter_subset_left) x
  obtain ⟨y₂, hy₂, hdy₂⟩ := hP₂.isClosed.exists_infDist_eq_dist (hne.mono Set.inter_subset_right) x
  set d₁ : ℝ := Metric.infDist x {x | ∀ i, ⟪a₁ i, x⟫ ≤ b₁ i}
  set d₂ : ℝ := Metric.infDist x {x | ∀ j, ⟪a₂ j, x⟫ ≤ b₂ j}
  have hd₁ : 0 ≤ d₁ := Metric.infDist_nonneg; have hd₂ : 0 ≤ d₂ := Metric.infDist_nonneg
  have hM_sq : M₁ + M₂ ≤ M ^ 2 :=
    (Real.sq_sqrt (by linarith)).symm.le.trans (sq_le_sq' (by linarith [Real.sqrt_nonneg (M₁ + M₂)])
      (le_add_of_nonneg_right zero_le_one))
  have hsq : ∑ k : Fin m₁ ⊕ Fin m₂, (max 0 (⟪a k, x⟫ - b k)) ^ 2 ≤ (M * (d₁ + d₂)) ^ 2 := by
    rw [Fintype.sum_sum_type]
    have hd_sq₁ : d₁ ^ 2 ≤ (d₁ + d₂) ^ 2 := by nlinarith
    have hd_sq₂ : d₂ ^ 2 ≤ (d₁ + d₂) ^ 2 := by nlinarith
    calc
      ∑ i, (max 0 (⟪a₁ i, x⟫ - b₁ i)) ^ 2 + ∑ j, (max 0 (⟪a₂ j, x⟫ - b₂ j)) ^ 2
          ≤ M₁ * d₁ ^ 2 + M₂ * d₂ ^ 2 := add_le_add
            ((sum_max_inner_sub_sq_le a₁ b₁ hy₁).trans_eq (by rw [← hdy₁]))
            ((sum_max_inner_sub_sq_le a₂ b₂ hy₂).trans_eq (by rw [← hdy₂]))
      _ ≤ M₁ * (d₁ + d₂) ^ 2 + M₂ * (d₁ + d₂) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hd_sq₁ hM₁) (mul_le_mul_of_nonneg_left hd_sq₂ hM₂)
      _ ≤ M ^ 2 * (d₁ + d₂) ^ 2 := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right hM_sq (sq_nonneg _)
      _ = (M * (d₁ + d₂)) ^ 2 := by ring
  have hsqrt : Real.sqrt (∑ k : Fin m₁ ⊕ Fin m₂, (max 0 (⟪a k, x⟫ - b k)) ^ 2) ≤ M * (d₁ + d₂) :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hM_pos.le (add_nonneg hd₁ hd₂)))
  let p := GameTheory.hilbertProjection {x : E | ∀ k, ⟪a k, x⟫ ≤ b k} hne'
    (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
    (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex x
  rw [hinter_eq]
  calc
    Metric.infDist x {x : E | ∀ k, ⟪a k, x⟫ ≤ b k} ≤ ‖x - p‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (GameTheory.hilbertProjection_mem _ hne' _ _ x)
    _ ≤ c * (M * (d₁ + d₂)) := (hc x).trans (mul_le_mul_of_nonneg_left hsqrt hc_pos.le)
    _ = (c * M) * (d₁ + d₂) := by ring

end SubtransversalityCriteria

/-! ### Extended directed Hausdorff excess and convex-cone / support calculus -/

section ExtendedExcess

variable {X : Type*} [PseudoEMetricSpace X]

/-- Extended directed Hausdorff excess `⨆ y ∈ S, Metric.infEDist y Q` from `S` to `Q` in a
pseudoemetric space, taking values in `ℝ≥0∞`. -/
noncomputable def eExcess (S Q : Set X) : ℝ≥0∞ := ⨆ y ∈ S, Metric.infEDist y Q

/-- Definitional unfolding of `VariationalAnalysis.eExcess`. -/
theorem eExcess_def (S Q : Set X) : eExcess S Q = ⨆ y ∈ S, Metric.infEDist y Q := rfl

/-- The extended directed Hausdorff excess from the empty set vanishes. -/
@[simp] theorem eExcess_empty_left (Q : Set X) : eExcess (∅ : Set X) Q = 0 := by simp [eExcess_def]

/-- The extended directed Hausdorff excess from any nonempty set to the empty set is `⊤`. -/
theorem eExcess_of_nonempty_empty_right {S : Set X} (hS : S.Nonempty) :
    eExcess S (∅ : Set X) = ⊤ := by
  obtain ⟨y, hy⟩ := hS; rw [eExcess_def, eq_top_iff]; exact le_iSup₂_of_le y hy (by simp)

/-- Pointwise `Metric.infEDist` at any `y ∈ S` is bounded above by `eExcess S Q`. -/
theorem infEDist_le_eExcess {S Q : Set X} {y : X} (hy : y ∈ S) :
    Metric.infEDist y Q ≤ eExcess S Q := le_biSup (fun z ↦ Metric.infEDist z Q) hy

/-- Upper-bound characterization of `VariationalAnalysis.eExcess`. -/
theorem eExcess_le_iff {S Q : Set X} {r : ℝ≥0∞} :
    eExcess S Q ≤ r ↔ ∀ y ∈ S, Metric.infEDist y Q ≤ r := iSup₂_le_iff

/-- Monotonicity of `VariationalAnalysis.eExcess` in the source set. -/
@[gcongr] theorem eExcess_mono_left {S₁ S₂ Q : Set X} (h : S₁ ⊆ S₂) : eExcess S₁ Q ≤ eExcess S₂ Q :=
  eExcess_le_iff.mpr fun _ hy ↦ infEDist_le_eExcess (h hy)

/-- Antitonicity of `VariationalAnalysis.eExcess` in the target set. -/
@[gcongr] theorem eExcess_antitone_right {S Q₁ Q₂ : Set X} (h : Q₁ ⊆ Q₂) :
    eExcess S Q₂ ≤ eExcess S Q₁ :=
  eExcess_le_iff.mpr fun _ hy ↦ (Metric.infEDist_anti h).trans (infEDist_le_eExcess hy)

/-- Replacing the target set by its closure preserves `VariationalAnalysis.eExcess`. -/
@[simp] theorem eExcess_closure_right (S Q : Set X) : eExcess S (closure Q) = eExcess S Q := by
  simp [eExcess_def, Metric.infEDist_closure]

/-- For a closed target `Q`, `eExcess S Q = 0` holds if and only if `S ⊆ Q`. -/
theorem eExcess_eq_zero_iff_subset {S Q : Set X} (hQ : IsClosed Q) : eExcess S Q = 0 ↔ S ⊆ Q := by
  rw [← nonpos_iff_eq_zero, eExcess_le_iff]
  refine forall₂_congr fun _ _ ↦ ?_
  rw [nonpos_iff_eq_zero, ← Metric.mem_iff_infEDist_zero_of_closed hQ]
end ExtendedExcess

section ExtendedExcessPseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

private lemma bddAbove_image_infDist_of_eExcess_ne_top {S Q : Set X}
    (hfin : eExcess S Q ≠ ⊤) : BddAbove ((fun x ↦ Metric.infDist x Q) '' S) :=
  ⟨(eExcess S Q).toReal, fun _ ⟨_, hx, hx'⟩ ↦
    hx' ▸ ENNReal.toReal_mono hfin (infEDist_le_eExcess hx)⟩

/-- If `S` is bounded and `Q` is nonempty, then `eExcess S Q ≠ ⊤`. -/
theorem eExcess_ne_top_of_isBounded {S Q : Set X} (hS : Bornology.IsBounded S)
    (hQ : Q.Nonempty) : eExcess S Q ≠ ⊤ := by
  obtain ⟨q, hq⟩ := hQ; obtain ⟨R, hR⟩ := hS.subset_closedBall q
  have hle : eExcess S Q ≤ ENNReal.ofReal (max R 0) := eExcess_le_iff.mpr fun y hy ↦
    (Metric.infEDist_le_edist_of_mem hq).trans (by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal ((Metric.mem_closedBall.mp (hR hy)).trans (le_max_left R 0)))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Whenever `Q` is nonempty and `eExcess S Q ≠ ⊤`, `(eExcess S Q).toReal` coincides with
`Metric.directedHausdorffDist S Q`. -/
theorem toReal_eExcess_eq_directedHausdorffDist_of_ne_top {S Q : Set X} (hQ : Q.Nonempty)
    (hfin : eExcess S Q ≠ ⊤) : (eExcess S Q).toReal = Metric.directedHausdorffDist S Q := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · refine le_antisymm ?_ (Metric.directedHausdorffDist_def S Q ▸
      csSup_le (hSne.image _) fun _ ⟨x, hx, hx'⟩ ↦
        hx' ▸ ENNReal.toReal_mono hfin (infEDist_le_eExcess hx))
    refine ENNReal.toReal_le_of_le_ofReal Metric.directedHausdorffDist_nonneg
      (eExcess_le_iff.mpr fun x hx ↦ ?_)
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hQ)]
    exact ENNReal.ofReal_le_ofReal (Metric.directedHausdorffDist_def S Q ▸
      le_csSup (bddAbove_image_infDist_of_eExcess_ne_top hfin) ⟨x, hx, rfl⟩)

/-- Bridge between `VariationalAnalysis.eExcess` and `Metric.directedHausdorffDist` for a bounded
source `S` and nonempty target `Q`. -/
theorem toReal_eExcess_eq_directedHausdorffDist {S Q : Set X} (hS : Bornology.IsBounded S)
    (hQ : Q.Nonempty) : (eExcess S Q).toReal = Metric.directedHausdorffDist S Q :=
  toReal_eExcess_eq_directedHausdorffDist_of_ne_top hQ (eExcess_ne_top_of_isBounded hS hQ)

end ExtendedExcessPseudoMetric

/-! ### Cone invariance and positive-excess thickening additivity -/

section ConeAndThickeningCalculus

/-- Adding a cone-like set `Q` (`0 ∈ Q` and `Q + Q ⊆ Q`) on the right to `S` preserves
`VariationalAnalysis.eExcess`: `eExcess (S + Q) Q = eExcess S Q`. -/
theorem eExcess_add_right_of_cone {H : Type*} [SeminormedAddCommGroup H] (S : Set H)
    {Q : Set H} (h0 : (0 : H) ∈ Q) (hadd : Q + Q ⊆ Q) :
    eExcess (S + Q) Q = eExcess S Q := by
  refine le_antisymm ?_ (eExcess_mono_left fun y hyS ↦ ⟨y, hyS, 0, h0, add_zero y⟩)
  rw [eExcess_le_iff]
  rintro _ ⟨y, hyS, q₁, hq₁, rfl⟩
  refine le_trans (Metric.le_infEDist.mpr fun q₂ hq₂ ↦ ?_) (infEDist_le_eExcess hyS)
  exact (Metric.infEDist_le_edist_of_mem (hadd (Set.add_mem_add hq₂ hq₁))).trans_eq
    (by simp only [eDist_eq_eNorm_sub, add_sub_add_right_eq_sub])

/-- Adding a cone-like set `Q` (`0 ∈ Q` and `Q + Q ⊆ Q`) on the right to a bounded set `S`
preserves `Metric.directedHausdorffDist`. -/
theorem directedHausdorffDist_add_right_of_cone {H : Type*} [SeminormedAddCommGroup H]
    {S Q : Set H} (hS : Bornology.IsBounded S) (h0 : (0 : H) ∈ Q) (hadd : Q + Q ⊆ Q) :
    Metric.directedHausdorffDist (S + Q) Q = Metric.directedHausdorffDist S Q := by
  have hQne : Q.Nonempty := ⟨0, h0⟩
  have hfin : eExcess S Q ≠ ⊤ := eExcess_ne_top_of_isBounded hS hQne
  have hfin' : eExcess (S + Q) Q ≠ ⊤ := by rwa [eExcess_add_right_of_cone S h0 hadd]
  rw [← toReal_eExcess_eq_directedHausdorffDist_of_ne_top hQne hfin',
    ← toReal_eExcess_eq_directedHausdorffDist_of_ne_top hQne hfin,
    eExcess_add_right_of_cone S h0 hadd]

private lemma infDist_hilbertProjection_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Q : Set H} (hQne : Q.Nonempty) (hQcomp : IsComplete Q)
    (hQconv : Convex ℝ Q) (y : H) :
    Metric.infDist y Q = ‖y - GameTheory.hilbertProjection Q hQne hQcomp hQconv y‖ := by
  rw [GameTheory.norm_sub_hilbertProjection_eq_iInf, Metric.infDist_eq_iInf]
  exact iInf_congr fun q ↦ dist_eq_norm y q.val

private lemma infEDist_add_smul_eq_of_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H} (hQne : Q.Nonempty) (hQcl : IsClosed Q)
    (hQconv : Convex ℝ Q) {r : ℝ} (hr : 0 ≤ r) {y : H} (hy : 0 < Metric.infEDist y Q) :
    ∃ z ∈ r • Metric.closedBall (0 : H) 1,
      Metric.infEDist (y + z) Q = Metric.infEDist y Q + ENNReal.ofReal r := by
  set p : H := GameTheory.hilbertProjection Q hQne hQcl.isComplete hQconv y
  have hd_eq : Metric.infDist y Q = ‖y - p‖ :=
    infDist_hilbertProjection_eq hQne hQcl.isComplete hQconv y
  have hy_ne_top : Metric.infEDist y Q ≠ ⊤ := Metric.infEDist_ne_top hQne
  have hd_pos : 0 < ‖y - p‖ := by rw [← hd_eq]; exact ENNReal.toReal_pos hy.ne' hy_ne_top
  set d : ℝ := ‖y - p‖; let z : H := r • (d⁻¹ • (y - p))
  have hz_mem : z ∈ r • Metric.closedBall (0 : H) 1 := by
    rw [smul_unitClosedBall_of_nonneg hr, Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_of_nonneg hr, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne', mul_one]
  have hcomb : (y + z) - p = (1 + r * d⁻¹) • (y - p) := by
    dsimp only [z]; rw [add_sub_right_comm, smul_smul, add_smul, one_smul]
  have hcoeff : 0 ≤ 1 + r * d⁻¹ :=
    add_nonneg zero_le_one (mul_nonneg hr (inv_nonneg.mpr hd_pos.le))
  have hp_proj : p = GameTheory.hilbertProjection Q hQne hQcl.isComplete hQconv (y + z) := by
    rw [GameTheory.eq_hilbertProjection_iff hQne hQcl.isComplete hQconv]
    refine ⟨GameTheory.hilbertProjection_mem Q hQne hQcl.isComplete hQconv y, fun q hq ↦ ?_⟩
    rw [hcomb, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff
      (GameTheory.inner_hilbertProjection_le_zero hQne hQcl.isComplete hQconv y hq)
  have hdist_yz : Metric.infDist (y + z) Q = d + r := by
    rw [infDist_hilbertProjection_eq hQne hQcl.isComplete hQconv (y + z), ← hp_proj,
      hcomb, norm_smul, Real.norm_of_nonneg hcoeff]
    have hinv : d⁻¹ * d = 1 := inv_mul_cancel₀ hd_pos.ne'
    dsimp only [d] at *; rw [show (1 + r * d⁻¹) * d = d + r * (d⁻¹ * d) by ring, hinv, mul_one]
  refine ⟨z, hz_mem, ?_⟩
  rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hQne),
    ← ENNReal.ofReal_toReal hy_ne_top, ← Metric.infDist, ← Metric.infDist,
    hdist_yz, hd_eq, ENNReal.ofReal_add hd_pos.le hr]

/-- In a Hilbert space, if `Q` is nonempty, closed, and convex, `0 ≤ r`, and `0 < eExcess S Q`,
then adding the closed ball `r • Metric.closedBall 0 1` adds `ENNReal.ofReal r` to the excess:
`eExcess (S + r • Metric.closedBall 0 1) Q = eExcess S Q + ENNReal.ofReal r`. -/
theorem eExcess_add_smul_closedBall_of_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S Q : Set H} (hQne : Q.Nonempty)
    (hQcl : IsClosed Q) (hQconv : Convex ℝ Q) {r : ℝ} (hr : 0 ≤ r)
    (hpos : 0 < eExcess S Q) :
    eExcess (S + r • Metric.closedBall 0 1) Q = eExcess S Q + ENNReal.ofReal r := by
  refine le_antisymm (eExcess_le_iff.mpr ?_) ?_
  · rintro _ ⟨y, hyS, z, hz, rfl⟩
    rw [smul_unitClosedBall_of_nonneg hr, Metric.mem_closedBall, dist_zero_right] at hz
    exact Metric.infEDist_le_infEDist_add_edist.trans (add_le_add (infEDist_le_eExcess hyS)
      (by simpa [edist_dist, dist_eq_norm] using ENNReal.ofReal_le_ofReal hz))
  · rcases eq_or_ne (eExcess S Q) ⊤ with htop | hfin
    · rw [htop, top_add]
      exact htop ▸ eExcess_mono_left fun y hy ↦ ⟨y, hy, 0, by
        rw [smul_unitClosedBall_of_nonneg hr, Metric.mem_closedBall, dist_self]; exact hr,
        add_zero y⟩
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨y, hy⟩ := lt_iSup_iff.mp (max_lt hpos
        (ENNReal.sub_lt_self hfin hpos.ne' (ENNReal.coe_pos.mpr hε).ne'))
      by_cases hyS : y ∈ S
      · simp only [hyS, iSup_pos] at hy
        obtain ⟨z, hz, heq⟩ := infEDist_add_smul_eq_of_pos hQne hQcl hQconv hr
          ((le_max_left 0 _).trans_lt hy)
        have hsum : eExcess S Q + ENNReal.ofReal r ≤ Metric.infEDist (y + z) Q + (ε : ℝ≥0∞) :=
          (add_le_add (tsub_le_iff_right.mp ((le_max_right 0 _).trans hy.le)) le_rfl).trans_eq
            (by rw [add_right_comm, heq])
        exact hsum.trans (add_le_add (infEDist_le_eExcess (Set.add_mem_add hyS hz)) le_rfl)
      · simp only [hyS, iSup_false] at hy; exact absurd hy (not_lt_of_ge bot_le)

/-- In a Hilbert space, if `Q` is nonempty, closed, and convex, `0 ≤ r`, and `0 < eExcess S Q`,
then the excess from the closed `r`-thickening `{y | infDist y S ≤ r}` to `Q` equals
`eExcess S Q + ENNReal.ofReal r`. -/
theorem eExcess_closedThickening_of_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S Q : Set H} (hQne : Q.Nonempty)
    (hQcl : IsClosed Q) (hQconv : Convex ℝ Q) {r : ℝ} (hr : 0 ≤ r)
    (hpos : 0 < eExcess S Q) :
    eExcess {y : H | Metric.infDist y S ≤ r} Q = eExcess S Q + ENNReal.ofReal r := by
  have hSne : S.Nonempty := by
    by_contra hmt; rw [Set.not_nonempty_iff_eq_empty] at hmt; simp [hmt] at hpos
  refine le_antisymm (eExcess_le_iff.mpr fun w hw ↦ ?_) ?_
  · have hw_edist : Metric.infEDist w S ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hSne)]; exact ENNReal.ofReal_le_ofReal hw
    have htri : Metric.infEDist w Q ≤ eExcess S Q + Metric.infEDist w S := by
      rcases eq_or_ne (eExcess S Q) ⊤ with htop | _
      · simp [htop]
      · exact tsub_le_iff_left.mp (Metric.le_infEDist.mpr fun y hyS ↦ tsub_le_iff_left.mpr
          (Metric.infEDist_le_infEDist_add_edist.trans
            (add_le_add (infEDist_le_eExcess hyS) (le_refl (edist w y)))))
    exact htri.trans (add_le_add le_rfl hw_edist)
  · rw [← eExcess_add_smul_closedBall_of_pos hQne hQcl hQconv hr hpos]
    refine eExcess_mono_left ?_
    rintro _ ⟨y, hyS, z, hz, rfl⟩
    rw [smul_unitClosedBall_of_nonneg hr, Metric.mem_closedBall, dist_zero_right] at hz
    exact (Metric.infDist_le_dist_of_mem hyS).trans (by simpa [dist_eq_norm] using hz)

/-- In a Hilbert space, if `S` is bounded, `Q` is nonempty, closed, and convex, `0 ≤ r`, and
`0 < Metric.directedHausdorffDist S Q`, then
`Metric.directedHausdorffDist (S + r • Metric.closedBall 0 1) Q =
Metric.directedHausdorffDist S Q + r`. -/
theorem directedHausdorffDist_add_smul_closedBall_of_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S Q : Set H} (hS : Bornology.IsBounded S)
    (hQne : Q.Nonempty) (hQcl : IsClosed Q) (hQconv : Convex ℝ Q) {r : ℝ} (hr : 0 ≤ r)
    (hpos : 0 < Metric.directedHausdorffDist S Q) :
    Metric.directedHausdorffDist (S + r • Metric.closedBall 0 1) Q =
      Metric.directedHausdorffDist S Q + r := by
  have hepos : 0 < eExcess S Q := by
    rw [← toReal_eExcess_eq_directedHausdorffDist hS hQne] at hpos
    exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hpos
  have hSbdd' : Bornology.IsBounded (S + r • Metric.closedBall (0 : H) 1) := by
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : H)
    refine (Metric.isBounded_iff_subset_closedBall (0 : H)).mpr ⟨max R 0 + r, ?_⟩
    rintro _ ⟨y, hyS, z, hz, rfl⟩
    rw [smul_unitClosedBall_of_nonneg hr, Metric.mem_closedBall, dist_zero_right] at hz
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le y z).trans
      (add_le_add ((mem_closedBall_zero_iff.mp (hR hyS)).trans (le_max_left R 0)) hz)
  rw [← toReal_eExcess_eq_directedHausdorffDist hSbdd' hQne,
    ← toReal_eExcess_eq_directedHausdorffDist hS hQne,
    eExcess_add_smul_closedBall_of_pos hQne hQcl hQconv hr hepos,
    ENNReal.toReal_add (eExcess_ne_top_of_isBounded hS hQne) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr]

end ConeAndThickeningCalculus

/-! ### Minimax support-function representation of directed Hausdorff distance -/

section SupportRepresentation

private lemma ereal_coe_sInf_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (g '' s)) :
    ((sInf (g '' s) : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) := by
  apply le_antisymm (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩))
  obtain ⟨x₀, hx₀⟩ := hs; obtain ⟨b, hb⟩ := hbdd
  have hm : (((⨅ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) :=
    EReal.coe_toReal (lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)).ne
      (lt_of_lt_of_le (EReal.bot_lt_coe b)
        (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hb ⟨x, hx, rfl⟩))).ne'
  rw [← hm, EReal.coe_le_coe_iff]
  exact le_csInf ⟨g x₀, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hx'⟩ ↦
    hx' ▸ EReal.coe_le_coe_iff.mp (hm.trans_le (iInf₂_le x hx))

private lemma ereal_coe_sSup_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    ((sSup (g '' s) : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) := by
  apply le_antisymm _ (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩))
  obtain ⟨x₀, hx₀⟩ := hs; obtain ⟨B, hB⟩ := hbdd
  have hm : (((⨆ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) :=
    EReal.coe_toReal
      (lt_of_le_of_lt (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩))
        (EReal.coe_lt_top B)).ne
      (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le x₀ hx₀ le_rfl)).ne'
  rw [← hm, EReal.coe_le_coe_iff]
  exact csSup_le ⟨g x₀, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hx'⟩ ↦
    hx' ▸ EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans_eq hm.symm)

private lemma coe_norm_eq_iSup_inner_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : H) :
    (‖v‖ : EReal) = ⨆ u ∈ Metric.closedBall (0 : H) 1, (⟪v, u⟫ : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_)
  · by_cases hv : v = 0
    · subst hv; exact le_iSup₂_of_le (0 : H) (Metric.mem_closedBall_self zero_le_one) (by simp)
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine le_iSup₂_of_le (‖v‖⁻¹ • v) (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']) ?_
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, EReal.coe_le_coe_iff]
      have hEq : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by field_simp [hv_pos.ne']
      rw [hEq]
  · rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact (real_inner_le_norm v u).trans
      ((mul_le_mul_of_nonneg_left hu (norm_nonneg v)).trans_eq (mul_one ‖v‖))

private lemma iSup_iInf_inner_sub_eq_supportFun_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S Q : Set H} (hQne : Q.Nonempty) (u : H) :
    (⨆ y ∈ S, ⨅ q ∈ Q, (⟪y - q, u⟫ : EReal)) =
      supportFun (innerₗ H) S u - supportFun (innerₗ H) Q u := by
  have hQ_ne_bot : supportFun (innerₗ H) Q u ≠ ⊥ := by
    obtain ⟨q₀, hq₀⟩ := hQne
    exact (lt_of_lt_of_le (EReal.bot_lt_coe _)
      (by simpa only [innerₗ_apply_apply] using le_supportFun (innerₗ H) hq₀ u)).ne'
  rcases eq_or_ne (supportFun (innerₗ H) Q u) ⊤ with htop | hfin
  · rw [htop, EReal.sub_top]
    refine le_antisymm (iSup₂_le fun y _ ↦ ?_) bot_le
    rw [le_bot_iff, iInf_eq_bot]
    intro b hb
    induction b using EReal.rec with
    | bot => exact absurd hb (lt_irrefl _)
    | coe r =>
      obtain ⟨q, hq⟩ := iSup_eq_top.mp
        (by simpa only [supportFun_apply, innerₗ_apply_apply] using htop :
          (⨆ q ∈ Q, (⟪q, u⟫ : EReal)) = ⊤) (⟪y, u⟫ - r : ℝ) (EReal.coe_lt_top _)
      by_cases hqQ : q ∈ Q
      · refine ⟨q, ?_⟩
        simp only [hqQ, iSup_pos, iInf_pos, EReal.coe_lt_coe_iff] at hq ⊢
        rw [inner_sub_left]; linarith
      · simp [hqQ] at hq
    | top =>
      obtain ⟨q₀, hq₀⟩ := hQne; exact ⟨q₀, by simp only [hq₀, iInf_pos]; exact EReal.coe_lt_top _⟩
  · set a : ℝ := (supportFun (innerₗ H) Q u).toReal
    have ha_eq : (a : EReal) = supportFun (innerₗ H) Q u := EReal.coe_toReal hfin hQ_ne_bot
    have hinner_eq : ∀ y : H,
        (⨅ q ∈ Q, (⟪y - q, u⟫ : EReal)) = (⟪y, u⟫ : EReal) - (a : EReal) := fun y ↦ by
      refine le_antisymm ?_ (le_iInf₂ fun q hqQ ↦ ?_)
      · rw [← EReal.coe_sub]
        refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
        rw [EReal.coe_lt_coe_iff] at hr
        have hlt_a : ((⟪y, u⟫ - r : ℝ) : EReal) < supportFun (innerₗ H) Q u := by
          rw [← ha_eq, EReal.coe_lt_coe_iff]; linarith
        rw [supportFun_apply] at hlt_a
        obtain ⟨q, hq⟩ := lt_iSup_iff.mp hlt_a
        by_cases hqQ : q ∈ Q
        · simp only [hqQ, iSup_pos, innerₗ_apply_apply, EReal.coe_lt_coe_iff] at hq
          exact (iInf₂_le q hqQ).trans (EReal.coe_le_coe_iff.mpr (by rw [inner_sub_left]; linarith))
        · simp only [hqQ, iSup_false] at hq; exact absurd hq (not_lt_of_ge bot_le)
      · have hq_le : ⟪q, u⟫ ≤ a := by
          rw [← EReal.coe_le_coe_iff, ha_eq]
          simpa only [innerₗ_apply_apply] using le_supportFun (innerₗ H) hqQ u
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff, inner_sub_left]; linarith
    simp_rw [hinner_eq, ← ha_eq]
    refine le_antisymm
      (iSup₂_le fun y hyS ↦ EReal.sub_le_sub
        (by simpa only [innerₗ_apply_apply] using le_supportFun (innerₗ H) hyS u) le_rfl)
      ((EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a))).2 ?_)
    rw [supportFun_apply]
    refine iSup₂_le fun y hyS ↦ (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot a))
      (.inl (EReal.coe_ne_top a))).1 ?_
    exact le_iSup₂_of_le y hyS (by simp only [innerₗ_apply_apply, le_rfl])

/-- **Minimax support-function representation of directed Hausdorff distance**: in a
finite-dimensional real inner product space, for a nonempty bounded set `S` and a nonempty convex
set `Q`,
`((Metric.directedHausdorffDist S Q : ℝ) : EReal) = ⨆ u ∈ Metric.closedBall (0 : H) 1,
VariationalAnalysis.supportFun (innerₗ H) S u - VariationalAnalysis.supportFun (innerₗ H) Q u`. -/
theorem directedHausdorffDist_eq_iSup_supportFun_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {S Q : Set H} (hSne : S.Nonempty)
    (hSbdd : Bornology.IsBounded S) (hQne : Q.Nonempty) (hQconv : Convex ℝ Q) :
    ((Metric.directedHausdorffDist S Q : ℝ) : EReal) =
      ⨆ u ∈ Metric.closedBall (0 : H) 1,
        supportFun (innerₗ H) S u - supportFun (innerₗ H) Q u := by
  have hdh_coe :
      ((Metric.directedHausdorffDist S Q : ℝ) : EReal) = ⨆ y ∈ S, (Metric.infDist y Q : EReal) :=
    (Metric.directedHausdorffDist_def S Q).symm ▸ ereal_coe_sSup_image hSne
      (bddAbove_image_infDist_of_eExcess_ne_top (eExcess_ne_top_of_isBounded hSbdd hQne))
  have hinfDist_coe : ∀ y : H, (Metric.infDist y Q : EReal) =
      ⨆ u ∈ Metric.closedBall (0 : H) 1, ⨅ q ∈ Q, (⟪y - q, u⟫ : EReal) := fun y ↦ by
    have hinf_eq : (Metric.infDist y Q : EReal) = ⨅ q ∈ Q, (‖y - q‖ : EReal) := by
      have hglb : Metric.infDist y Q = sInf ((fun q ↦ dist y q) '' Q) :=
        (Metric.isGLB_infDist hQne).sInf_eq.symm
      rw [hglb, ereal_coe_sInf_image hQne ⟨0, by rintro _ ⟨q, _, rfl⟩; exact dist_nonneg⟩]
      exact iInf_congr fun q ↦ iInf_congr fun _ ↦ by rw [dist_eq_norm]
    have hminimax := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn (E := H) (F := H)
      (X := Q) (Y := Metric.closedBall 0 1) (L := fun q u ↦ ⟪y - q, u⟫)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (convex_closedBall 0 1) (isCompact_closedBall 0 1)
      (fun u _ ↦ ((continuous_const.sub continuous_id).inner continuous_const).continuousOn)
      (fun u _ ↦ ⟨hQconv, fun q₁ _ q₂ _ a b _ _ hab ↦ by
        simp only [smul_eq_mul]
        rw [show y - (a • q₁ + b • q₂) = a • (y - q₁) + b • (y - q₂) by
          calc
            y - (a • q₁ + b • q₂) = (a + b) • y - (a • q₁ + b • q₂) := by rw [hab, one_smul]
            _ = a • (y - q₁) + b • (y - q₂) := by simp only [add_smul, smul_sub]; abel,
          inner_add_left, real_inner_smul_left, real_inner_smul_left]⟩)
      (fun q _ ↦ (continuous_const.inner continuous_id).continuousOn)
      (fun q _ ↦ ⟨convex_closedBall 0 1, fun u₁ _ u₂ _ a b _ _ _ ↦ by
        simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]; exact le_rfl⟩)
    exact hinf_eq.trans ((iInf_congr fun q ↦ iInf_congr fun _ ↦
      coe_norm_eq_iSup_inner_closedBall (y - q)).trans hminimax.symm)
  rw [hdh_coe]; simp_rw [hinfDist_coe]
  have hswap :
      (⨆ y ∈ S, ⨆ u ∈ Metric.closedBall (0 : H) 1, ⨅ q ∈ Q, (⟪y - q, u⟫ : EReal)) =
        ⨆ u ∈ Metric.closedBall (0 : H) 1, ⨆ y ∈ S, ⨅ q ∈ Q, (⟪y - q, u⟫ : EReal) :=
    le_antisymm
      (iSup₂_le fun y hy ↦ iSup₂_le fun u hu ↦ le_iSup₂_of_le u hu (le_iSup₂_of_le y hy le_rfl))
      (iSup₂_le fun u hu ↦ iSup₂_le fun y hy ↦ le_iSup₂_of_le y hy (le_iSup₂_of_le u hu le_rfl))
  rw [hswap]
  exact iSup_congr fun u ↦ iSup_congr fun _ ↦ iSup_iInf_inner_sub_eq_supportFun_sub hQne u

end SupportRepresentation

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the two coordinate half-spaces `{x | x 0 ≤ 0}`
and `{x | x 1 ≤ 0}` are globally subtransversal. -/
theorem areGloballySubtransversal_nonpos_coord_finTwo_witness :
    AreGloballySubtransversal
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0}
      {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0} :=
  areGloballySubtransversal_of_isConvexPolyhedron
    (TauCeti.isConvexPolyhedron_setOf_le (EuclideanSpace.proj (0 : Fin 2)).toContinuousAffineMap)
    (TauCeti.isConvexPolyhedron_setOf_le (EuclideanSpace.proj (1 : Fin 2)).toContinuousAffineMap)
    ⟨0, by simp, by simp⟩

private lemma infDist_closedBall_finTwo_le {x c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 1 ≤ R) (hxc : ‖x - c‖ = R) :
    Metric.infDist x (Metric.closedBall c 1) ≤ R - 1 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let y : EuclideanSpace ℝ (Fin 2) := c + R⁻¹ • (x - c)
  have hy_mem : y ∈ Metric.closedBall c 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, show y - c = R⁻¹ • (x - c) by dsimp only [y]; abel,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hxc, inv_mul_cancel₀ hR_pos.ne']
  have hxy : dist x y = R - 1 := by
    have hdiff : x - y = (1 - R⁻¹) • (x - c) := by
      dsimp only [y]; rw [sub_smul, one_smul]; abel
    rw [dist_eq_norm, hdiff, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hR)), hxc,
      sub_mul, one_mul, inv_mul_cancel₀ hR_pos.ne']
  exact (Metric.infDist_le_dist_of_mem hy_mem).trans_eq hxy

/-- Negative sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the two externally tangent closed
unit disks `Metric.closedBall !₂[0, 1] 1` and `Metric.closedBall !₂[0, -1] 1` fail local
subtransversality at `0` (their difference fails `0 ∈ interior (D₁ - D₂)`). -/
theorem not_areSubtransversalAt_tangent_closedBall_finTwo :
    ¬ AreSubtransversalAt
      (Metric.closedBall (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1)
      (Metric.closedBall (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 1) 0 := by
  let c₁ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  let c₂ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), -1]
  have hinter : Metric.closedBall c₁ 1 ∩ Metric.closedBall c₂ 1 = {0} := by
    ext x; simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ?_, ?_⟩
    · have hsq₁ : ‖x - c₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - c₁)]
      have hsq₂ : ‖x - c₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - c₂)]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq₁ hsq₂
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, c₁, c₂,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sub_neg_eq_add] at hsq₁ hsq₂
      have hsum : 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 ≤ 2 := by
        linarith [show (x 1 - 1) ^ 2 + (x 1 + 1) ^ 2 = 2 * x 1 ^ 2 + 2 by ring]
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      ext i; fin_cases i <;> simp [hx0, hx1]
    · rintro rfl; refine ⟨?_, ?_⟩ <;>
        · rw [zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [c₁, c₂]
  rintro ⟨κ, hκ, δ, hδ, hbound⟩
  let t : ℝ := min (min δ 1) (1 / (4 * κ))
  have ht_pos : 0 < t := lt_min (lt_min hδ zero_lt_one) (by positivity)
  have ht_mul : 4 * κ * t ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans_eq (mul_div_cancel₀ 1 (by positivity))
  let x : EuclideanSpace ℝ (Fin 2) := !₂[t, 0]
  have hx_norm : ‖x‖ = t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x, Real.sqrt_sq ht_pos.le]
  set R : ℝ := Real.sqrt (t ^ 2 + 1)
  have hR_ge : 1 ≤ R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  have hR_sub_le : R - 1 ≤ t ^ 2 / 2 := by
    have hsq : R ^ 2 ≤ (1 + t ^ 2 / 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; ring_nf; linarith [sq_nonneg (t ^ 2)]
    linarith [(sq_le_sq₀ (lt_of_lt_of_le zero_lt_one hR_ge).le (by positivity)).mp hsq]
  have hxc₁ : ‖x - c₁‖ = R := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x, c₁]; rfl
  have hxc₂ : ‖x - c₂‖ = R := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x, c₂]; rfl
  have hd₁ := (infDist_closedBall_finTwo_le hR_ge hxc₁).trans hR_sub_le
  have hd₂ := (infDist_closedBall_finTwo_le hR_ge hxc₂).trans hR_sub_le
  have hmain := hbound x (by
    rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
    exact (min_le_left _ _).trans (min_le_left _ _))
  change Metric.infDist x (Metric.closedBall c₁ 1 ∩ Metric.closedBall c₂ 1) ≤
    κ * (Metric.infDist x (Metric.closedBall c₁ 1) + Metric.infDist x (Metric.closedBall c₂ 1))
    at hmain
  rw [hinter, Metric.infDist_singleton, dist_zero_right, hx_norm] at hmain
  have ht_le_sq : t ≤ κ * t ^ 2 := hmain.trans ((mul_le_mul_of_nonneg_left (add_le_add hd₁ hd₂)
    hκ.le).trans_eq (by ring))
  have hkt_lt : κ * t ^ 2 < t := ((mul_le_mul_of_nonneg_right (by linarith : κ * t ≤ 1 / 4)
    ht_pos.le).trans_eq' (by ring)).trans_lt (by linarith)
  exact absurd ht_le_sq (not_le_of_gt hkt_lt)

end Witnesses
end VariationalAnalysis
end
