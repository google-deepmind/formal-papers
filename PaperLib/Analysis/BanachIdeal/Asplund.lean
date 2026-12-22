/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachIdeal.Basic
public import PaperLib.Analysis.BanachIdeal.WeakCompactHull

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakDual.Metric
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Asplund Sets and Asplund Operators

A subset `s` of a complex normed space `F` is an *Asplund set* if it is bounded and for every
countable subset `D ⊆ s`, the strong dual `StrongDual ℂ F` is separable with respect to uniform
convergence on `D`. A bounded linear operator `T : E →L[ℂ] F` is an *Asplund operator* if
`T '' closedBall 0 1` is an Asplund set.

## Main declarations

* `NormedSpace.IsAsplundSet`, `NormedSpace.isAsplundSet_def`,
  `NormedSpace.isAsplundSet_iff_closedBall`: Asplund sets and their dual-unit-ball
  separability characterization.
* `NormedSpace.IsAsplundSet.closure_complexAbsConvexHull`: the closed balanced convex hull of an
  Asplund set in a complex normed space is Asplund.
* `NormedSpace.IsWeaklyCompactSet.isAsplundSet`: every relatively weakly compact set is Asplund.
* `ContinuousLinearMap.IsAsplundOperator`, `ContinuousLinearMap.asplundIdeal`,
  `ContinuousLinearMap.asplundBanachIdeal`: the closed, injective, and surjective Banach operator
  ideal $\mathcal{A}$ of Asplund operators, satisfying $\mathcal{W} \subseteq \mathcal{A}$.
* `ContinuousLinearMap.isAsplundOperator_iff_isAsplundSet_of_subset`: hull transfer criterion,
  together with positive (`ℂ`) and negative (`ℓ¹(ℕ, ℂ)`) witnesses.

## References

* N. Robertson, *Asplund operators and holomorphic maps*, Manuscripta Math. 75 (1992), 25–34.
* M. G. Cabrera-Padilla, A. Jiménez-Vargas, and D. Ruiz-Casternado, *On composition ideals and
  dual ideals of bounded holomorphic mappings*.
* M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado, *On composition ideals and dual
  ideals of bounded holomorphic mappings*, arXiv:2209.02956 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

universe u

namespace NormedSpace

section AsplundSet

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]

/-- A subset `s` of a complex seminormed space `F` is an **Asplund set** if it is bounded and for
every countable subset `D ⊆ s`, the dual `StrongDual ℂ F` admits a countable subset dense with
respect to uniform convergence on `D`. -/
def IsAsplundSet (s : Set F) : Prop :=
  Bornology.IsBounded s ∧
    ∀ D : Set F, D ⊆ s → D.Countable →
      ∃ C : Set (StrongDual ℂ F), C.Countable ∧
        ∀ y : StrongDual ℂ F, ∀ ε > 0, ∃ c ∈ C, ∀ x ∈ D, ‖y x - c x‖ < ε

/-- Unfolding characterization of `NormedSpace.IsAsplundSet`. -/
theorem isAsplundSet_def (s : Set F) :
    IsAsplundSet s ↔
      Bornology.IsBounded s ∧
        ∀ D : Set F, D ⊆ s → D.Countable →
          ∃ C : Set (StrongDual ℂ F), C.Countable ∧
            ∀ y : StrongDual ℂ F, ∀ ε > 0, ∃ c ∈ C, ∀ x ∈ D, ‖y x - c x‖ < ε :=
  Iff.rfl

/-- Every Asplund set is norm bounded. -/
theorem IsAsplundSet.isBounded {s : Set F} (hs : IsAsplundSet s) : Bornology.IsBounded s :=
  hs.1

/-- Equivalence between `IsAsplundSet s` and separability of the dual closed unit ball under
uniform convergence on every countable subset `D ⊆ s`. -/
theorem isAsplundSet_iff_closedBall {s : Set F} :
    IsAsplundSet s ↔
      Bornology.IsBounded s ∧
        ∀ D : Set F, D ⊆ s → D.Countable →
          ∃ C : Set (StrongDual ℂ F), C.Countable ∧ C ⊆ closedBall (0 : StrongDual ℂ F) 1 ∧
            ∀ y ∈ closedBall (0 : StrongDual ℂ F) 1, ∀ ε > 0,
              ∃ c ∈ C, ∀ x ∈ D, ‖y x - c x‖ < ε := by
  classical
  refine ⟨fun ⟨hb, h⟩ ↦ ⟨hb, fun D hDs hDc ↦ ?_⟩, fun ⟨hb, h⟩ ↦ ⟨hb, fun D hDs hDc ↦ ?_⟩⟩
  · obtain ⟨C, hCc, hC⟩ := h D hDs hDc
    let P (c : C) (n : ℕ) : Prop :=
      ∃ b ∈ closedBall (0 : StrongDual ℂ F) 1,
        ∀ x ∈ D, ‖(c : StrongDual ℂ F) x - b x‖ < 1 / ((n : ℝ) + 1)
    let pick (c : C) (n : ℕ) : StrongDual ℂ F :=
      if hp : P c n then hp.choose else 0
    have hpick_ball (c : C) (n : ℕ) : pick c n ∈ closedBall (0 : StrongDual ℂ F) 1 := by
      dsimp only [pick]
      split_ifs with hp
      · exact hp.choose_spec.1
      · simp
    let : Countable C := hCc.to_subtype
    refine ⟨Set.range (fun q : C × ℕ ↦ pick q.1 q.2), Set.countable_range _, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩; exact hpick_ball q.1 q.2
    · intro y hy ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨c, hcC, hc⟩ := hC y (1 / ((n : ℝ) + 1)) (by positivity)
      have hp : P ⟨c, hcC⟩ n :=
        ⟨y, hy, fun x hx ↦ by simpa only [norm_sub_rev] using hc x hx⟩
      refine ⟨pick ⟨c, hcC⟩ n, ⟨(⟨c, hcC⟩, n), rfl⟩, fun x hx ↦ ?_⟩
      have hcb : ‖c x - pick ⟨c, hcC⟩ n x‖ < 1 / ((n : ℝ) + 1) := by
        simpa only [pick, hp, ↓reduceDIte] using hp.choose_spec.2 x hx
      calc ‖y x - pick ⟨c, hcC⟩ n x‖
          ≤ ‖y x - c x‖ + ‖c x - pick ⟨c, hcC⟩ n x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add (hc x hx) hcb
        _ < ε / 2 + ε / 2 := add_lt_add hn hn
        _ = ε := add_halves ε
  · obtain ⟨C, hCc, -, hC⟩ := h D hDs hDc
    refine ⟨⋃ n : ℕ, (fun c : StrongDual ℂ F ↦ (((n + 1 : ℕ) : ℂ) • c)) '' C,
      Set.countable_iUnion fun _ ↦ hCc.image _, fun y ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    let y₀ : StrongDual ℂ F := (((n + 1 : ℕ) : ℂ)⁻¹) • y
    have hy₀ : y₀ ∈ closedBall (0 : StrongDual ℂ F) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_natCast]
      calc ((n + 1 : ℕ) : ℝ)⁻¹ * ‖y‖ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) := by
            gcongr; push_cast; exact hn.le.trans (by linarith)
        _ = 1 := inv_mul_cancel₀ hn1.ne'
    obtain ⟨c, hcC, hc⟩ := hC y₀ hy₀ (ε / (n + 1 : ℕ)) (div_pos hε hn1)
    refine ⟨((n + 1 : ℕ) : ℂ) • c, Set.mem_iUnion.2 ⟨n, c, hcC, rfl⟩, fun x hx ↦ ?_⟩
    have hnc : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn1.ne'
    have hdiff : y x - (((n + 1 : ℕ) : ℂ) • c) x = ((n + 1 : ℕ) : ℂ) * (y₀ x - c x) := by
      simp only [y₀, smul_apply, smul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hnc, one_mul]
    rw [hdiff, norm_mul, Complex.norm_natCast]
    calc ((n + 1 : ℕ) : ℝ) * ‖y₀ x - c x‖ < ((n + 1 : ℕ) : ℝ) * (ε / (n + 1 : ℕ)) :=
          mul_lt_mul_of_pos_left (hc x hx) hn1
      _ = ε := mul_div_cancel₀ ε hn1.ne'

/-- The empty set is an Asplund set. -/
@[simp]
theorem isAsplundSet_empty : IsAsplundSet (∅ : Set F) :=
  ⟨isBounded_empty, fun _ hD _ ↦ ⟨{0}, countable_singleton _, fun _ _ _ ↦
    ⟨0, mem_singleton 0, fun _ hx ↦ False.elim (hD hx)⟩⟩⟩

/-- Every singleton set in a complex seminormed space is an Asplund set. -/
@[simp]
theorem isAsplundSet_singleton (x₀ : F) : IsAsplundSet ({x₀} : Set F) := by
  classical
  refine ⟨isBounded_singleton, fun D hDs _ ↦ ?_⟩
  by_cases h0 : ‖x₀‖ = 0
  · refine ⟨{0}, countable_singleton _, fun y _ hε ↦ ⟨0, mem_singleton 0, fun x hx ↦ ?_⟩⟩
    have hx_eq : x = x₀ := hDs hx
    have hy0 : ‖y x‖ = 0 := by
      rw [hx_eq]
      exact le_antisymm (by simpa [h0] using y.le_opNorm x₀) (norm_nonneg _)
    simpa [hy0] using hε
  · obtain ⟨f₀, -, hf₀⟩ := exists_dual_vector ℂ x₀ h0
    let u₀ : StrongDual ℂ F := ((‖x₀‖ : ℂ)⁻¹) • f₀
    have hu₀ : u₀ x₀ = 1 := by
      have hx₀c : (‖x₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      simp only [u₀, smul_apply, smul_eq_mul, hf₀]
      exact inv_mul_cancel₀ hx₀c
    refine ⟨Set.range fun q : ℚ × ℚ ↦ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) • u₀,
      Set.countable_range _, fun y ε hε ↦ ?_⟩
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self (Complex.re (y x₀)) (half_pos hε))
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (sub_lt_self (Complex.im (y x₀)) (half_pos hε))
    refine ⟨((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u₀, ⟨(q₁, q₂), rfl⟩, fun x hx ↦ ?_⟩
    have hx_eq : x = x₀ := hDs hx
    rw [hx_eq]
    have hval : (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u₀) x₀ = (q₁ : ℂ) + (q₂ : ℂ) * Complex.I := by
      simp [hu₀]
    rw [hval]
    have hsplit : y x₀ - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) =
        ((Complex.re (y x₀) - q₁ : ℝ) : ℂ) + ((Complex.im (y x₀) - q₂ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsplit]
    have h1 : |Complex.re (y x₀) - q₁| < ε / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h2 : |Complex.im (y x₀) - q₂| < ε / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    calc ‖((Complex.re (y x₀) - q₁ : ℝ) : ℂ) +
            ((Complex.im (y x₀) - q₂ : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((Complex.re (y x₀) - q₁ : ℝ) : ℂ)‖ +
            ‖((Complex.im (y x₀) - q₂ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Complex.re (y x₀) - q₁| + |Complex.im (y x₀) - q₂| := by
          rw [Complex.norm_real, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- Any subset of an Asplund set is an Asplund set. -/
theorem IsAsplundSet.subset {s t : Set F} (hst : s ⊆ t) (ht : IsAsplundSet t) :
    IsAsplundSet s :=
  ⟨ht.1.subset hst, fun D hDs hDc ↦ ht.2 D (hDs.trans hst) hDc⟩

/-- Scalar multiples of an Asplund set are Asplund. -/
theorem IsAsplundSet.smul (c : ℂ) {s : Set F} (hs : IsAsplundSet s) :
    IsAsplundSet (c • s) := by
  classical
  have himg : c • s = (c • ContinuousLinearMap.id ℂ F) '' s := by ext; simp
  refine ⟨himg ▸ (c • ContinuousLinearMap.id ℂ F).lipschitzWith.isBounded_image hs.1,
    fun D hDs hDc ↦ ?_⟩
  choose v hv hcv using fun d : D ↦ (Set.mem_smul_set.1 (hDs d.property))
  let D₀ : Set F := Set.range v
  have hD₀s : D₀ ⊆ s := by rintro _ ⟨d, rfl⟩; exact hv d
  let : Countable D := hDc.to_subtype
  obtain ⟨C, hCc, hC⟩ := hs.2 D₀ hD₀s (Set.countable_range v)
  refine ⟨C, hCc, fun y ε hε ↦ ?_⟩
  obtain ⟨f, hfC, hf⟩ := hC y (ε / (‖c‖ + 1)) (div_pos hε (by positivity))
  refine ⟨f, hfC, fun x hx ↦ ?_⟩
  have hceq : c • v ⟨x, hx⟩ = x := hcv ⟨x, hx⟩
  rw [← hceq, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul]
  calc ‖c‖ * ‖y (v ⟨x, hx⟩) - f (v ⟨x, hx⟩)‖
      ≤ ‖c‖ * (ε / (‖c‖ + 1)) :=
        mul_le_mul_of_nonneg_left (hf (v ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩).le (norm_nonneg _)
    _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := by
        gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma exists_countable_simultaneous_approx {D₁ D₂ : Set F}
    {C₁ C₂ : Set (StrongDual ℂ F)} (hC₁c : C₁.Countable) (hC₂c : C₂.Countable)
    (hC₁ : ∀ y : StrongDual ℂ F, ∀ ε > 0, ∃ c ∈ C₁, ∀ x ∈ D₁, ‖y x - c x‖ < ε)
    (hC₂ : ∀ y : StrongDual ℂ F, ∀ ε > 0, ∃ c ∈ C₂, ∀ x ∈ D₂, ‖y x - c x‖ < ε) :
    ∃ C : Set (StrongDual ℂ F), C.Countable ∧
      ∀ y : StrongDual ℂ F, ∀ ε > 0, ∃ c ∈ C,
        (∀ x ∈ D₁, ‖y x - c x‖ < ε) ∧ (∀ x ∈ D₂, ‖y x - c x‖ < ε) := by
  classical
  let P (c₁ : C₁) (c₂ : C₂) (n : ℕ) : Prop :=
    ∃ y : StrongDual ℂ F,
      (∀ x ∈ D₁, ‖y x - (c₁ : StrongDual ℂ F) x‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ x ∈ D₂, ‖y x - (c₂ : StrongDual ℂ F) x‖ < 1 / ((n : ℝ) + 1))
  let pick (c₁ : C₁) (c₂ : C₂) (n : ℕ) : StrongDual ℂ F :=
    if hp : P c₁ c₂ n then hp.choose else 0
  let : Countable C₁ := hC₁c.to_subtype
  let : Countable C₂ := hC₂c.to_subtype
  refine ⟨Set.range (fun q : C₁ × C₂ × ℕ ↦ pick q.1 q.2.1 q.2.2), Set.countable_range _,
    fun y ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨c₁, hc₁, h₁⟩ := hC₁ y (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨c₂, hc₂, h₂⟩ := hC₂ y (1 / ((n : ℝ) + 1)) (by positivity)
  have hp : P ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ n := ⟨y, h₁, h₂⟩
  refine ⟨pick ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ n, ⟨(⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, n), rfl⟩, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hpick₁ : ‖pick ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ n x - c₁ x‖ < 1 / ((n : ℝ) + 1) := by
      simpa only [pick, hp, ↓reduceDIte] using hp.choose_spec.1 x hx
    calc ‖y x - pick ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ n x‖
        ≤ ‖y x - c₁ x‖ + ‖c₁ x - pick ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ n x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
          rw [norm_sub_rev (c₁ x)]; exact add_lt_add (h₁ x hx) hpick₁
      _ < ε / 2 + ε / 2 := add_lt_add hn hn
      _ = ε := add_halves ε
  · have hpick₂ : ‖pick ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ n x - c₂ x‖ < 1 / ((n : ℝ) + 1) := by
      simpa only [pick, hp, ↓reduceDIte] using hp.choose_spec.2 x hx
    calc ‖y x - pick ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ n x‖
        ≤ ‖y x - c₂ x‖ + ‖c₂ x - pick ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ n x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
          rw [norm_sub_rev (c₂ x)]; exact add_lt_add (h₂ x hx) hpick₂
      _ < ε / 2 + ε / 2 := add_lt_add hn hn
      _ = ε := add_halves ε

/-- The union of two Asplund sets is Asplund. -/
theorem IsAsplundSet.union {s t : Set F} (hs : IsAsplundSet s) (ht : IsAsplundSet t) :
    IsAsplundSet (s ∪ t) := by
  refine ⟨hs.1.union ht.1, fun D hDst hDc ↦ ?_⟩
  obtain ⟨C₁, hC₁c, hC₁⟩ := hs.2 (D ∩ s) inter_subset_right (hDc.mono inter_subset_left)
  obtain ⟨C₂, hC₂c, hC₂⟩ := ht.2 (D ∩ t) inter_subset_right (hDc.mono inter_subset_left)
  obtain ⟨C, hCc, hC⟩ := exists_countable_simultaneous_approx hC₁c hC₂c hC₁ hC₂
  refine ⟨C, hCc, fun y ε hε ↦ ?_⟩
  obtain ⟨c, hcC, hc₁, hc₂⟩ := hC y ε hε
  refine ⟨c, hcC, fun x hx ↦ ?_⟩
  rcases hDst hx with hxs | hxt
  · exact hc₁ x ⟨hx, hxs⟩
  · exact hc₂ x ⟨hx, hxt⟩

/-- The Minkowski sum of two Asplund sets is Asplund. -/
theorem IsAsplundSet.add {s t : Set F} (hs : IsAsplundSet s) (ht : IsAsplundSet t) :
    IsAsplundSet (s + t) := by
  classical
  refine ⟨hs.1.add ht.1, fun D hDst hDc ↦ ?_⟩
  have hmem (d : D) : ∃ x₁ ∈ s, ∃ x₂ ∈ t, x₁ + x₂ = d.val := Set.mem_add.1 (hDst d.property)
  choose x₁ hx₁ x₂ hx₂ hxsum using hmem
  let : Countable D := hDc.to_subtype
  obtain ⟨C₁, hC₁c, hC₁⟩ := hs.2 (Set.range x₁) (by rintro _ ⟨d, rfl⟩; exact hx₁ d)
    (Set.countable_range x₁)
  obtain ⟨C₂, hC₂c, hC₂⟩ := ht.2 (Set.range x₂) (by rintro _ ⟨d, rfl⟩; exact hx₂ d)
    (Set.countable_range x₂)
  obtain ⟨C, hCc, hC⟩ := exists_countable_simultaneous_approx hC₁c hC₂c hC₁ hC₂
  refine ⟨C, hCc, fun y ε hε ↦ ?_⟩
  obtain ⟨c, hcC, hc₁, hc₂⟩ := hC y (ε / 2) (half_pos hε)
  refine ⟨c, hcC, fun x hx ↦ ?_⟩
  have hsumx : x₁ ⟨x, hx⟩ + x₂ ⟨x, hx⟩ = x := hxsum ⟨x, hx⟩
  rw [← hsumx, map_add, map_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt (add_lt_add (hc₁ _ ⟨⟨x, hx⟩, rfl⟩) (hc₂ _ ⟨⟨x, hx⟩, rfl⟩))
    |>.trans_eq (add_halves ε)

/-- The image of an Asplund set under a continuous linear map is Asplund. -/
theorem IsAsplundSet.image {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    (S : F →L[ℂ] G) {s : Set F} (hs : IsAsplundSet s) : IsAsplundSet (S '' s) := by
  classical
  refine ⟨S.lipschitzWith.isBounded_image hs.1, fun D hDs hDc ↦ ?_⟩
  choose v hv hSv using fun d : D ↦ hDs d.property
  let : Countable D := hDc.to_subtype
  obtain ⟨C, hCc, hC⟩ := hs.2 (Set.range v) (by rintro _ ⟨d, rfl⟩; exact hv d)
    (Set.countable_range v)
  let P (c : C) (n : ℕ) : Prop :=
    ∃ y : StrongDual ℂ G, ∀ a : D, ‖y.comp S (v a) - (c : StrongDual ℂ F) (v a)‖ <
      1 / ((n : ℝ) + 1)
  let pick (c : C) (n : ℕ) : StrongDual ℂ G :=
    if hp : P c n then hp.choose else 0
  let : Countable C := hCc.to_subtype
  refine ⟨Set.range (fun q : C × ℕ ↦ pick q.1 q.2), Set.countable_range _, fun y ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨c, hcC, hc⟩ := hC (y.comp S) (1 / ((n : ℝ) + 1)) (by positivity)
  have hp : P ⟨c, hcC⟩ n := ⟨y, fun a ↦ hc (v a) ⟨a, rfl⟩⟩
  refine ⟨pick ⟨c, hcC⟩ n, ⟨(⟨c, hcC⟩, n), rfl⟩, fun x hx ↦ ?_⟩
  have hpick : ‖(pick ⟨c, hcC⟩ n).comp S (v ⟨x, hx⟩) - c (v ⟨x, hx⟩)‖ < 1 / ((n : ℝ) + 1) := by
    simpa only [pick, hp, ↓reduceDIte] using hp.choose_spec ⟨x, hx⟩
  have hSvx : S (v ⟨x, hx⟩) = x := hSv ⟨x, hx⟩
  rw [← hSvx]
  calc ‖y (S (v ⟨x, hx⟩)) - pick ⟨c, hcC⟩ n (S (v ⟨x, hx⟩))‖
      ≤ ‖y.comp S (v ⟨x, hx⟩) - c (v ⟨x, hx⟩)‖ +
          ‖c (v ⟨x, hx⟩) - (pick ⟨c, hcC⟩ n).comp S (v ⟨x, hx⟩)‖ := by
        simpa [ContinuousLinearMap.comp_apply] using
          norm_sub_le_norm_sub_add_norm_sub (y (S (v ⟨x, hx⟩))) (c (v ⟨x, hx⟩))
            (pick ⟨c, hcC⟩ n (S (v ⟨x, hx⟩)))
    _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
        rw [norm_sub_rev (c (v ⟨x, hx⟩))]; exact add_lt_add (hc _ ⟨⟨x, hx⟩, rfl⟩) hpick
    _ < ε / 2 + ε / 2 := add_lt_add hn hn
    _ = ε := add_halves ε

/-- If `ι : F →L[ℂ] G` is bounded below (`c * ‖y‖ ≤ ‖ι y‖` with `0 < c`) and `ι '' s` is
Asplund, then `s` is Asplund by the Hahn–Banach theorem. -/
theorem IsAsplundSet.of_lower_bound {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    (ι : F →L[ℂ] G) {c : ℝ} (hc : 0 < c) (hι : ∀ y : F, c * ‖y‖ ≤ ‖ι y‖) {s : Set F}
    (hs : IsAsplundSet (ι '' s)) : IsAsplundSet s := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hs.1
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨M / c, fun y hy ↦
    (le_div_iff₀ hc).2 (mul_comm c ‖y‖ ▸ (hι y).trans (hM _ (mem_image_of_mem _ hy)))⟩,
    fun D hDs hDc ↦ ?_⟩
  obtain ⟨C, hCc, hC⟩ := hs.2 (ι '' D) (image_mono hDs) (hDc.image ι)
  refine ⟨(fun g : StrongDual ℂ G ↦ g.comp ι) '' C, hCc.image _, fun f ε hε ↦ ?_⟩
  have hker : LinearMap.ker ι.toLinearMap ≤ LinearMap.ker f.toLinearMap := fun y hy ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
    have hnorm0 : ‖y‖ = 0 := by
      have hle : c * ‖y‖ ≤ 0 := by simpa [hy] using hι y
      nlinarith [norm_nonneg y]
    exact norm_eq_zero.1 (le_antisymm (by simpa [hnorm0] using f.le_opNorm y) (norm_nonneg _))
  let f₁ : LinearMap.range ι.toLinearMap →ₗ[ℂ] ℂ :=
    (LinearMap.ker ι.toLinearMap).liftQ f.toLinearMap hker ∘ₗ
      ι.toLinearMap.quotKerEquivRange.symm.toLinearMap
  have hf₁ (y : F) : f₁ ⟨ι y, ⟨y, rfl⟩⟩ = f y := by
    have hq : ι.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk y) = ⟨ι y, ⟨y, rfl⟩⟩ := rfl
    rw [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, ← hq,
      LinearEquiv.symm_apply_apply]; rfl
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range ι.toLinearMap)
    (f₁.mkContinuous (‖f‖ / c) fun ⟨_, y, rfl⟩ ↦ by
      have hval := hf₁ y; simp only [ContinuousLinearMap.coe_coe] at hval ⊢; rw [hval]
      calc ‖f y‖ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
        _ = (‖f‖ / c) * (c * ‖y‖) := by field_simp
        _ ≤ (‖f‖ / c) * ‖(⟨ι y, ⟨y, rfl⟩⟩ : LinearMap.range ι.toLinearMap)‖ := by
            gcongr; exact hι y)
  have hfg (y : F) : g (ι y) = f y := by
    simpa [LinearMap.mkContinuous_apply, hf₁ y] using hg ⟨ι y, ⟨y, rfl⟩⟩
  obtain ⟨γ, hγC, hγ⟩ := hC g ε hε
  refine ⟨γ.comp ι, mem_image_of_mem _ hγC, fun x hx ↦ ?_⟩
  simpa [hfg x] using hγ (ι x) (mem_image_of_mem ι hx)

/-- If `ι : F →L[ℂ] G` is anti-Lipschitz and `ι '' s` is Asplund, then `s` is Asplund. -/
theorem IsAsplundSet.of_antilipschitz {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    (ι : F →L[ℂ] G) {K : ℝ≥0} (hι : AntilipschitzWith K ι) {s : Set F}
    (hs : IsAsplundSet (ι '' s)) : IsAsplundSet s := by
  refine hs.of_lower_bound ι (c := 1 / ((K : ℝ) + 1)) (by positivity) fun y ↦ ?_
  have hle : ‖y‖ ≤ ((K : ℝ) + 1) * ‖ι y‖ := by
    have h := hι.le_mul_dist y 0; simp only [dist_zero_right, map_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  simpa [one_div, inv_mul_eq_div] using (div_le_iff₀' (show 0 < (K : ℝ) + 1 by positivity)).2 hle

/-- The norm closure of an Asplund set is Asplund. -/
theorem IsAsplundSet.closure {s : Set F} (hs : IsAsplundSet s) :
    IsAsplundSet (closure s) := by
  classical
  rw [isAsplundSet_iff_closedBall] at hs ⊢
  refine ⟨hs.1.closure, fun D hDs hDc ↦ ?_⟩
  have happrox (d : D) (n : ℕ) : ∃ y ∈ s, dist d.val y < 1 / ((n : ℝ) + 1) :=
    Metric.mem_closure_iff.1 (hDs d.property) (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hys hyd using fun p : D × ℕ ↦ happrox p.1 p.2
  let : Countable D := hDc.to_subtype
  obtain ⟨C, hCc, hCsub, hC⟩ := hs.2 (Set.range y) (by rintro _ ⟨p, rfl⟩; exact hys p)
    (Set.countable_range y)
  refine ⟨C, hCc, hCsub, fun f hf ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  obtain ⟨c, hcC, hc⟩ := hC f hf (ε / 2) (half_pos hε)
  refine ⟨c, hcC, fun x hx ↦ ?_⟩
  have hcball : c ∈ closedBall (0 : StrongDual ℂ F) 1 := hCsub hcC
  have hfc : ‖(f - c) (x - y (⟨x, hx⟩, n))‖ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
    calc ‖(f - c) (x - y (⟨x, hx⟩, n))‖
        ≤ ‖f - c‖ * ‖x - y (⟨x, hx⟩, n)‖ := (f - c).le_opNorm _
      _ ≤ (‖f‖ + ‖c‖) * dist x (y (⟨x, hx⟩, n)) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (norm_sub_le f c) (norm_nonneg _)
      _ ≤ (1 + 1) * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul (add_le_add (mem_closedBall_zero_iff.1 hf) (mem_closedBall_zero_iff.1 hcball))
            (hyd (⟨x, hx⟩, n)).le dist_nonneg (by positivity)
      _ = 2 * (1 / ((n : ℝ) + 1)) := by ring
  have hdiff : f x - c x = (f - c) (x - y (⟨x, hx⟩, n)) +
      (f (y (⟨x, hx⟩, n)) - c (y (⟨x, hx⟩, n))) := by
    simp [map_sub]
  rw [hdiff]
  calc ‖(f - c) (x - y (⟨x, hx⟩, n)) + (f (y (⟨x, hx⟩, n)) - c (y (⟨x, hx⟩, n)))‖
      ≤ ‖(f - c) (x - y (⟨x, hx⟩, n))‖ + ‖f (y (⟨x, hx⟩, n)) - c (y (⟨x, hx⟩, n))‖ :=
        norm_add_le _ _
    _ < 2 * (ε / 4) + ε / 2 :=
        add_lt_add (hfc.trans_lt (mul_lt_mul_of_pos_left hn zero_lt_two))
          (hc (y (⟨x, hx⟩, n)) ⟨(⟨x, hx⟩, n), rfl⟩)
    _ = ε := by ring

private lemma exists_finset_decomp_complexAbsConvexHull_semi {s : Set F} {x : F}
    (hx : x ∈ complexAbsConvexHull s) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (c : ι → ℂ) (y : ι → F),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i, y i ∈ s) ∧
        ∑ i, w i • (c i • y i) = x := by
  classical
  rw [complexAbsConvexHull_def, mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨ι, _, w, v, hw₀, hw₁, hv, rfl⟩ := hx
  choose c hc y hy hcy using fun i ↦ mem_balancedHull_iff.mp (hv i)
  refine ⟨ι, inferInstance, w, c, y, hw₀, hw₁, hc, hy, Finset.sum_congr rfl fun i _ ↦ ?_⟩
  dsimp only at hcy
  rw [hcy i]

/-- The closed complex balanced convex hull of an Asplund set in a complex seminormed space is
Asplund. -/
theorem IsAsplundSet.closure_complexAbsConvexHull {s : Set F} (hs : IsAsplundSet s) :
    IsAsplundSet (_root_.closure (complexAbsConvexHull s)) := by
  classical
  suffices hch : IsAsplundSet (complexAbsConvexHull s) from IsAsplundSet.closure hch
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hs.1
  have hbal_ball : Balanced ℂ (closedBall (0 : F) (max R 0)) := by
    intro r hr z hz
    rcases hz with ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul]
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg x)).trans
      (by
        simpa [one_mul] using
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) zero_le_one)
  have hbound : Bornology.IsBounded (complexAbsConvexHull s) :=
    isBounded_closedBall.subset (complexAbsConvexHull_min
      (fun x hx ↦ mem_closedBall_zero_iff.2 ((hR x hx).trans (le_max_left R 0)))
      hbal_ball (convex_closedBall 0 (max R 0)))
  refine ⟨hbound, fun D hDs hDc ↦ ?_⟩
  choose ι _ w c y hw₀ hw₁ hc hy hsum using
    fun d : D ↦ exists_finset_decomp_complexAbsConvexHull_semi (hDs d.property)
  let : Countable D := hDc.to_subtype
  let D₀ : Set F := Set.range (fun q : (d : D) × ι d ↦ y q.1 q.2)
  have hD₀s : D₀ ⊆ s := by rintro _ ⟨q, rfl⟩; exact hy q.1 q.2
  have hD₀c : D₀.Countable := Set.countable_range _
  obtain ⟨C, hCc, hC⟩ := hs.2 D₀ hD₀s hD₀c
  refine ⟨C, hCc, fun f ε hε ↦ ?_⟩
  obtain ⟨g, hgC, hg⟩ := hC f ε hε
  refine ⟨g, hgC, fun x hx ↦ ?_⟩
  have hsumx : ∑ i : ι ⟨x, hx⟩, w ⟨x, hx⟩ i • (c ⟨x, hx⟩ i • y ⟨x, hx⟩ i) = x := hsum ⟨x, hx⟩
  have heq : f x - g x =
      ∑ i : ι ⟨x, hx⟩, (w ⟨x, hx⟩ i : ℂ) * c ⟨x, hx⟩ i *
        (f (y ⟨x, hx⟩ i) - g (y ⟨x, hx⟩ i)) := by
    conv_lhs => rw [← hsumx]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.coe_smul, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hfin_nonempty : Nonempty (ι ⟨x, hx⟩) := by
    by_contra hne
    have h0 := hw₁ ⟨x, hx⟩
    simp [Finset.univ_eq_empty_iff.2 (not_nonempty_iff.1 hne)] at h0
  rw [heq]
  calc ‖∑ i : ι ⟨x, hx⟩, (w ⟨x, hx⟩ i : ℂ) * c ⟨x, hx⟩ i *
          (f (y ⟨x, hx⟩ i) - g (y ⟨x, hx⟩ i))‖
      ≤ ∑ i : ι ⟨x, hx⟩, ‖(w ⟨x, hx⟩ i : ℂ) * c ⟨x, hx⟩ i *
          (f (y ⟨x, hx⟩ i) - g (y ⟨x, hx⟩ i))‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι ⟨x, hx⟩, w ⟨x, hx⟩ i *
          ‖f (y ⟨x, hx⟩ i) - g (y ⟨x, hx⟩ i)‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ ⟨x, hx⟩ i)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (hw₀ ⟨x, hx⟩ i) (hc ⟨x, hx⟩ i)) (norm_nonneg _)
    _ < ∑ i : ι ⟨x, hx⟩, w ⟨x, hx⟩ i * ε := by
        obtain ⟨i₀⟩ := hfin_nonempty
        refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
          (hg _ ⟨⟨⟨x, hx⟩, i⟩, rfl⟩).le (hw₀ ⟨x, hx⟩ i)) ?_
        have hex_pos : ∃ i, 0 < w ⟨x, hx⟩ i := by
          by_contra hno; push Not at hno
          have hle0 : ∑ i : ι ⟨x, hx⟩, w ⟨x, hx⟩ i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hno i
          linarith [hw₁ ⟨x, hx⟩]
        obtain ⟨i₁, hi₁⟩ := hex_pos
        exact ⟨i₁, Finset.mem_univ i₁, mul_lt_mul_of_pos_left
          (hg _ ⟨⟨⟨x, hx⟩, i₁⟩, rfl⟩) hi₁⟩
    _ = ε := by rw [← Finset.sum_mul, hw₁ ⟨x, hx⟩, one_mul]

/-- The complex balanced convex hull of an Asplund set is Asplund. -/
theorem IsAsplundSet.complexAbsConvexHull {s : Set F} (hs : IsAsplundSet s) :
    IsAsplundSet (complexAbsConvexHull s) :=
  hs.closure_complexAbsConvexHull.subset subset_closure

end AsplundSet

section WeaklyCompactToAsplund

private lemma isCompact_weakClosure_of_submodule_asplund {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {s : Set F} (hs : IsWeaklyCompactSet s) (F₀ : Submodule ℂ F)
    (hF₀ : IsClosed (F₀ : Set F)) {s₁ : Set F₀} (hs₁ : ∀ x ∈ s₁, (x : F) ∈ s) :
    IsCompact (closure (toWeakSpace ℂ F₀ '' s₁)) := by
  refine TauCeti.isCompact_closure_toWeakSpace_iff.mpr fun v hv ↦ ?_
  obtain ⟨z, σ, hσ, hlim⟩ :=
    TauCeti.isCompact_closure_toWeakSpace_iff.mp hs (fun n ↦ (v n : F)) fun n ↦ hs₁ _ (hv n)
  have hz : z ∈ F₀ := Convex.mem_of_tendsto_weak (F₀.restrictScalars ℝ).convex hF₀
    (fun k ↦ (v (σ k)).property) hlim
  refine ⟨⟨z, hz⟩, σ, hσ, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦ ?_⟩
  obtain ⟨f, hf, -⟩ := exists_extension_norm_eq F₀ g
  have hfg (w : F₀) : g w = f w := (hf w).symm
  have hlim_f := ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℂ F) f).tendsto
    (toWeakSpace ℂ F z)).comp hlim
  change Tendsto (fun k ↦ f (v (σ k) : F)) atTop (𝓝 (f z)) at hlim_f
  simpa only [hfg] using hlim_f

/-- Every relatively weakly compact subset of a complex normed space is an Asplund set. -/
theorem IsWeaklyCompactSet.isAsplundSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Set F} (hs : IsWeaklyCompactSet s) : IsAsplundSet s := by
  classical
  refine ⟨hs.isBounded, fun D hDs hDc ↦ ?_⟩
  let F₀ : Submodule ℂ F := (Submodule.span ℂ D).topologicalClosure
  have hF₀_closed : IsClosed (F₀ : Set F) := Submodule.isClosed_topologicalClosure _
  have : SeparableSpace F₀ := ((hDc.isSeparable.span (R := ℂ)).closure).separableSpace
  let s₁ : Set F₀ := F₀.subtype ⁻¹' D
  let K₀ : Set (WeakSpace ℂ F₀) := closure (toWeakSpace ℂ F₀ '' s₁)
  have hK₀ : IsCompact K₀ :=
    isCompact_weakClosure_of_submodule_asplund hs F₀ hF₀_closed fun x hx ↦ hDs hx
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
  have : MetrizableSpace K₀ := by
    have hK₀_eq : toWeakSpace ℂ F₀ '' ((toWeakSpace ℂ F₀) ⁻¹' K₀) = K₀ :=
      Set.image_preimage_eq K₀ (toWeakSpace ℂ F₀).surjective
    have hK₀' : IsCompact (toWeakSpace ℂ F₀ '' ((toWeakSpace ℂ F₀) ⁻¹' K₀)) := by rwa [hK₀_eq]
    rw [← hK₀_eq]
    exact TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact
      (IsSeparable.of_separableSpace _) hK₀'
  have : SeparableSpace C(K₀, ℂ) := inferInstance
  let Φ (y : StrongDual ℂ F) : C(K₀, ℂ) :=
    { toFun x := y ((toWeakSpace ℂ F₀).symm x.val : F)
      continuous_toFun :=
        (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℂ F₀) (y.comp F₀.subtypeL)).comp
          continuous_subtypeVal }
  have hsep : TopologicalSpace.IsSeparable (Set.range Φ) := IsSeparable.of_separableSpace _
  obtain ⟨S, hSsub, hSc, hSdense⟩ := hsep.exists_countable_dense_subset
  choose pre hpre using fun g : S ↦ hSsub g.property
  let : Countable S := hSc.to_subtype
  refine ⟨Set.range pre, Set.countable_range pre, fun y ε hε ↦ ?_⟩
  obtain ⟨g, hgS, hg⟩ :=
    Metric.mem_closure_iff.1 (hSdense (show Φ y ∈ Set.range Φ from ⟨y, rfl⟩)) ε hε
  refine ⟨pre ⟨g, hgS⟩, ⟨⟨g, hgS⟩, rfl⟩, fun x hx ↦ ?_⟩
  have hxF₀ : x ∈ F₀ := Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  let p_x : K₀ := ⟨toWeakSpace ℂ F₀ ⟨x, hxF₀⟩, subset_closure ⟨⟨x, hxF₀⟩, hx, rfl⟩⟩
  have hdist : dist (y x) ((pre ⟨g, hgS⟩) x) ≤ dist (Φ y) (Φ (pre ⟨g, hgS⟩)) :=
    ContinuousMap.dist_apply_le_dist (f := Φ y) (g := Φ (pre ⟨g, hgS⟩)) p_x
  rw [hpre ⟨g, hgS⟩] at hdist
  rw [← dist_eq_norm]
  exact hdist.trans_lt hg

/-- Every compact subset of a complex normed space is an Asplund set. -/
theorem _root_.IsCompact.isAsplundSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Set F} (hs : IsCompact s) : IsAsplundSet s := by
  have himg : toWeakSpace ℂ F '' s = toWeakSpaceCLM ℂ F '' s := by
    ext z; simp
  have hc : IsWeaklyCompactSet s := by
    rw [isWeaklyCompactSet_iff, himg,
      (hs.image (toWeakSpaceCLM ℂ F).continuous).isClosed.closure_eq]
    exact hs.image (toWeakSpaceCLM ℂ F).continuous
  exact hc.isAsplundSet

end WeaklyCompactToAsplund

end NormedSpace

namespace ContinuousLinearMap

open NormedSpace

section AsplundOperator

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  [SeminormedAddCommGroup F] [NormedSpace ℂ F]

/-- A bounded linear operator `T : E →L[ℂ] F` is an **Asplund operator** if it maps the closed
unit ball of `E` to an Asplund set in `F`. -/
def IsAsplundOperator (T : E →L[ℂ] F) : Prop :=
  IsAsplundSet (T '' closedBall 0 1)

/-- Unfolding characterization of `ContinuousLinearMap.IsAsplundOperator`. -/
theorem isAsplundOperator_def (T : E →L[ℂ] F) :
    T.IsAsplundOperator ↔ IsAsplundSet (T '' closedBall 0 1) :=
  Iff.rfl

/-- The zero operator is Asplund. -/
@[simp]
theorem isAsplundOperator_zero : (0 : E →L[ℂ] F).IsAsplundOperator :=
  (isAsplundSet_singleton (0 : F)).subset (by rintro _ ⟨x, -, rfl⟩; simp)

/-- Scalar multiples of Asplund operators are Asplund. -/
theorem IsAsplundOperator.smul (c : ℂ) {T : E →L[ℂ] F} (hT : T.IsAsplundOperator) :
    (c • T).IsAsplundOperator :=
  IsAsplundSet.subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, rfl⟩)
    (IsAsplundSet.smul c hT)

/-- The negative of an Asplund operator is Asplund. -/
theorem IsAsplundOperator.neg {T : E →L[ℂ] F} (hT : T.IsAsplundOperator) :
    (-T).IsAsplundOperator := by
  simpa using hT.smul (-1)

/-- The sum of two Asplund operators is Asplund. -/
theorem IsAsplundOperator.add {S T : E →L[ℂ] F} (hS : S.IsAsplundOperator)
    (hT : T.IsAsplundOperator) : (S + T).IsAsplundOperator :=
  IsAsplundSet.subset
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨S x, ⟨x, hx, rfl⟩, T x, ⟨x, hx, rfl⟩, rfl⟩)
    (IsAsplundSet.add hS hT)

/-- The difference of two Asplund operators is Asplund. -/
theorem IsAsplundOperator.sub {S T : E →L[ℂ] F} (hS : S.IsAsplundOperator)
    (hT : T.IsAsplundOperator) : (S - T).IsAsplundOperator := by
  simpa only [sub_eq_add_neg] using hS.add hT.neg

/-- Precomposing an Asplund operator with a bounded linear operator gives an Asplund operator. -/
theorem IsAsplundOperator.comp_clm {D : Type*} [SeminormedAddCommGroup D] [NormedSpace ℂ D]
    {T : E →L[ℂ] F} (hT : T.IsAsplundOperator) (S : D →L[ℂ] E) :
    (T.comp S).IsAsplundOperator := by
  let c : ℝ := ‖S‖ + 1
  have hc : 0 < c := by positivity
  refine IsAsplundSet.subset ?_ (IsAsplundSet.smul (c : ℂ) hT)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨T ((c⁻¹ : ℂ) • S x), ⟨(c⁻¹ : ℂ) • S x, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    calc c⁻¹ * ‖S x‖ ≤ c⁻¹ * (‖S‖ * ‖x‖) := by gcongr; exact S.le_opNorm x
      _ ≤ c⁻¹ * c := by gcongr; exact (mul_le_of_le_one_right (norm_nonneg _)
          (mem_closedBall_zero_iff.1 hx)).trans (by linarith)
      _ = 1 := inv_mul_cancel₀ hc.ne'
  · dsimp only
    rw [comp_apply, map_smul, smul_smul,
      show (c : ℂ) * (c⁻¹ : ℂ) = 1 from by exact_mod_cast mul_inv_cancel₀ hc.ne', one_smul]

/-- Postcomposing an Asplund operator with a bounded linear operator gives an Asplund operator. -/
theorem IsAsplundOperator.clm_comp {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    {T : E →L[ℂ] F} (hT : T.IsAsplundOperator) (S : F →L[ℂ] G) :
    (S.comp T).IsAsplundOperator := by
  rw [isAsplundOperator_def, coe_comp, image_comp]; exact IsAsplundSet.image S hT

/-- The set of Asplund operators is closed in the operator-norm topology. -/
theorem isClosed_setOfPred_isAsplundOperator :
    IsClosed {T : E →L[ℂ] F | T.IsAsplundOperator} := by
  classical
  refine isClosed_of_closure_subset fun T hT ↦ ?_
  change T.IsAsplundOperator
  rw [isAsplundOperator_def, isAsplundSet_iff_closedBall]
  refine ⟨T.lipschitzWith.isBounded_image isBounded_closedBall, fun D hDT hDc ↦ ?_⟩
  choose x hx hTx using fun d : D ↦ hDT d.property
  have happrox (n : ℕ) :
      ∃ S : E →L[ℂ] F, S.IsAsplundOperator ∧ ‖T - S‖ < 1 / ((n : ℝ) + 1) := by
    obtain ⟨S, hS, hST⟩ := Metric.mem_closure_iff.1 hT (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨S, hS, by rwa [dist_eq_norm] at hST⟩
  choose S hS hTS using happrox
  let : Countable D := hDc.to_subtype
  have hCS (n : ℕ) : ∃ C : Set (StrongDual ℂ F),
      C.Countable ∧ C ⊆ closedBall (0 : StrongDual ℂ F) 1 ∧
        ∀ y ∈ closedBall (0 : StrongDual ℂ F) 1, ∀ ε > 0,
          ∃ c ∈ C, ∀ a : D, ‖y (S n (x a)) - c (S n (x a))‖ < ε := by
    obtain ⟨-, hSn⟩ := isAsplundSet_iff_closedBall.1 (hS n)
    obtain ⟨C, hCc, hCsub, hC⟩ :=
      hSn (Set.range (fun a : D ↦ S n (x a))) (by rintro _ ⟨a, rfl⟩; exact ⟨x a, hx a, rfl⟩)
        (Set.countable_range _)
    exact ⟨C, hCc, hCsub, fun y hy ε hε ↦
      let ⟨c, hcC, hc⟩ := hC y hy ε hε
      ⟨c, hcC, fun a ↦ hc _ ⟨a, rfl⟩⟩⟩
  choose Cn hCnc hCnsub hCn using hCS
  refine ⟨⋃ n : ℕ, Cn n, Set.countable_iUnion hCnc, Set.iUnion_subset hCnsub,
    fun y hy ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  obtain ⟨c, hcCn, hc⟩ := hCn n y hy (ε / 2) (half_pos hε)
  refine ⟨c, Set.mem_iUnion.2 ⟨n, hcCn⟩, fun z hz ↦ ?_⟩
  have hcb : ‖c‖ ≤ 1 := mem_closedBall_zero_iff.1 (hCnsub n hcCn)
  have hyb : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
  have hx1 : ‖x ⟨z, hz⟩‖ ≤ 1 := mem_closedBall_zero_iff.1 (hx ⟨z, hz⟩)
  have hTxz : T (x ⟨z, hz⟩) = z := hTx ⟨z, hz⟩
  have hdiff : y z - c z =
      (y - c) ((T - S n) (x ⟨z, hz⟩)) + (y (S n (x ⟨z, hz⟩)) - c (S n (x ⟨z, hz⟩))) := by
    conv_lhs => rw [← hTxz]
    simp [map_sub]
  rw [hdiff]
  calc ‖(y - c) ((T - S n) (x ⟨z, hz⟩)) + (y (S n (x ⟨z, hz⟩)) - c (S n (x ⟨z, hz⟩)))‖
      ≤ ‖(y - c) ((T - S n) (x ⟨z, hz⟩))‖ + ‖y (S n (x ⟨z, hz⟩)) - c (S n (x ⟨z, hz⟩))‖ :=
        norm_add_le _ _
    _ ≤ ‖y - c‖ * (‖T - S n‖ * ‖x ⟨z, hz⟩‖) + ‖y (S n (x ⟨z, hz⟩)) - c (S n (x ⟨z, hz⟩))‖ :=
        add_le_add ((y - c).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_left ((T - S n).le_opNorm _) (norm_nonneg _))) le_rfl
    _ < (1 + 1) * ((ε / 4) * 1) + ε / 2 :=
        add_lt_add_of_le_of_lt
          (mul_le_mul ((norm_sub_le y c).trans (add_le_add hyb hcb))
            (mul_le_mul ((hTS n).le.trans hn.le) hx1 (norm_nonneg _) (by positivity))
            (by positivity) (by positivity))
          (hc ⟨z, hz⟩)
    _ = ε := by ring

/-- If `ι : F →L[ℂ] G` is bounded below and `ι.comp T` is Asplund, then `T` is Asplund. -/
theorem IsAsplundOperator.of_lower_bound_comp {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℂ G] (ι : F →L[ℂ] G) {c : ℝ} (hc : 0 < c) (hι : ∀ y : F, c * ‖y‖ ≤ ‖ι y‖)
    {T : E →L[ℂ] F} (h : (ι.comp T).IsAsplundOperator) : T.IsAsplundOperator := by
  rw [isAsplundOperator_def, coe_comp, image_comp] at h
  exact IsAsplundSet.of_lower_bound ι hc hι h

/-- If `ι : F →L[ℂ] G` is anti-Lipschitz and `ι.comp T` is Asplund, then `T` is Asplund. -/
theorem IsAsplundOperator.of_antilipschitz_comp {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℂ G] (ι : F →L[ℂ] G) {K : ℝ≥0} (hι : AntilipschitzWith K ι)
    {T : E →L[ℂ] F} (h : (ι.comp T).IsAsplundOperator) : T.IsAsplundOperator := by
  rw [isAsplundOperator_def, coe_comp, image_comp] at h
  exact IsAsplundSet.of_antilipschitz ι hι h

end AsplundOperator

section BanachIdealOperations

/-- Injectivity of the ideal of Asplund operators between complex Banach spaces. -/
theorem IsAsplundOperator.of_injective_of_isClosed_range_comp {E F G : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (ι : F →L[ℂ] G) (hinj : Function.Injective ι) (hclosed : IsClosed (Set.range ι))
    {T : E →L[ℂ] F} (h : (ι.comp T).IsAsplundOperator) : T.IsAsplundOperator := by
  obtain ⟨K, hK⟩ := ι.antilipschitz_of_injective_of_isClosed_range hinj hclosed
  exact h.of_antilipschitz_comp ι hK

/-- Surjectivity of the ideal of Asplund operators between complex Banach spaces. -/
theorem IsAsplundOperator.of_comp_surjective {E F G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [SeminormedAddCommGroup F] [NormedSpace ℂ F] (π : G →L[ℂ] E)
    (hsurj : Function.Surjective π) {T : E →L[ℂ] F} (h : (T.comp π).IsAsplundOperator) :
    T.IsAsplundOperator := by
  obtain ⟨C, hC, hpre⟩ := π.exists_preimage_norm_le hsurj
  rw [isAsplundOperator_def] at h ⊢
  refine IsAsplundSet.subset ?_ (IsAsplundSet.smul (C : ℂ) h)
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨z, rfl, hz⟩ := hpre x
  refine ⟨(T.comp π) ((C⁻¹ : ℂ) • z), ⟨(C⁻¹ : ℂ) • z, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hC.le]
    calc C⁻¹ * ‖z‖ ≤ C⁻¹ * (C * ‖π z‖) := by gcongr
      _ ≤ C⁻¹ * (C * 1) := by gcongr; exact mem_closedBall_zero_iff.1 hx
      _ = 1 := by field_simp
  · simp [← smul_assoc,
      show (C : ℂ) * (C⁻¹ : ℂ) = 1 from by exact_mod_cast mul_inv_cancel₀ hC.ne']

end BanachIdealOperations

section WeaklyCompactAndIdeal

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Every weakly compact operator is an Asplund operator. -/
theorem IsWeaklyCompact.isAsplundOperator {T : E →L[ℂ] F} (hT : T.IsWeaklyCompact) :
    T.IsAsplundOperator := by
  have hset : IsWeaklyCompactSet (T '' closedBall 0 1) := by
    rwa [isWeaklyCompactSet_iff, ← isWeaklyCompact_def]
  exact hset.isAsplundSet

/-- Every compact operator is an Asplund operator. -/
theorem _root_.IsCompactOperator.isAsplundOperator {T : E →L[ℂ] F} (hT : IsCompactOperator T) :
    T.IsAsplundOperator :=
  hT.isWeaklyCompact.isAsplundOperator

end WeaklyCompactAndIdeal

section BanachIdeal

/-- The operator ideal $\mathcal{A}$ of Asplund operators. -/
def asplundIdeal : OperatorIdeal.{u} where
  component E F :=
    { carrier := {T : E →L[ℂ] F | T.IsAsplundOperator}
      zero_mem' := isAsplundOperator_zero
      add_mem' := fun hS hT ↦ hS.add hT
      smul_mem' := fun c _ hT ↦ hT.smul c }
  smulRight_mem := fun {E F} _ _ _ _ _ _ f y ↦
    (show IsCompactOperator (f.smulRight y) from
      LinearMap.HasFiniteRange.isCompactOperator
        (show ((f.smulRight y : E →L[ℂ] F) : E →ₗ[ℂ] F).HasFiniteRange from
          finiteRankIdeal.smulRight_mem f y)).isAsplundOperator
  comp_mem := fun S _ R hT ↦ (hT.comp_clm R).clm_comp S

/-- Membership in `asplundIdeal` means `IsAsplundOperator`. -/
@[simp, grind =]
theorem mem_asplundIdeal_iff {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] F} :
    T ∈ asplundIdeal.component E F ↔ T.IsAsplundOperator :=
  Iff.rfl

/-- $\mathcal{A}$ is a closed operator ideal. -/
theorem isClosed_asplundIdeal : asplundIdeal.{u}.IsClosed :=
  fun _ _ ↦ isClosed_setOfPred_isAsplundOperator

/-- $\mathcal{A}$ is an injective operator ideal. -/
theorem isInjective_asplundIdeal : asplundIdeal.{u}.IsInjective :=
  fun _ _ ⟨_, hc, hι⟩ h ↦ h.of_lower_bound_comp _ hc hι

/-- $\mathcal{A}$ is a surjective operator ideal. -/
theorem isSurjective_asplundIdeal : asplundIdeal.{u}.IsSurjective :=
  fun _ π hπ h ↦ h.of_comp_surjective π hπ

/-- $\mathcal{W} \subseteq \mathcal{A}$. -/
theorem weaklyCompactIdeal_le_asplundIdeal : weaklyCompactIdeal.{u} ≤ asplundIdeal.{u} :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ hT.isAsplundOperator

/-- The Banach operator ideal of Asplund operators $(\mathcal{A}, \|\cdot\|)$. -/
def asplundBanachIdeal : BanachOperatorIdeal.{u} :=
  asplundIdeal.toBanachOperatorIdeal isClosed_asplundIdeal

@[simp]
theorem asplundBanachIdeal_toOperatorIdeal :
    asplundBanachIdeal.{u}.toOperatorIdeal = asplundIdeal.{u} := rfl

end BanachIdeal

section HullTransferAndWitnesses

/-- **Hull transfer** for Asplund operators: if `s ⊆ T '' closedBall 0 1` and
`T '' closedBall 0 1 ⊆ closure (complexAbsConvexHull s)`, then `T` is Asplund iff `s` is an Asplund
set. -/
theorem isAsplundOperator_iff_isAsplundSet_of_subset {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : E →L[ℂ] F} {s : Set F} (hs₁ : s ⊆ T '' closedBall 0 1)
    (hs₂ : T '' closedBall 0 1 ⊆ _root_.closure (complexAbsConvexHull s)) :
    T.IsAsplundOperator ↔ IsAsplundSet s :=
  ⟨fun hT ↦ hT.subset hs₁, fun hs ↦ hs.closure_complexAbsConvexHull.subset hs₂⟩

/-- Positive witness: the identity operator on `ℂ` is an Asplund operator. -/
theorem isAsplundOperator_id_complex : (ContinuousLinearMap.id ℂ ℂ).IsAsplundOperator := by
  rw [isAsplundOperator_def, coe_id', image_id]
  exact (isCompact_closedBall (0 : ℂ) 1).isAsplundSet

/-- Negative witness: the identity operator on `ℓ¹(ℕ, ℂ)` is not an Asplund operator. -/
theorem not_isAsplundOperator_id_lp_one :
    ¬ (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 1)).IsAsplundOperator := by
  classical
  intro hasp
  rw [isAsplundOperator_def, coe_id', image_id] at hasp
  let e (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 1 := lp.single 1 n (1 : ℂ)
  obtain ⟨C, hCc, hC⟩ := hasp.2 (Set.range e) (by
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, lp.norm_single zero_lt_one]; simp) (Set.countable_range e)
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · obtain ⟨c, hc, -⟩ := hC 0 (1 / 2) (by norm_num)
    exact hc
  · obtain ⟨g, hg⟩ := hCc.exists_eq_range hCne
    let s (n : ℕ) : ℂ := if ‖(g n) (e n) - 1‖ < 1 / 2 then 0 else 1
    have hs_mem : Memℓp s ∞ := memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩; dsimp only [s]; split_ifs <;> simp⟩
    let y : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) :=
      lp.dualEquiv ℂ ℕ ∞ 1 ENNReal.one_ne_top ⟨s, hs_mem⟩
    obtain ⟨c, hcC, hc⟩ := hC y (1 / 2) (by norm_num)
    have hc_range : c ∈ Set.range g := hg ▸ hcC
    obtain ⟨n, rfl⟩ := hc_range
    have hlt := hc (e n) ⟨n, rfl⟩
    have hyen : y (e n) = s n := by
      simp [y, e, lp.dualEquiv_apply_single]
    rw [hyen] at hlt
    dsimp only [s] at hlt
    split_ifs at hlt with hcase
    · rw [zero_sub, norm_neg] at hlt
      have h1 : (1 : ℝ) ≤ ‖(g n) (e n)‖ + ‖(g n) (e n) - 1‖ := by
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
          _ = ‖(g n) (e n) - ((g n) (e n) - 1)‖ := by ring_nf
          _ ≤ ‖(g n) (e n)‖ + ‖(g n) (e n) - 1‖ := norm_sub_le _ _
      linarith
    · rw [norm_sub_rev] at hlt
      exact hcase hlt

end HullTransferAndWitnesses

end ContinuousLinearMap

end
