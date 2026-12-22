module

public import PaperLib.SetTheory.Descriptive.AsymptoticDimension

import PaperLib.SetTheory.Descriptive.EOne
import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence

/-!
# Metric Boundaries and Layered Borel Toast Hyperfiniteness

This module establishes measurability of natural-radius equivalence-relation boundaries and the
layered Borel interior-absorption (toast) hyperfiniteness theorem on Borel extended metric spaces
with finite natural-radius balls over standard Borel spaces:

1. **Countable Borelness and measurable metric boundaries
   (`Descriptive.IsBorelExtendedMetric.isCountableBorelExtendedMetric_of_finite_rhoBall`,
   `Descriptive.IsBorelExtendedMetric.isCountableBorel_finiteDistSetoid_of_finite_rhoBall`,
   `Descriptive.IsBorelExtendedMetric.measurableSet_rhoBoundary`)**:
   finiteness of closed natural-radius balls `rhoBall ρ x k` implies countability of every
   `FiniteDistRel ρ`-class, yielding countable measurable generators for `finiteDistSetoid hρ` and
   measurability of `{x : X | ∃ y ∈ rhoBall ρ x m, ¬ F x y}` for every Borel equivalence relation
   `F : Setoid X` and `m : ℕ`.
2. **Layered Borel toast exhaustion outside the eventual boundary
   (`Descriptive.IsBorelExtendedMetric.isHyperfiniteBorel_compl_eventually_rhoBoundary`)**:
   given scales `r D Δ : ℕ → ℕ` and Borel equivalence relations `F : ℕ → Setoid X` of `ρ`-diameter
   `≤ D t` satisfying `D 0 ≤ Δ 0`, `D (t + 1) + 2 * Δ t ≤ Δ (t + 1)`, `1 ≤ r 0`, and
   `2 * Δ t + t + 1 ≤ r (t + 1)`, recursive interior absorption produces Borel partial equivalence
   relations of diameter `≤ Δ t` whose stagewise unions exhaust `finiteDistSetoid hρ` outside the
   `finiteDistSetoid hρ`-saturation of the eventual `2 * r t`-boundaries `Z k`.
3. **Concrete witnesses and local-finiteness sharpness
   (`Descriptive.intBlockSetoid`,
   `Descriptive.measurableSet_rhoBoundary_intStepGraph`,
   `Descriptive.isHyperfiniteBorel_compl_eventually_rhoBoundary_intStepGraph`,
   `Descriptive.not_isHyperfiniteBorel_zeroMetric_cantor`)**:
   Euclidean block partitions on `(ℤ, intStepGraph.pathEDist)` witnessing nontrivial boundaries and
   full-space toast hyperfiniteness, contrasted with failure on Cantor space `ℕ → Bool` under the
   zero extended metric when finite balls are omitted.

## Main declarations

- `Descriptive.IsBorelExtendedMetric.isCountableBorelExtendedMetric_of_finite_rhoBall`,
  `Descriptive.IsBorelExtendedMetric.isCountableBorel_finiteDistSetoid_of_finite_rhoBall`,
  `Descriptive.IsBorelExtendedMetric.measurableSet_rhoBoundary`: countable Borelness from finite
  natural-radius balls and Borelness of `m`-radius boundaries.
- `Descriptive.IsBorelExtendedMetric.isHyperfiniteBorel_compl_eventually_rhoBoundary`: hyperfinite
  Borelness of `finiteDistSetoid hρ` on the complement of the eventual-boundary saturations.
- `Descriptive.intBlockSetoid`, `Descriptive.intBlockSetoid_def`,
  `Descriptive.intBlockSetoid_rel`, `Descriptive.measurableSet_rhoBoundary_intStepGraph`,
  `Descriptive.isHyperfiniteBorel_compl_eventually_rhoBoundary_intStepGraph`,
  `Descriptive.not_isHyperfiniteBorel_zeroMetric_cantor`: positive witnesses on `ℤ` and sharpness
  on `ℕ → Bool`.

## References

* Ruijun Wang, *Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*,
  arXiv:2609.17177 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ENNReal Function MeasureTheory Set
open scoped ENNReal

namespace Descriptive

/-! ### 1. Countable Borelness from finite balls and measurable metric boundaries -/

section MetricBoundary

/-- Any Borel extended metric `ρ` whose closed natural-radius balls `rhoBall ρ x k` are all finite
is a countable Borel extended metric (`Descriptive.IsCountableBorelExtendedMetric`). -/
theorem IsBorelExtendedMetric.isCountableBorelExtendedMetric_of_finite_rhoBall.{u}
    {X : Type u} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite) :
    IsCountableBorelExtendedMetric ρ := by
  rw [isCountableBorelExtendedMetric_def]
  refine ⟨hρ, fun x ↦ ?_⟩
  have h_eq : {y : X | FiniteDistRel ρ x y} = ⋃ k : ℕ, rhoBall ρ x (k : ℝ≥0∞) := by
    ext y
    rw [Set.mem_iUnion]
    change FiniteDistRel ρ x y ↔ ∃ k : ℕ, y ∈ rhoBall ρ x (k : ℝ≥0∞)
    simp only [finiteDistRel_iff, mem_rhoBall_iff]
    refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_le_of_lt hk (natCast_lt_top k)⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (ρ x y).toNNReal
    refine ⟨k, ?_⟩
    calc ρ x y = ((ρ x y).toNNReal : ℝ≥0∞) := (coe_toNNReal hlt.ne).symm
      _ ≤ (k : ℝ≥0∞) := by exact_mod_cast hk.le
  rw [h_eq]
  exact countable_iUnion fun k ↦ (hfin_ball k x).countable

/-- For any Borel extended metric `ρ` with finite natural-radius balls, `finiteDistSetoid hρ` is a
countable Borel equivalence relation (`Setoid.IsCountableBorel`). -/
theorem IsBorelExtendedMetric.isCountableBorel_finiteDistSetoid_of_finite_rhoBall.{u}
    {X : Type u} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite) :
    (finiteDistSetoid hρ).IsCountableBorel :=
  (hρ.isCountableBorelExtendedMetric_of_finite_rhoBall hfin_ball).isCountableBorel_finiteDistSetoid

/-- Measurability of the `m`-radius boundary `{x : X | ∃ y ∈ rhoBall ρ x m, ¬ F x y}` of a Borel
equivalence relation `F` with respect to a Borel extended metric `ρ` having finite natural-radius
balls on a standard Borel space `X`. -/
theorem IsBorelExtendedMetric.measurableSet_rhoBoundary.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    {F : Setoid X} (hF : F.IsBorel) (m : ℕ) :
    MeasurableSet {x : X | ∃ y ∈ rhoBall ρ x (m : ℝ≥0∞), ¬ F x y} := by
  have hcnt := hρ.isCountableBorel_finiteDistSetoid_of_finite_rhoBall hfin_ball
  obtain ⟨g, _, hg_meas, hg_gen⟩ := hcnt.exists_measurable_generators_id
  have h_eq : {x : X | ∃ y ∈ rhoBall ρ x (m : ℝ≥0∞), ¬ F x y} =
      ⋃ j : ℕ, ({x : X | ρ x (g j x) ≤ (m : ℝ≥0∞)} ∩ {x : X | F x (g j x)}ᶜ) := by
    ext x
    rw [Set.mem_iUnion]
    change (∃ y ∈ rhoBall ρ x (m : ℝ≥0∞), ¬ F x y) ↔
      ∃ j : ℕ, x ∈ {z : X | ρ z (g j z) ≤ (m : ℝ≥0∞)} ∩ {z : X | F z (g j z)}ᶜ
    constructor
    · rintro ⟨y, hy_ball, hnotF⟩
      rw [mem_rhoBall_iff] at hy_ball
      have hfin_xy : finiteDistSetoid hρ x y := by
        rw [finiteDistSetoid_rel]
        exact lt_of_le_of_lt hy_ball (natCast_lt_top m)
      obtain ⟨j, rfl⟩ := (hg_gen x y).mp hfin_xy
      exact ⟨j, hy_ball, hnotF⟩
    · rintro ⟨j, hj_le, hnotF⟩
      refine ⟨g j x, ?_, hnotF⟩
      rw [mem_rhoBall_iff]
      exact hj_le
  rw [h_eq]
  refine MeasurableSet.iUnion fun j ↦ ?_
  have hmap : Measurable (fun x : X ↦ (x, g j x)) := measurable_id.prodMk (hg_meas j)
  have hle_meas : MeasurableSet {x : X | ρ x (g j x) ≤ (m : ℝ≥0∞)} :=
    (hρ.measurableSet_le (m : ℝ≥0∞)).preimage hmap
  have hrel_meas : MeasurableSet {x : X | F x (g j x)}ᶜ :=
    (hF.measurableSet_setOf.preimage hmap).compl
  exact hle_meas.inter hrel_meas

end MetricBoundary

/-! ### 2. Recursive layered Borel toast partial equivalence relations -/

section LayeredToast

private def toastInt {X : Type*} (ρ : X → X → ℝ≥0∞) (r : ℕ → ℕ) (F : ℕ → Setoid X)
    (t : ℕ) : Set X :=
  {x : X | ∀ y ∈ rhoBall ρ x (r t : ℝ≥0∞), F t x y}

private lemma measurableSet_toastInt {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    (r : ℕ → ℕ) {F : ℕ → Setoid X} (hF_borel : ∀ t : ℕ, (F t).IsBorel) (t : ℕ) :
    MeasurableSet (toastInt ρ r F t) := by
  have h_eq : toastInt ρ r F t =
      {x : X | ∃ y ∈ rhoBall ρ x (r t : ℝ≥0∞), ¬ F t x y}ᶜ := by
    ext x
    simp [toastInt]
  rw [h_eq]
  exact (hρ.measurableSet_rhoBoundary hfin_ball (hF_borel t) (r t)).compl

private lemma delta_mono {D Δ : ℕ → ℕ}
    (hΔ_succ : ∀ t : ℕ, D (t + 1) + 2 * Δ t ≤ Δ (t + 1)) {j t : ℕ} (hjt : j ≤ t) :
    Δ j ≤ Δ t := by
  refine monotone_nat_of_le_succ (fun k ↦ ?_) hjt
  have hk := hΔ_succ k
  omega

private lemma self_le_r {Δ r : ℕ → ℕ} (hr_zero : 1 ≤ r 0)
    (hr_succ : ∀ t : ℕ, 2 * Δ t + t + 1 ≤ r (t + 1)) (t : ℕ) :
    t ≤ r t := by
  cases t with
  | zero => omega
  | succ k =>
    have hk := hr_succ k
    omega

private def toastPiece {X : Type*} (ρ : X → X → ℝ≥0∞) (r : ℕ → ℕ) (F : ℕ → Setoid X)
    (t : ℕ) (prev : Fin (t + 1) → X → X → Prop) (u x : X) : Prop :=
  u ∈ toastInt ρ r F (t + 1) ∧
    ((x ∈ toastInt ρ r F (t + 1) ∧ F (t + 1) u x) ∨
      ∃ j : Fin (t + 1), ∃ w : X,
        w ∈ toastInt ρ r F (t + 1) ∧ F (t + 1) u w ∧ prev j w x)

private def toastRelAll {X : Type*} (ρ : X → X → ℝ≥0∞) (r : ℕ → ℕ) (F : ℕ → Setoid X) :
    (t : ℕ) → Fin (t + 1) → X → X → Prop
  | 0 => fun _ x y ↦ x ∈ toastInt ρ r F 0 ∧ y ∈ toastInt ρ r F 0 ∧ F 0 x y
  | t + 1 =>
      let prev := toastRelAll ρ r F t
      Fin.lastCases
        (fun x y ↦ ∃ u : X, toastPiece ρ r F t prev u x ∧ toastPiece ρ r F t prev u y)
        prev

private def toastRel {X : Type*} (ρ : X → X → ℝ≥0∞) (r : ℕ → ℕ) (F : ℕ → Setoid X)
    (t : ℕ) : X → X → Prop :=
  toastRelAll ρ r F t (Fin.last t)

private lemma toastRelAll_eq {X : Type*} (ρ : X → X → ℝ≥0∞) (r : ℕ → ℕ) (F : ℕ → Setoid X) :
    ∀ (t : ℕ) (j : Fin (t + 1)), toastRelAll ρ r F t j = toastRel ρ r F j.val
  | 0, j => by
    have hj2 := j.isLt
    have hj : j = Fin.last 0 := Fin.ext (by omega)
    rw [hj]
    rfl
  | t + 1, j => by
    refine j.lastCases ?_ (fun i ↦ ?_)
    · rfl
    · change Fin.lastCases _ (toastRelAll ρ r F t) i.castSucc = toastRel ρ r F i.castSucc.val
      rw [Fin.lastCases_castSucc, Fin.val_castSucc]
      exact toastRelAll_eq ρ r F t i

private def toastStepPiece {X : Type*} (ρ : X → X → ℝ≥0∞) (r : ℕ → ℕ) (F : ℕ → Setoid X)
    (t : ℕ) (u x : X) : Prop :=
  toastPiece ρ r F t (fun j ↦ toastRel ρ r F j.val) u x

private lemma toastRel_zero {X : Type*} {ρ : X → X → ℝ≥0∞} {r : ℕ → ℕ} {F : ℕ → Setoid X}
    {x y : X} :
    toastRel ρ r F 0 x y ↔ x ∈ toastInt ρ r F 0 ∧ y ∈ toastInt ρ r F 0 ∧ F 0 x y :=
  Iff.rfl

private lemma toastRel_succ {X : Type*} {ρ : X → X → ℝ≥0∞} {r : ℕ → ℕ} {F : ℕ → Setoid X}
    {t : ℕ} {x y : X} :
    toastRel ρ r F (t + 1) x y ↔
      ∃ u : X, toastStepPiece ρ r F t u x ∧ toastStepPiece ρ r F t u y := by
  have hprev : toastRelAll ρ r F t = fun j : Fin (t + 1) ↦ toastRel ρ r F j.val :=
    funext (toastRelAll_eq ρ r F t)
  change Fin.lastCases _ (toastRelAll ρ r F t) (Fin.last (t + 1)) x y ↔ _
  rw [Fin.lastCases_last, hprev]
  rfl

private lemma toastRel_symm {X : Type*} {ρ : X → X → ℝ≥0∞} {r : ℕ → ℕ} {F : ℕ → Setoid X}
    {t : ℕ} {x y : X} (h : toastRel ρ r F t x y) :
    toastRel ρ r F t y x := by
  cases t with
  | zero =>
    obtain ⟨hx, hy, hxy⟩ := toastRel_zero.mp h
    exact toastRel_zero.mpr ⟨hy, hx, (F 0).symm hxy⟩
  | succ m =>
    obtain ⟨u, hux, huy⟩ := toastRel_succ.mp h
    exact toastRel_succ.mpr ⟨u, huy, hux⟩

private lemma toastRel_of_mem_toastInt {X : Type*} {ρ : X → X → ℝ≥0∞} {r : ℕ → ℕ}
    {F : ℕ → Setoid X} {t : ℕ} {x y : X}
    (hx : x ∈ toastInt ρ r F t) (hy : y ∈ toastInt ρ r F t) (hxy : F t x y) :
    toastRel ρ r F t x y := by
  cases t with
  | zero =>
    exact toastRel_zero.mpr ⟨hx, hy, hxy⟩
  | succ m =>
    refine toastRel_succ.mpr ⟨x, ?_, ?_⟩
    · exact ⟨hx, Or.inl ⟨hx, (F (m + 1)).refl x⟩⟩
    · exact ⟨hx, Or.inl ⟨hy, hxy⟩⟩

private lemma toastStepPiece_congr_rep {X : Type*} {ρ : X → X → ℝ≥0∞} {r : ℕ → ℕ}
    {F : ℕ → Setoid X} {t : ℕ} {u₁ u₂ x : X}
    (hu₁ : u₁ ∈ toastInt ρ r F (t + 1)) (hu₁₂ : F (t + 1) u₁ u₂)
    (hp : toastStepPiece ρ r F t u₂ x) :
    toastStepPiece ρ r F t u₁ x := by
  refine ⟨hu₁, ?_⟩
  rcases hp.2 with ⟨hx_int, hu₂x⟩ | ⟨j, w, hw_int, hu₂w, hwx⟩
  · exact Or.inl ⟨hx_int, (F (t + 1)).trans hu₁₂ hu₂x⟩
  · exact Or.inr ⟨j, w, hw_int, (F (t + 1)).trans hu₁₂ hu₂w, hwx⟩

private lemma toastStepPiece_exists_anchor {X : Type*} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    {r : ℕ → ℕ} {F : ℕ → Setoid X} {D Δ : ℕ → ℕ}
    (hΔ_succ : ∀ k : ℕ, D (k + 1) + 2 * Δ k ≤ Δ (k + 1))
    {t : ℕ}
    (hdiam_prev : ∀ j : Fin (t + 1), ∀ a b : X, toastRel ρ r F j.val a b → ρ a b ≤ (Δ j.val : ℝ≥0∞))
    {u x : X} (hp : toastStepPiece ρ r F t u x) :
    ∃ w : X, w ∈ toastInt ρ r F (t + 1) ∧ F (t + 1) u w ∧ ρ w x ≤ (Δ t : ℝ≥0∞) := by
  rcases hp.2 with ⟨hx_int, hux⟩ | ⟨j, w, hw_int, huw, hwx⟩
  · refine ⟨x, hx_int, hux, ?_⟩
    rw [hρ.self x]
    exact zero_le
  · refine ⟨w, hw_int, huw, ?_⟩
    have hjt : j.val ≤ t := Nat.lt_succ_iff.mp j.isLt
    exact (hdiam_prev j w x hwx).trans (Nat.cast_le.mpr (delta_mono hΔ_succ hjt))

private lemma toastRel_properties {X : Type*} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (r : ℕ → ℕ) (F : ℕ → Setoid X) (D Δ : ℕ → ℕ)
    (hF_diam : ∀ (t : ℕ) ⦃x y : X⦄, F t x y → ρ x y ≤ (D t : ℝ≥0∞))
    (hΔ_zero : D 0 ≤ Δ 0)
    (hΔ_succ : ∀ t : ℕ, D (t + 1) + 2 * Δ t ≤ Δ (t + 1))
    (hr_succ : ∀ t : ℕ, 2 * Δ t + t + 1 ≤ r (t + 1)) :
    ∀ t : ℕ,
      (∀ x y : X, toastRel ρ r F t x y → ρ x y ≤ (Δ t : ℝ≥0∞)) ∧
      (∀ x y z : X, toastRel ρ r F t x y → toastRel ρ r F t y z → toastRel ρ r F t x z) ∧
      (∀ j : ℕ, j < t → ∀ x y z : X,
        toastRel ρ r F j x y → toastRel ρ r F t y z → toastRel ρ r F t x z) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy
        obtain ⟨_, _, hF0⟩ := toastRel_zero.mp hxy
        exact (hF_diam 0 hF0).trans (Nat.cast_le.mpr hΔ_zero)
      · intro x y z hxy hyz
        obtain ⟨hx, _, hFxy⟩ := toastRel_zero.mp hxy
        obtain ⟨_, hz, hFyz⟩ := toastRel_zero.mp hyz
        exact toastRel_zero.mpr ⟨hx, hz, (F 0).trans hFxy hFyz⟩
      · intro j hj
        exact False.elim (Nat.not_lt_zero j hj)
    | succ m =>
      have hdiam_prev : ∀ j : Fin (m + 1), ∀ a b : X,
          toastRel ρ r F j.val a b → ρ a b ≤ (Δ j.val : ℝ≥0∞) :=
        fun j ↦ (ih j.val j.isLt).1
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy
        obtain ⟨u, hux, huy⟩ := toastRel_succ.mp hxy
        obtain ⟨w₁, _, huw₁, hρ₁⟩ := toastStepPiece_exists_anchor hρ hΔ_succ hdiam_prev hux
        obtain ⟨w₂, _, huw₂, hρ₂⟩ := toastStepPiece_exists_anchor hρ hΔ_succ hdiam_prev huy
        have hw₁₂ : F (m + 1) w₁ w₂ := (F (m + 1)).trans ((F (m + 1)).symm huw₁) huw₂
        have hρ₁₂ : ρ w₁ w₂ ≤ (D (m + 1) : ℝ≥0∞) := hF_diam (m + 1) hw₁₂
        calc ρ x y ≤ ρ x w₁ + ρ w₁ y := hρ.triangle x w₁ y
          _ ≤ ρ x w₁ + (ρ w₁ w₂ + ρ w₂ y) := add_le_add le_rfl (hρ.triangle w₁ w₂ y)
          _ = ρ w₁ x + (ρ w₁ w₂ + ρ w₂ y) := by rw [hρ.comm x w₁]
          _ ≤ (Δ m : ℝ≥0∞) + ((D (m + 1) : ℝ≥0∞) + (Δ m : ℝ≥0∞)) :=
              add_le_add hρ₁ (add_le_add hρ₁₂ hρ₂)
          _ = ((Δ m + (D (m + 1) + Δ m) : ℕ) : ℝ≥0∞) := by simp only [Nat.cast_add]
          _ ≤ (Δ (m + 1) : ℝ≥0∞) := by
              refine Nat.cast_le.mpr ?_
              have hm := hΔ_succ m
              omega
      · intro x y z hxy hyz
        obtain ⟨u₁, hu₁x, hu₁y⟩ := toastRel_succ.mp hxy
        obtain ⟨u₂, hu₂y, hu₂z⟩ := toastRel_succ.mp hyz
        obtain ⟨w₁, hw₁_int, hu₁w₁, hρ₁⟩ :=
          toastStepPiece_exists_anchor hρ hΔ_succ hdiam_prev hu₁y
        obtain ⟨w₂, _, hu₂w₂, hρ₂⟩ :=
          toastStepPiece_exists_anchor hρ hΔ_succ hdiam_prev hu₂y
        have hw₂_ball : w₂ ∈ rhoBall ρ w₁ (r (m + 1) : ℝ≥0∞) := by
          rw [mem_rhoBall_iff]
          calc ρ w₁ w₂ ≤ ρ w₁ y + ρ y w₂ := hρ.triangle w₁ y w₂
            _ = ρ w₁ y + ρ w₂ y := by rw [hρ.comm y w₂]
            _ ≤ (Δ m : ℝ≥0∞) + (Δ m : ℝ≥0∞) := add_le_add hρ₁ hρ₂
            _ = ((Δ m + Δ m : ℕ) : ℝ≥0∞) := by simp only [Nat.cast_add]
            _ ≤ (r (m + 1) : ℝ≥0∞) := by
                refine Nat.cast_le.mpr ?_
                have hm := hr_succ m
                omega
        have hw₁₂ : F (m + 1) w₁ w₂ := hw₁_int w₂ hw₂_ball
        have hu₁₂ : F (m + 1) u₁ u₂ :=
          (F (m + 1)).trans hu₁w₁ ((F (m + 1)).trans hw₁₂ ((F (m + 1)).symm hu₂w₂))
        exact toastRel_succ.mpr ⟨u₁, hu₁x, toastStepPiece_congr_rep hu₁x.1 hu₁₂ hu₂z⟩
      · intro j hj x y z hxy hyz
        obtain ⟨u, huy, huz⟩ := toastRel_succ.mp hyz
        refine toastRel_succ.mpr ⟨u, ?_, huz⟩
        have hu_int : u ∈ toastInt ρ r F (m + 1) := huy.1
        rcases huy.2 with ⟨hy_int, huy_F⟩ | ⟨j', w, hw_int, huw_F, hwy⟩
        · exact ⟨hu_int, Or.inr ⟨⟨j, hj⟩, y, hy_int, huy_F, toastRel_symm hxy⟩⟩
        · rcases lt_trichotomy j j'.val with hlt | heq | hgt
          · have hxw : toastRel ρ r F j'.val x w :=
              (ih j'.val j'.isLt).2.2 j hlt x y w hxy (toastRel_symm hwy)
            exact ⟨hu_int, Or.inr ⟨j', w, hw_int, huw_F, toastRel_symm hxw⟩⟩
          · subst heq
            have hwx : toastRel ρ r F j'.val w x :=
              (ih j'.val j'.isLt).2.1 w y x hwy (toastRel_symm hxy)
            exact ⟨hu_int, Or.inr ⟨j', w, hw_int, huw_F, hwx⟩⟩
          · have hwx : toastRel ρ r F j w x :=
              (ih j hj).2.2 j'.val hgt w y x hwy (toastRel_symm hxy)
            exact ⟨hu_int, Or.inr ⟨⟨j, hj⟩, w, hw_int, huw_F, hwx⟩⟩

private lemma measurableSet_toastStepPiece {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    (r : ℕ → ℕ) {F : ℕ → Setoid X} (hF_borel : ∀ t : ℕ, (F t).IsBorel)
    {D : ℕ → ℕ} (hF_diam : ∀ (t : ℕ) ⦃x y : X⦄, F t x y → ρ x y ≤ (D t : ℝ≥0∞))
    {g : ℕ → X → X} (hg_meas : ∀ k : ℕ, Measurable (g k))
    (hg_gen : ∀ x y : X, finiteDistSetoid hρ x y ↔ ∃ k : ℕ, g k x = y)
    {m : ℕ}
    (hmeas_prev : ∀ j : Fin (m + 1), MeasurableSet {p : X × X | toastRel ρ r F j.val p.1 p.2}) :
    MeasurableSet {q : X × X | toastStepPiece ρ r F m q.1 q.2} := by
  have hint : MeasurableSet (toastInt ρ r F (m + 1)) :=
    measurableSet_toastInt hρ hfin_ball r hF_borel (m + 1)
  have h_eq : {q : X × X | toastStepPiece ρ r F m q.1 q.2} =
      {q : X × X | q.1 ∈ toastInt ρ r F (m + 1)} ∩
        (({q : X × X | q.2 ∈ toastInt ρ r F (m + 1)} ∩ {q : X × X | F (m + 1) q.1 q.2}) ∪
          ⋃ (j : Fin (m + 1)) (n : ℕ),
            ({q : X × X | g n q.1 ∈ toastInt ρ r F (m + 1)} ∩
              ({q : X × X | F (m + 1) q.1 (g n q.1)} ∩
                {q : X × X | toastRel ρ r F j.val (g n q.1) q.2}))) := by
    ext ⟨u, x⟩
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
    change toastStepPiece ρ r F m u x ↔ _
    refine and_congr_right fun _ ↦ or_congr_right ?_
    constructor
    · rintro ⟨j, w, hw_int, huw, hwx⟩
      have hfin_uw : finiteDistSetoid hρ u w := by
        rw [finiteDistSetoid_rel]
        exact lt_of_le_of_lt (hF_diam (m + 1) huw) (natCast_lt_top (D (m + 1)))
      obtain ⟨n, rfl⟩ := (hg_gen u w).mp hfin_uw
      exact ⟨j, n, hw_int, huw, hwx⟩
    · rintro ⟨j, n, hgn_int, hugn, hgnx⟩
      exact ⟨j, g n u, hgn_int, hugn, hgnx⟩
  rw [h_eq]
  refine (hint.preimage measurable_fst).inter (MeasurableSet.union ?_ ?_)
  · exact (hint.preimage measurable_snd).inter (hF_borel (m + 1)).measurableSet_setOf
  · refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun n ↦ ?_
    have hgn : Measurable (fun q : X × X ↦ g n q.1) := (hg_meas n).comp measurable_fst
    have hm1 : MeasurableSet {q : X × X | g n q.1 ∈ toastInt ρ r F (m + 1)} :=
      hint.preimage hgn
    have hm2 : MeasurableSet {q : X × X | F (m + 1) q.1 (g n q.1)} :=
      (hF_borel (m + 1)).measurableSet_setOf.preimage (measurable_fst.prodMk hgn)
    have hm3 : MeasurableSet {q : X × X | toastRel ρ r F j.val (g n q.1) q.2} :=
      (hmeas_prev j).preimage (hgn.prodMk measurable_snd)
    exact hm1.inter (hm2.inter hm3)

private lemma measurableSet_toastRel {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    (r : ℕ → ℕ) (F : ℕ → Setoid X) (D Δ : ℕ → ℕ)
    (hF_borel : ∀ t : ℕ, (F t).IsBorel)
    (hF_diam : ∀ (t : ℕ) ⦃x y : X⦄, F t x y → ρ x y ≤ (D t : ℝ≥0∞))
    (hΔ_zero : D 0 ≤ Δ 0)
    (hΔ_succ : ∀ t : ℕ, D (t + 1) + 2 * Δ t ≤ Δ (t + 1))
    (hr_succ : ∀ t : ℕ, 2 * Δ t + t + 1 ≤ r (t + 1)) :
    ∀ t : ℕ, MeasurableSet {p : X × X | toastRel ρ r F t p.1 p.2} := by
  have hcnt := hρ.isCountableBorel_finiteDistSetoid_of_finite_rhoBall hfin_ball
  obtain ⟨g, _, hg_meas, hg_gen⟩ := hcnt.exists_measurable_generators_id
  have hprops := toastRel_properties hρ r F D Δ hF_diam hΔ_zero hΔ_succ hr_succ
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have hint0 : MeasurableSet (toastInt ρ r F 0) :=
        measurableSet_toastInt hρ hfin_ball r hF_borel 0
      have h_eq : {p : X × X | toastRel ρ r F 0 p.1 p.2} =
          ({p : X × X | p.1 ∈ toastInt ρ r F 0} ∩ {p : X × X | p.2 ∈ toastInt ρ r F 0}) ∩
            {p : X × X | F 0 p.1 p.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_inter_iff]
        change toastRel ρ r F 0 x y ↔ (x ∈ toastInt ρ r F 0 ∧ y ∈ toastInt ρ r F 0) ∧ F 0 x y
        rw [toastRel_zero, and_assoc]
      rw [h_eq]
      exact ((hint0.preimage measurable_fst).inter (hint0.preimage measurable_snd)).inter
        (hF_borel 0).measurableSet_setOf
    | succ m =>
      have hpiece : MeasurableSet {q : X × X | toastStepPiece ρ r F m q.1 q.2} :=
        measurableSet_toastStepPiece hρ hfin_ball r hF_borel hF_diam hg_meas hg_gen
          (fun j ↦ ih j.val j.isLt)
      have hdiam_prev : ∀ j : Fin (m + 1), ∀ a b : X,
          toastRel ρ r F j.val a b → ρ a b ≤ (Δ j.val : ℝ≥0∞) :=
        fun j ↦ (hprops j.val).1
      have h_eq : {p : X × X | toastRel ρ r F (m + 1) p.1 p.2} =
          ⋃ k : ℕ,
            ({p : X × X | toastStepPiece ρ r F m (g k p.1) p.1} ∩
              {p : X × X | toastStepPiece ρ r F m (g k p.1) p.2}) := by
        ext ⟨x, y⟩
        rw [Set.mem_iUnion]
        change toastRel ρ r F (m + 1) x y ↔
          ∃ k : ℕ, (x, y) ∈ {p : X × X | toastStepPiece ρ r F m (g k p.1) p.1} ∩
            {p : X × X | toastStepPiece ρ r F m (g k p.1) p.2}
        rw [toastRel_succ]
        constructor
        · rintro ⟨u, hux, huy⟩
          obtain ⟨w, _, huw, hρwx⟩ := toastStepPiece_exists_anchor hρ hΔ_succ hdiam_prev hux
          have hfin_xu : finiteDistSetoid hρ x u := by
            rw [finiteDistSetoid_rel]
            have hlt : ρ u x < ⊤ := by
              calc ρ u x ≤ ρ u w + ρ w x := hρ.triangle u w x
                _ < ⊤ := ENNReal.add_lt_top.mpr
                  ⟨lt_of_le_of_lt (hF_diam (m + 1) huw) (natCast_lt_top _),
                    lt_of_le_of_lt hρwx (natCast_lt_top _)⟩
            rwa [hρ.comm x u]
          obtain ⟨k, rfl⟩ := (hg_gen x u).mp hfin_xu
          exact ⟨k, hux, huy⟩
        · rintro ⟨k, hkx, hky⟩
          exact ⟨g k x, hkx, hky⟩
      rw [h_eq]
      refine MeasurableSet.iUnion fun k ↦ ?_
      have hgk : Measurable (fun p : X × X ↦ g k p.1) := (hg_meas k).comp measurable_fst
      exact (hpiece.preimage (hgk.prodMk measurable_fst)).inter
        (hpiece.preimage (hgk.prodMk measurable_snd))

/-- **Layered Borel toast hyperfiniteness outside the eventual boundary**: given sequences
`r : ℕ → ℕ`, `F : ℕ → Setoid X`, and `D Δ : ℕ → ℕ` satisfying `D 0 ≤ Δ 0`,
`D (t + 1) + 2 * Δ t ≤ Δ (t + 1)`, `1 ≤ r 0`, and `2 * Δ t + t + 1 ≤ r (t + 1)`, the
finite-distance equivalence relation `finiteDistSetoid hρ` is hyperfinite Borel on the complement
of the union of the `finiteDistSetoid hρ`-saturations of
`Z k = ⋂_{t ≥ k} {x | ∃ y ∈ rhoBall ρ x (2 * r t), ¬ F t x y}`. -/
theorem IsBorelExtendedMetric.isHyperfiniteBorel_compl_eventually_rhoBoundary.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    (r : ℕ → ℕ) (F : ℕ → Setoid X) (D Δ : ℕ → ℕ)
    (hF_borel : ∀ t : ℕ, (F t).IsBorel)
    (hF_diam : ∀ (t : ℕ) ⦃x y : X⦄, F t x y → ρ x y ≤ (D t : ℝ≥0∞))
    (hΔ_zero : D 0 ≤ Δ 0)
    (hΔ_succ : ∀ t : ℕ, D (t + 1) + 2 * Δ t ≤ Δ (t + 1))
    (hr_zero : 1 ≤ r 0)
    (hr_succ : ∀ t : ℕ, 2 * Δ t + t + 1 ≤ r (t + 1)) :
    let Z : ℕ → Set X := fun k ↦
      ⋂ t : ℕ, ⋂ _ : k ≤ t,
        {x : X | ∃ y ∈ rhoBall ρ x ((2 * r t : ℕ) : ℝ≥0∞), ¬ F t x y}
    ((finiteDistSetoid hρ).comap
      (Subtype.val :
        ({x : X | ∃ k : ℕ, ∃ z ∈ Z k, finiteDistSetoid hρ x z}ᶜ : Set X) →
          X)).IsHyperfiniteBorel := by
  dsimp only
  let Z : ℕ → Set X := fun k ↦
    ⋂ t : ℕ, ⋂ _ : k ≤ t,
      {x : X | ∃ y ∈ rhoBall ρ x ((2 * r t : ℕ) : ℝ≥0∞), ¬ F t x y}
  let W : Set X := {x : X | ∃ k : ℕ, ∃ z ∈ Z k, finiteDistSetoid hρ x z}ᶜ
  have hprops := toastRel_properties hρ r F D Δ hF_diam hΔ_zero hΔ_succ hr_succ
  have hmeas_rel :=
    measurableSet_toastRel hρ hfin_ball r F D Δ hF_borel hF_diam hΔ_zero hΔ_succ hr_succ
  let stageSetoid : ℕ → Setoid W := fun N ↦
    { r := fun u v ↦ u = v ∨ ∃ t ≤ N, toastRel ρ r F t u.val v.val
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun h ↦
            h.elim (fun huv ↦ Or.inl huv.symm)
              fun ⟨t, htN, hP⟩ ↦ Or.inr ⟨t, htN, toastRel_symm hP⟩
          trans := fun {u v w} h₁ h₂ ↦ by
            rcases h₁ with rfl | ⟨t₁, ht₁N, hP₁⟩
            · exact h₂
            · rcases h₂ with rfl | ⟨t₂, ht₂N, hP₂⟩
              · exact Or.inr ⟨t₁, ht₁N, hP₁⟩
              · rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
                · exact Or.inr ⟨t₂, ht₂N, (hprops t₂).2.2 t₁ hlt u.val v.val w.val hP₁ hP₂⟩
                · exact Or.inr ⟨t₁, ht₁N, (hprops t₁).2.1 u.val v.val w.val hP₁ hP₂⟩
                · have hwu : toastRel ρ r F t₁ w.val u.val :=
                    (hprops t₁).2.2 t₂ hgt w.val v.val u.val (toastRel_symm hP₂) (toastRel_symm hP₁)
                  exact Or.inr ⟨t₁, ht₁N, toastRel_symm hwu⟩ } }
  refine Setoid.IsHyperfiniteBorel.of_exists_isFiniteBorel (F := stageSetoid) ?_ ?_ ?_
  · intro N
    rw [Setoid.isFiniteBorel_iff, Setoid.isBorel_iff]
    refine ⟨?_, fun u ↦ ?_⟩
    · have h_eq : {p : W × W | stageSetoid N p.1 p.2} =
          {p : W × W | p.1.val = p.2.val} ∪
            ⋃ t : Fin (N + 1), {p : W × W | toastRel ρ r F t.val p.1.val p.2.val} := by
        ext ⟨u, v⟩
        simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_iff]
        change (u = v ∨ ∃ t ≤ N, toastRel ρ r F t u.val v.val) ↔ _
        rw [Subtype.ext_iff]
        exact or_congr_right
          ⟨fun ⟨t, htN, hP⟩ ↦ ⟨t, Nat.lt_succ_of_le htN, hP⟩,
           fun ⟨t, htN, hP⟩ ↦ ⟨t, Nat.lt_succ_iff.mp htN, hP⟩⟩
      rw [h_eq]
      have hf1 : Measurable (fun p : W × W ↦ p.1.val) := measurable_subtypeVal.comp measurable_fst
      have hf2 : Measurable (fun p : W × W ↦ p.2.val) := measurable_subtypeVal.comp measurable_snd
      refine (hf1.measurableSet_eq_of_standardBorel hf2).union ?_
      exact MeasurableSet.iUnion fun t ↦ (hmeas_rel t.val).preimage (hf1.prodMk hf2)
    · have hS_fin : (insert u.val (rhoBall ρ u.val (Δ N : ℝ≥0∞))).Finite :=
        (hfin_ball (Δ N) u.val).insert u.val
      have hsub : {v : W | stageSetoid N u v} ⊆
          Subtype.val ⁻¹' insert u.val (rhoBall ρ u.val (Δ N : ℝ≥0∞)) := by
        rintro v (rfl | ⟨t, htN, hP⟩)
        · exact Set.mem_insert u.val _
        · refine Set.mem_insert_of_mem u.val ?_
          rw [mem_rhoBall_iff]
          exact ((hprops t).1 u.val v.val hP).trans (Nat.cast_le.mpr (delta_mono hΔ_succ htN))
      exact (hS_fin.preimage Subtype.coe_injective.injOn).subset hsub
  · intro N u v huv
    exact huv.imp_right fun ⟨t, htN, hP⟩ ↦ ⟨t, htN.trans (Nat.le_succ N), hP⟩
  · intro u v
    constructor
    · intro huv
      have hlt : ρ u.val v.val < ⊤ := (finiteDistSetoid_rel hρ).mp huv
      obtain ⟨M, hM⟩ := exists_nat_gt (ρ u.val v.val).toNNReal
      have hρ_uv : ρ u.val v.val ≤ (M : ℝ≥0∞) := by
        calc ρ u.val v.val = ((ρ u.val v.val).toNNReal : ℝ≥0∞) := (coe_toNNReal hlt.ne).symm
          _ ≤ (M : ℝ≥0∞) := by exact_mod_cast hM.le
      have hnotZ : u.val ∉ Z M := fun huZ ↦
        u.property ⟨M, u.val, huZ, (finiteDistSetoid hρ).refl u.val⟩
      have hex_t : ∃ t : ℕ, M ≤ t ∧
          ∀ y ∈ rhoBall ρ u.val ((2 * r t : ℕ) : ℝ≥0∞), F t u.val y := by
        by_contra h_all
        apply hnotZ
        simp only [Z, Set.mem_iInter]
        intro t hMt
        by_contra hnb
        apply h_all
        refine ⟨t, hMt, fun y hy ↦ ?_⟩
        by_contra hnotF
        exact hnb ⟨y, hy, hnotF⟩
      obtain ⟨t, hMt, hclean⟩ := hex_t
      have htr : t ≤ r t := self_le_r hr_zero hr_succ t
      have hu_int : u.val ∈ toastInt ρ r F t := by
        intro y hy
        refine hclean y (rhoBall_mono u.val ?_ hy)
        exact Nat.cast_le.mpr (by omega)
      have hF_uv : F t u.val v.val := by
        refine hclean v.val ?_
        rw [mem_rhoBall_iff]
        exact hρ_uv.trans (Nat.cast_le.mpr (by omega))
      have hv_int : v.val ∈ toastInt ρ r F t := by
        intro w hw
        rw [mem_rhoBall_iff] at hw
        have hF_uw : F t u.val w := by
          refine hclean w ?_
          rw [mem_rhoBall_iff]
          calc ρ u.val w ≤ ρ u.val v.val + ρ v.val w := hρ.triangle u.val v.val w
            _ ≤ (M : ℝ≥0∞) + (r t : ℝ≥0∞) := add_le_add hρ_uv hw
            _ = ((M + r t : ℕ) : ℝ≥0∞) := by simp only [Nat.cast_add]
            _ ≤ ((2 * r t : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (by omega)
        exact (F t).trans ((F t).symm hF_uv) hF_uw
      exact ⟨t, Or.inr ⟨t, le_rfl, toastRel_of_mem_toastInt hu_int hv_int hF_uv⟩⟩
    · rintro ⟨N, rfl | ⟨t, _, hP⟩⟩
      · exact ((finiteDistSetoid hρ).comap Subtype.val).refl u
      · change finiteDistSetoid hρ u.val v.val
        rw [finiteDistSetoid_rel]
        exact lt_of_le_of_lt ((hprops t).1 u.val v.val hP) (natCast_lt_top (Δ t))

end LayeredToast

/-! ### 3. Concrete positive witnesses on `ℤ` and sharpness on Cantor space -/

section Witnesses

/-- Equivalence relation on `ℤ` partitioning the integers into Euclidean quotient blocks of step
`L` (`x / (L : ℤ) = y / (L : ℤ)`). -/
def intBlockSetoid (L : ℕ) : Setoid ℤ where
  r x y := x / (L : ℤ) = y / (L : ℤ)
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma intBlockSetoid_def (L : ℕ) :
    intBlockSetoid L = ⟨fun x y ↦ x / (L : ℤ) = y / (L : ℤ), (intBlockSetoid L).iseqv⟩ := rfl

@[simp]
lemma intBlockSetoid_rel {L : ℕ} {x y : ℤ} :
    intBlockSetoid L x y ↔ x / (L : ℤ) = y / (L : ℤ) := Iff.rfl

private lemma isBorelExtendedMetric_pathEDist_intStepGraph :
    IsBorelExtendedMetric intStepGraph.pathEDist :=
  (SimpleGraph.isCountableBorelExtendedMetric_pathEDist_of_hasBoundedDegree
    isBorelGraph_intStepGraph hasBoundedDegree_intStepGraph).isBorelExtendedMetric

private lemma finite_rhoBall_intStepGraph (k : ℕ) (x : ℤ) :
    (rhoBall intStepGraph.pathEDist x (k : ℝ≥0∞)).Finite := by
  refine (hasBoundedDegree_intStepGraph.finite_edist_le_nat k x).subset fun y hy ↦ ?_
  rw [mem_rhoBall_iff, SimpleGraph.pathEDist_apply] at hy
  exact ENat.toENNReal_le.mp hy

private lemma pathEDist_intStepGraph_eq (x y : ℤ) :
    intStepGraph.pathEDist x y = ((x - y).natAbs : ℝ≥0∞) := by
  rw [SimpleGraph.pathEDist_apply]
  suffices h_ed : intStepGraph.edist x y = ((x - y).natAbs : ℕ∞) by
    rw [h_ed, ENat.toENNReal_coe]
  apply le_antisymm
  · have h_step : ∀ (n : ℕ) (a : ℤ), intStepGraph.edist a (a + n) ≤ (n : ℕ∞) := by
      intro n
      induction n with
      | zero =>
        intro a
        simp
      | succ n ih =>
        intro a
        have hadj : intStepGraph.Adj (a + n) (a + (n + 1 : ℕ)) := by
          rw [intStepGraph_adj]
          omega
        calc intStepGraph.edist a (a + (n + 1 : ℕ))
            ≤ intStepGraph.edist a (a + n) + intStepGraph.edist (a + n) (a + (n + 1 : ℕ)) :=
              intStepGraph.edist_triangle
          _ ≤ (n : ℕ∞) + 1 :=
              add_le_add (ih a) (intStepGraph.edist_eq_one_iff_adj.mpr hadj).le
          _ = ((n + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
    rcases le_total x y with hxy | hyx
    · have hy_eq : x + ((x - y).natAbs : ℤ) = y := by omega
      have hle := h_step (x - y).natAbs x
      rwa [hy_eq] at hle
    · have hx_eq : y + ((x - y).natAbs : ℤ) = x := by omega
      rw [intStepGraph.edist_comm]
      have hle := h_step (x - y).natAbs y
      rwa [hx_eq] at hle
  · cases hed : intStepGraph.edist x y with
    | top => exact le_top
    | coe n =>
      obtain ⟨p, rfl⟩ := intStepGraph.exists_walk_of_edist_eq_coe hed
      clear hed
      refine ENat.natCast_le_natCast.mpr ?_
      induction p with
      | nil => simp
      | @cons a b c hadj _ ih =>
        have hstep : (a - b).natAbs = 1 := intStepGraph_adj.mp hadj
        simp only [SimpleGraph.Walk.length_cons]
        omega

/-- Concrete witness on `(ℤ, intStepGraph.pathEDist)`: the `1`-radius boundary of
`intBlockSetoid 3` is Borel, contains the block endpoint `0`, and excludes the interior point
`1`. -/
theorem measurableSet_rhoBoundary_intStepGraph :
    let B : Set ℤ :=
      {x : ℤ | ∃ y ∈ rhoBall intStepGraph.pathEDist x (1 : ℝ≥0∞), ¬ intBlockSetoid 3 x y}
    MeasurableSet B ∧ (0 : ℤ) ∈ B ∧ (1 : ℤ) ∉ B := by
  dsimp only
  have hF : (intBlockSetoid 3).IsBorel := Setoid.isBorel_iff.mpr MeasurableSet.of_discrete
  refine ⟨isBorelExtendedMetric_pathEDist_intStepGraph.measurableSet_rhoBoundary
    finite_rhoBall_intStepGraph hF 1, ?_, ?_⟩
  · refine ⟨-1, ?_, ?_⟩
    · rw [mem_rhoBall_iff, pathEDist_intStepGraph_eq]
      norm_num
    · rw [intBlockSetoid_rel]
      omega
  · rintro ⟨y, hy_ball, hnot⟩
    rw [mem_rhoBall_iff, pathEDist_intStepGraph_eq] at hy_ball
    have hy_le : (1 - y).natAbs ≤ 1 := by exact_mod_cast hy_ball
    apply hnot
    rw [intBlockSetoid_rel]
    omega

private def toastWitnessDelta : ℕ → ℕ
  | 0 => 8
  | t + 1 => 18 * toastWitnessDelta t + 8 * t + 8

private def toastWitnessRadius : ℕ → ℕ
  | 0 => 1
  | t + 1 => 2 * toastWitnessDelta t + t + 1

/-- Concrete witness for `IsBorelExtendedMetric.isHyperfiniteBorel_compl_eventually_rhoBoundary`
on `(ℤ, intStepGraph.pathEDist)`: centered Euclidean block partitions `F t` have empty eventual
boundaries `Z k = ∅` for every `k : ℕ`, so the toast exhaustion covers all of `ℤ` and certifies
hyperfiniteness on the full-space complement. -/
theorem isHyperfiniteBorel_compl_eventually_rhoBoundary_intStepGraph :
    ∃ (hρ : IsBorelExtendedMetric intStepGraph.pathEDist)
      (r : ℕ → ℕ) (F : ℕ → Setoid ℤ) (D Δ : ℕ → ℕ),
      (∀ t : ℕ, (F t).IsBorel) ∧
      (∀ (t : ℕ) ⦃x y : ℤ⦄, F t x y → intStepGraph.pathEDist x y ≤ (D t : ℝ≥0∞)) ∧
      D 0 ≤ Δ 0 ∧
      (∀ t : ℕ, D (t + 1) + 2 * Δ t ≤ Δ (t + 1)) ∧
      1 ≤ r 0 ∧
      (∀ t : ℕ, 2 * Δ t + t + 1 ≤ r (t + 1)) ∧
      (∀ k : ℕ,
        (⋂ t : ℕ, ⋂ _ : k ≤ t,
          {x : ℤ | ∃ y ∈ rhoBall intStepGraph.pathEDist x ((2 * r t : ℕ) : ℝ≥0∞), ¬ F t x y}) =
          ∅) ∧
      ((finiteDistSetoid hρ).comap
        (Subtype.val : ↥(Set.univ : Set ℤ) → ℤ)).IsHyperfiniteBorel := by
  let hρ := isBorelExtendedMetric_pathEDist_intStepGraph
  let r : ℕ → ℕ := toastWitnessRadius
  let Δ : ℕ → ℕ := toastWitnessDelta
  let D : ℕ → ℕ := fun t ↦ 8 * r t
  let F : ℕ → Setoid ℤ := fun t ↦
    (intBlockSetoid (8 * r t + 1)).comap (fun x : ℤ ↦ x + (4 * r t : ℕ))
  have hF_borel : ∀ t : ℕ, (F t).IsBorel := fun _ ↦
    Setoid.isBorel_iff.mpr MeasurableSet.of_discrete
  have hF_diam : ∀ (t : ℕ) ⦃x y : ℤ⦄,
      F t x y → intStepGraph.pathEDist x y ≤ (D t : ℝ≥0∞) := by
    intro t x y hxy
    let L : ℤ := ((8 * r t + 1 : ℕ) : ℤ)
    change (x + (4 * r t : ℕ)) / L = (y + (4 * r t : ℕ)) / L at hxy
    rw [pathEDist_intStepGraph_eq, Nat.cast_le]
    have hL : 0 < L := by omega
    have hx_div := Int.ediv_mul_add_emod (x + (4 * r t : ℕ)) L
    have hy_div := Int.ediv_mul_add_emod (y + (4 * r t : ℕ)) L
    rw [hxy] at hx_div
    have hdiff : x - y = (x + (4 * r t : ℕ)) % L - (y + (4 * r t : ℕ)) % L := by linarith
    have hx0 := Int.emod_nonneg (x + (4 * r t : ℕ)) hL.ne'
    have hx1 := Int.emod_lt_of_pos (x + (4 * r t : ℕ)) hL
    have hy0 := Int.emod_nonneg (y + (4 * r t : ℕ)) hL.ne'
    have hy1 := Int.emod_lt_of_pos (y + (4 * r t : ℕ)) hL
    have hL_eq : L = 8 * (r t : ℤ) + 1 := by omega
    dsimp only [D]
    omega
  have hΔ_zero : D 0 ≤ Δ 0 := by decide
  have hΔ_succ : ∀ t : ℕ, D (t + 1) + 2 * Δ t ≤ Δ (t + 1) := by
    intro t
    change 8 * (2 * toastWitnessDelta t + t + 1) + 2 * toastWitnessDelta t ≤
      18 * toastWitnessDelta t + 8 * t + 8
    omega
  have hr_zero : 1 ≤ r 0 := le_rfl
  have hr_succ : ∀ t : ℕ, 2 * Δ t + t + 1 ≤ r (t + 1) := fun _ ↦ le_rfl
  have hZ_empty : ∀ k : ℕ,
      (⋂ t : ℕ, ⋂ _ : k ≤ t,
        {x : ℤ | ∃ y ∈ rhoBall intStepGraph.pathEDist x ((2 * r t : ℕ) : ℝ≥0∞), ¬ F t x y}) =
        ∅ := by
    intro k
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    let t : ℕ := max k x.natAbs
    have hkt : k ≤ t := le_max_left k x.natAbs
    have hxt : x.natAbs ≤ r t := (le_max_right k x.natAbs).trans (self_le_r hr_zero hr_succ t)
    have hx_mem : x ∈ {z : ℤ |
        ∃ y ∈ rhoBall intStepGraph.pathEDist z ((2 * r t : ℕ) : ℝ≥0∞), ¬ F t z y} :=
      (Set.mem_iInter.mp (Set.mem_iInter.mp hx t)) hkt
    obtain ⟨y, hy_ball, hnotF⟩ := hx_mem
    rw [mem_rhoBall_iff, pathEDist_intStepGraph_eq, Nat.cast_le] at hy_ball
    have hdiv_x : (x + (4 * r t : ℕ)) / ((8 * r t + 1 : ℕ) : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have hdiv_y : (y + (4 * r t : ℕ)) / ((8 * r t + 1 : ℕ) : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    apply hnotF
    change (x + (4 * r t : ℕ)) / ((8 * r t + 1 : ℕ) : ℤ) =
      (y + (4 * r t : ℕ)) / ((8 * r t + 1 : ℕ) : ℤ)
    rw [hdiv_x, hdiv_y]
  have htoast :=
    hρ.isHyperfiniteBorel_compl_eventually_rhoBoundary
      finite_rhoBall_intStepGraph r F D Δ hF_borel hF_diam hΔ_zero hΔ_succ hr_zero hr_succ
  dsimp only at htoast
  have hcompl_univ :
      ({x : ℤ | ∃ k : ℕ, ∃ z ∈ (⋂ t : ℕ, ⋂ _ : k ≤ t,
        {w : ℤ | ∃ y ∈ rhoBall intStepGraph.pathEDist w ((2 * r t : ℕ) : ℝ≥0∞), ¬ F t w y}),
        finiteDistSetoid hρ x z}ᶜ : Set ℤ) =
        Set.univ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_univ, iff_true]
    rintro ⟨k, z, hz, _⟩
    rw [hZ_empty k] at hz
    exact hz
  rw [hcompl_univ] at htoast
  exact ⟨hρ, r, F, D, Δ, hF_borel, hF_diam, hΔ_zero, hΔ_succ, hr_zero, hr_succ, hZ_empty, htoast⟩

/-- Sharpness of local finiteness (`hfin_ball`): on Cantor space `ℕ → Bool` equipped with the zero
Borel extended metric `ρ _ _ = 0` (whose balls are infinite), taking `F t = ⊤` yields empty
eventual boundaries `Z k = ∅`, yet `(finiteDistSetoid hρ).comap Subtype.val` on the complement
`Set.univ` is not hyperfinite Borel. -/
theorem not_isHyperfiniteBorel_zeroMetric_cantor :
    ∃ (ρ : (ℕ → Bool) → (ℕ → Bool) → ℝ≥0∞) (hρ : IsBorelExtendedMetric ρ),
      ((finiteDistSetoid hρ).comap
        (Subtype.val : ↥(Set.univ : Set (ℕ → Bool)) → (ℕ → Bool))).IsHyperfiniteBorel → False := by
  let ρ : (ℕ → Bool) → (ℕ → Bool) → ℝ≥0∞ := fun _ _ ↦ 0
  have hρ : IsBorelExtendedMetric ρ := by
    rw [isBorelExtendedMetric_iff]
    refine ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp [ρ], fun rad ↦ ?_⟩
    have huniv : {p : (ℕ → Bool) × (ℕ → Bool) | ρ p.1 p.2 ≤ rad} = Set.univ := by
      ext p
      simp [ρ]
    rw [huniv]
    exact MeasurableSet.univ
  refine ⟨ρ, hρ, fun hhyp ↦ not_isHyperfiniteBorel_top_cantor ?_⟩
  refine Setoid.IsHyperfiniteBorel.of_measurableEquiv
    (MeasurableEquiv.Set.univ (ℕ → Bool)).symm ?_ hhyp
  intro x y
  change True ↔ ρ x y < ⊤
  simp [ρ]

end Witnesses

end Descriptive
