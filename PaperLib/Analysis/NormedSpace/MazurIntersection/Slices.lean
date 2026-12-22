module

public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.Normed.Module.DualitySet

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Slices, Denting and Semidenting Points, and Ball Enclosure

This module develops the primal and weak-star slice geometry of closed unit balls in real normed
spaces:

* `NormedSpace.unitSupportSet`, `NormedSpace.unitBallSlice`, and
  `NormedSpace.weakStarUnitBallSlice`: unit support sets $D(x) = \{f \in S(X^*) : f(x) = 1\}$,
  primal slices $S(B(X), f, \alpha)$, and weak-star slices $S(B(X^*), x, \alpha)$ with complete
  membership, monotonicity, boundedness, nonemptiness, and diameter-2 APIs.
* `NormedSpace.IsDentingPoint`, `NormedSpace.IsWeakStarDentingPoint`,
  `NormedSpace.IsSemidentingPoint`, `NormedSpace.IsWeakStarSemidentingPoint`: denting and
  semidenting points of the primal and dual closed unit balls.
* Dantas–Hájek–Russo slice-diameter monotonicity bounds (`NormedSpace.le_one_sub_of_diam_*`,
  `NormedSpace.diam_*_le_ratio`, `NormedSpace.diam_weakStarUnitBallSlice_le_mul_of_one_sub`).
* Bandyopadhyay–Ganesh–Gothwal slice containment lemma
  (`StrongDual.norm_sub_le_two_mul_of_unitBallSlice_subset`) and ball-enclosure theorem
  (`NormedSpace.subset_closedBall_of_weakStarUnitBallSlice_subset`).

## References

* Deepak Gothwal, *More on the (Uniform) Mazur Intersection Property*, arXiv:2404.11970 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Bornology

namespace NormedSpace

private lemma norm_smul_add_one_sub_smul_le_one {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {a b : V} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ‖t • a + (1 - t) • b‖ ≤ 1 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  calc ‖t • a + (1 - t) • b‖ ≤ ‖t • a‖ + ‖(1 - t) • b‖ := norm_add_le _ _
    _ = t * ‖a‖ + (1 - t) * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg h1t]
    _ ≤ t * 1 + (1 - t) * 1 := by gcongr
    _ = 1 := by ring

private lemma exists_norm_one_lt_of_lt_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : StrongDual ℝ V} (hf : ‖f‖ = 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ x : V, ‖x‖ = 1 ∧ α < f x := by
  obtain ⟨v, hv⟩ := (StrongDual.exists_mul_norm_lt_re_apply_iff f hα0).mpr (hf ▸ hα1)
  simp only [RCLike.re_to_real] at hv
  have hvne : v ≠ 0 := by
    rintro rfl
    simp only [norm_zero, mul_zero, map_zero] at hv
    linarith
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  · rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hvpos]
    linarith

section Slices

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of unit norming functionals `D(x) = {f ∈ S(E*) | f x = 1}` for `x : E`. -/
def unitSupportSet (x : E) : Set (StrongDual ℝ E) :=
  {f | ‖f‖ = 1 ∧ f x = 1}

/-- The primal slice `S(B(E), f, α) = {x ∈ E | ‖x‖ ≤ 1 ∧ α < f x}` determined by a
continuous linear functional `f` and threshold `α`. -/
def unitBallSlice (f : StrongDual ℝ E) (α : ℝ) : Set E :=
  {x | ‖x‖ ≤ 1 ∧ α < f x}

/-- The weak-star slice `S(B(E*), x, α) = {f ∈ E* | ‖f‖ ≤ 1 ∧ α < f x}` determined by a
vector `x` and threshold `α`. -/
def weakStarUnitBallSlice (x : E) (α : ℝ) : Set (StrongDual ℝ E) :=
  {f | ‖f‖ ≤ 1 ∧ α < f x}

variable {E}

/-- Definitional unfolding of `NormedSpace.unitSupportSet`. -/
theorem unitSupportSet_def (x : E) :
    unitSupportSet E x = {f : StrongDual ℝ E | ‖f‖ = 1 ∧ f x = 1} := by
  rfl

/-- Definitional unfolding of `NormedSpace.unitBallSlice`. -/
theorem unitBallSlice_def (f : StrongDual ℝ E) (α : ℝ) :
    unitBallSlice E f α = {x : E | ‖x‖ ≤ 1 ∧ α < f x} := by
  rfl

/-- Definitional unfolding of `NormedSpace.weakStarUnitBallSlice`. -/
theorem weakStarUnitBallSlice_def (x : E) (α : ℝ) :
    weakStarUnitBallSlice E x α = {f : StrongDual ℝ E | ‖f‖ ≤ 1 ∧ α < f x} := by
  rfl

@[simp, grind =]
theorem mem_unitSupportSet_iff {x : E} {f : StrongDual ℝ E} :
    f ∈ unitSupportSet E x ↔ ‖f‖ = 1 ∧ f x = 1 :=
  Iff.rfl

@[simp, grind =]
theorem mem_unitBallSlice_iff {f : StrongDual ℝ E} {α : ℝ} {x : E} :
    x ∈ unitBallSlice E f α ↔ ‖x‖ ≤ 1 ∧ α < f x :=
  Iff.rfl

@[simp, grind =]
theorem mem_weakStarUnitBallSlice_iff {x : E} {α : ℝ} {f : StrongDual ℝ E} :
    f ∈ weakStarUnitBallSlice E x α ↔ ‖f‖ ≤ 1 ∧ α < f x :=
  Iff.rfl

/-- When `‖x‖ = 1`, `unitSupportSet E x` agrees with `TauCeti.dualitySet ℝ x`. -/
theorem mem_unitSupportSet_iff_mem_dualitySet {x : E} (hx : ‖x‖ = 1) {f : StrongDual ℝ E} :
    f ∈ unitSupportSet E x ↔ f ∈ TauCeti.dualitySet ℝ x := by
  simp [TauCeti.mem_dualitySet_iff, hx, and_comm]

/-- A larger threshold produces a smaller primal slice. -/
theorem unitBallSlice_mono (f : StrongDual ℝ E) {α β : ℝ} (hαβ : α ≤ β) :
    unitBallSlice E f β ⊆ unitBallSlice E f α := fun _ hx ↦
  ⟨hx.1, hαβ.trans_lt hx.2⟩

/-- A larger threshold produces a smaller weak-star slice. -/
theorem weakStarUnitBallSlice_mono (x : E) {α β : ℝ} (hαβ : α ≤ β) :
    weakStarUnitBallSlice E x β ⊆ weakStarUnitBallSlice E x α := fun _ hf ↦
  ⟨hf.1, hαβ.trans_lt hf.2⟩

/-- Every primal unit-ball slice is bounded. -/
theorem isBounded_unitBallSlice (f : StrongDual ℝ E) (α : ℝ) :
    IsBounded (unitBallSlice E f α) :=
  isBounded_closedBall.subset fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.1

/-- Every primal unit-ball slice has diameter at most `2`. -/
theorem diam_unitBallSlice_le_two (f : StrongDual ℝ E) (α : ℝ) :
    diam (unitBallSlice E f α) ≤ 2 := by
  have h := diam_le_of_subset_closedBall zero_le_one (s := unitBallSlice E f α)
    (x := (0 : E)) (fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.1)
  linarith

/-- Every weak-star unit-ball slice is bounded. -/
theorem isBounded_weakStarUnitBallSlice (x : E) (α : ℝ) :
    IsBounded (weakStarUnitBallSlice E x α) :=
  isBounded_closedBall.subset fun _ hf ↦ mem_closedBall_zero_iff.mpr hf.1

/-- Every weak-star unit-ball slice has diameter at most `2`. -/
theorem diam_weakStarUnitBallSlice_le_two (x : E) (α : ℝ) :
    diam (weakStarUnitBallSlice E x α) ≤ 2 := by
  have h := diam_le_of_subset_closedBall zero_le_one (s := weakStarUnitBallSlice E x α)
    (x := (0 : StrongDual ℝ E)) (fun _ hf ↦ mem_closedBall_zero_iff.mpr hf.1)
  linarith

/-- Any functional in `unitSupportSet E x` belongs to `weakStarUnitBallSlice E x α` for every
`α < 1`. -/
theorem unitSupportSet_subset_weakStarUnitBallSlice {x : E} {α : ℝ} (hα : α < 1) :
    unitSupportSet E x ⊆ weakStarUnitBallSlice E x α := fun _ hf ↦
  ⟨hf.1.le, hf.2 ▸ hα⟩

end Slices

section NormedSlices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a unit vector `x : E`, `unitSupportSet E x` is nonempty by Hahn–Banach. -/
theorem unitSupportSet_nonempty {x : E} (hx : ‖x‖ = 1) :
    (unitSupportSet E x).Nonempty := by
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℝ x
  exact ⟨f, (mem_unitSupportSet_iff_mem_dualitySet hx).mpr hf⟩

/-- For a unit vector `x : E` and `α < 1`, `weakStarUnitBallSlice E x α` is nonempty. -/
theorem weakStarUnitBallSlice_nonempty {x : E} (hx : ‖x‖ = 1) {α : ℝ} (hα : α < 1) :
    (weakStarUnitBallSlice E x α).Nonempty :=
  (unitSupportSet_nonempty hx).mono (unitSupportSet_subset_weakStarUnitBallSlice hα)

/-- For a unit functional `f : StrongDual ℝ E` and `α < 1`, `unitBallSlice E f α` is nonempty. -/
theorem unitBallSlice_nonempty {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {α : ℝ} (hα : α < 1) :
    (unitBallSlice E f α).Nonempty := by
  by_cases hα0 : α < 0
  · exact ⟨0, by simp, by simpa using hα0⟩
  · push Not at hα0
    obtain ⟨x, hx1, hfx⟩ := exists_norm_one_lt_of_lt_one hf hα0 hα
    exact ⟨x, hx1.le, hfx⟩

end NormedSlices

/-! ### Denting and Semidenting Points -/

section Denting

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A unit vector `x : E` is a **denting point** of the closed unit ball if every `ε > 0` admits
a slice `unitBallSlice E f α` (`‖f‖ = 1`, `0 < α < 1`) containing `x` of diameter `< ε`. -/
def IsDentingPoint (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∀ ε > 0, ∃ f : StrongDual ℝ E, ∃ α : ℝ,
    ‖f‖ = 1 ∧ 0 < α ∧ α < 1 ∧ x ∈ unitBallSlice E f α ∧ diam (unitBallSlice E f α) < ε

/-- A unit functional `f : StrongDual ℝ E` is a **weak-star denting point** of the dual closed
unit ball if every `ε > 0` admits a weak-star slice `weakStarUnitBallSlice E x α` (`‖x‖ = 1`,
`0 < α < 1`) containing `f` of diameter `< ε`. -/
def IsWeakStarDentingPoint (f : StrongDual ℝ E) : Prop :=
  ‖f‖ = 1 ∧ ∀ ε > 0, ∃ x : E, ∃ α : ℝ,
    ‖x‖ = 1 ∧ 0 < α ∧ α < 1 ∧ f ∈ weakStarUnitBallSlice E x α ∧
      diam (weakStarUnitBallSlice E x α) < ε

/-- A unit vector `x : E` is a **semidenting point** of the closed unit ball if every `ε > 0`
admits a slice `unitBallSlice E f α` (`‖f‖ = 1`, `0 < α < 1`) contained in `Metric.ball x ε`. -/
def IsSemidentingPoint (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∀ ε > 0, ∃ f : StrongDual ℝ E, ∃ α : ℝ,
    ‖f‖ = 1 ∧ 0 < α ∧ α < 1 ∧ unitBallSlice E f α ⊆ ball x ε

/-- A unit functional `f : StrongDual ℝ E` is a **weak-star semidenting point** of the dual closed
unit ball if every `ε > 0` admits a weak-star slice `weakStarUnitBallSlice E x α` (`‖x‖ = 1`,
`0 < α < 1`) contained in `Metric.ball f ε`. -/
def IsWeakStarSemidentingPoint (f : StrongDual ℝ E) : Prop :=
  ‖f‖ = 1 ∧ ∀ ε > 0, ∃ x : E, ∃ α : ℝ,
    ‖x‖ = 1 ∧ 0 < α ∧ α < 1 ∧ weakStarUnitBallSlice E x α ⊆ ball f ε

/-- Definitional unfolding of `NormedSpace.IsDentingPoint`. -/
theorem isDentingPoint_def (x : E) :
    IsDentingPoint x = (‖x‖ = 1 ∧ ∀ ε > 0, ∃ f : StrongDual ℝ E, ∃ α : ℝ,
      ‖f‖ = 1 ∧ 0 < α ∧ α < 1 ∧ x ∈ unitBallSlice E f α ∧ diam (unitBallSlice E f α) < ε) := by
  rfl

/-- Definitional unfolding of `NormedSpace.IsWeakStarDentingPoint`. -/
theorem isWeakStarDentingPoint_def (f : StrongDual ℝ E) :
    IsWeakStarDentingPoint f = (‖f‖ = 1 ∧ ∀ ε > 0, ∃ x : E, ∃ α : ℝ,
      ‖x‖ = 1 ∧ 0 < α ∧ α < 1 ∧ f ∈ weakStarUnitBallSlice E x α ∧
        diam (weakStarUnitBallSlice E x α) < ε) := by
  rfl

/-- Definitional unfolding of `NormedSpace.IsSemidentingPoint`. -/
theorem isSemidentingPoint_def (x : E) :
    IsSemidentingPoint x = (‖x‖ = 1 ∧ ∀ ε > 0, ∃ f : StrongDual ℝ E, ∃ α : ℝ,
      ‖f‖ = 1 ∧ 0 < α ∧ α < 1 ∧ unitBallSlice E f α ⊆ ball x ε) := by
  rfl

/-- Definitional unfolding of `NormedSpace.IsWeakStarSemidentingPoint`. -/
theorem isWeakStarSemidentingPoint_def (f : StrongDual ℝ E) :
    IsWeakStarSemidentingPoint f = (‖f‖ = 1 ∧ ∀ ε > 0, ∃ x : E, ∃ α : ℝ,
      ‖x‖ = 1 ∧ 0 < α ∧ α < 1 ∧ weakStarUnitBallSlice E x α ⊆ ball f ε) := by
  rfl

/-- Every denting point of the unit ball is a semidenting point. -/
theorem IsDentingPoint.isSemidentingPoint {x : E} (hx : IsDentingPoint x) :
    IsSemidentingPoint x := by
  rw [isDentingPoint_def] at hx
  rw [isSemidentingPoint_def]
  refine ⟨hx.1, fun ε hε ↦ ?_⟩
  obtain ⟨f, α, hf, hα0, hα1, hxS, hdiam⟩ := hx.2 ε hε
  refine ⟨f, α, hf, hα0, hα1, fun y hy ↦ ?_⟩
  rw [mem_ball, dist_comm]
  exact (dist_le_diam_of_mem (isBounded_unitBallSlice f α) hxS hy).trans_lt hdiam

/-- Every weak-star denting point of the dual unit ball is a weak-star semidenting point. -/
theorem IsWeakStarDentingPoint.isWeakStarSemidentingPoint {f : StrongDual ℝ E}
    (hf : IsWeakStarDentingPoint f) : IsWeakStarSemidentingPoint f := by
  rw [isWeakStarDentingPoint_def] at hf
  rw [isWeakStarSemidentingPoint_def]
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  obtain ⟨x, α, hx, hα0, hα1, hfS, hdiam⟩ := hf.2 ε hε
  refine ⟨x, α, hx, hα0, hα1, fun g hg ↦ ?_⟩
  rw [mem_ball, dist_comm]
  exact (dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x α) hfS hg).trans_lt hdiam

end Denting

/-! ### Dantas–Hájek–Russo Slice Diameter Ratio Lemmas -/

section SliceDiamRatio

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a primal slice determined by `f ∈ S(E*)` (`0 ≤ α`) has diameter `< ε`, then
`1 - ε ≤ α`. -/
theorem le_one_sub_of_diam_unitBallSlice_lt {f : StrongDual ℝ E} (hf : ‖f‖ = 1)
    {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α)
    (hdiam : diam (unitBallSlice E f α) < ε) : 1 - ε ≤ α := by
  by_contra! hlt
  by_cases hε1 : 1 ≤ ε
  · linarith
  push Not at hε1
  set γ : ℝ := (α + (1 - ε)) / 2 with hγ
  have hαγ : α < γ := by dsimp only [γ]; linarith
  have hγpos : 0 < γ := hα0.trans_lt hαγ
  have hγε : γ + ε < 1 := by dsimp only [γ]; linarith
  obtain ⟨x, hx1, hfx⟩ := exists_norm_one_lt_of_lt_one hf (by positivity) hγε
  have hfx_le1 : f x ≤ 1 := by
    calc f x ≤ |f x| := le_abs_self _
      _ = ‖f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ = 1 := by rw [hf, hx1, mul_one]
  have hfx_pos : 0 < f x := by linarith
  have hxS : x ∈ unitBallSlice E f α := ⟨hx1.le, by linarith⟩
  set t : ℝ := γ / f x with ht
  have ht0 : 0 < t := div_pos hγpos hfx_pos
  have ht1 : t ≤ 1 := (div_le_one hfx_pos).mpr (by linarith)
  have htxS : t • x ∈ unitBallSlice E f α := by
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ht0.le, hx1, mul_one]
      exact ht1
    · rw [map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hfx_pos.ne']
      exact hαγ
  have hdist : ε < dist x (t • x) := by
    have hfdiff : f (x - t • x) = f x - γ := by
      rw [map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hfx_pos.ne']
    have hnorm_diff : f x - γ ≤ ‖x - t • x‖ := by
      calc f x - γ = f (x - t • x) := hfdiff.symm
        _ ≤ |f (x - t • x)| := le_abs_self _
        _ ≤ ‖f‖ * ‖x - t • x‖ := f.le_opNorm _
        _ = ‖x - t • x‖ := by rw [hf, one_mul]
    rw [dist_eq_norm]
    linarith [hfx, hnorm_diff]
  have := dist_le_diam_of_mem (isBounded_unitBallSlice f α) hxS htxS
  linarith

/-- If a weak-star slice determined by `x ∈ S(E)` (`0 ≤ α < 1`) has diameter `< ε`, then
`1 - ε ≤ α`. -/
theorem le_one_sub_of_diam_weakStarUnitBallSlice_lt {x : E} (hx : ‖x‖ = 1)
    {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hdiam : diam (weakStarUnitBallSlice E x α) < ε) : 1 - ε ≤ α := by
  by_contra! hlt
  by_cases hε1 : 1 ≤ ε
  · linarith
  push Not at hε1
  set γ : ℝ := (α + (1 - ε)) / 2 with hγ
  have hαγ : α < γ := by dsimp only [γ]; linarith
  have hγpos : 0 < γ := hα0.trans_lt hαγ
  have hγlt1 : γ < 1 := by dsimp only [γ]; linarith
  obtain ⟨h, hh⟩ := unitSupportSet_nonempty hx
  rw [mem_unitSupportSet_iff] at hh
  have hhS : h ∈ weakStarUnitBallSlice E x α := ⟨hh.1.le, by rw [hh.2]; exact hα1⟩
  have hγhS : γ • h ∈ weakStarUnitBallSlice E x α := by
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hγpos.le, hh.1, mul_one]
      exact hγlt1.le
    · rw [smul_apply, smul_eq_mul, hh.2, mul_one]
      exact hαγ
  have hdist : ε < dist h (γ • h) := by
    have hev : (h - γ • h) x = 1 - γ := by
      simp [hh.2]
    have hnorm : 1 - γ ≤ ‖h - γ • h‖ := by
      calc 1 - γ = (h - γ • h) x := hev.symm
        _ ≤ |(h - γ • h) x| := le_abs_self _
        _ ≤ ‖h - γ • h‖ * ‖x‖ := (h - γ • h).le_opNorm x
        _ = ‖h - γ • h‖ := by rw [hx, mul_one]
    rw [dist_eq_norm]
    dsimp only [γ] at hnorm ⊢
    linarith
  have := dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x α) hhS hγhS
  linarith

/-- Dantas–Hájek–Russo diameter comparison for primal slices: for `f ∈ S(E*)` and `β ≤ α < 1`,
`diam (unitBallSlice E f β) ≤ ((1 - β) / (1 - α)) * diam (unitBallSlice E f α)`. -/
theorem diam_unitBallSlice_le_ratio {f : StrongDual ℝ E} (hf : ‖f‖ = 1)
    {α β : ℝ} (hβα : β ≤ α) (hα1 : α < 1) :
    diam (unitBallSlice E f β) ≤ ((1 - β) / (1 - α)) * diam (unitBallSlice E f α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := by linarith
  refine diam_le_of_forall_dist_le
    (mul_nonneg (div_nonneg h1β.le h1α.le) diam_nonneg) fun u hu v hv ↦ ?_
  have hex : ∀ δ > 0, dist u v ≤ ((1 - β) / (1 - α)) * diam (unitBallSlice E f α) + δ := by
    intro δ hδ
    set η : ℝ := min (1 / 2) (min ((1 - α) / 2) ((1 - α) ^ 2 * δ / (6 * (1 - β) + 1))) with hη
    have hηpos : 0 < η := lt_min (by norm_num) (lt_min (half_pos h1α)
      (div_pos (mul_pos (sq_pos_of_pos h1α) hδ) (by linarith)))
    have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
    have hη_half : η ≤ (1 - α) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_lt1 : 1 - η < 1 := by linarith
    have hη_nonneg : 0 ≤ 1 - η := by linarith
    obtain ⟨z, hz1, hfz⟩ := exists_norm_one_lt_of_lt_one hf hη_nonneg hη_lt1
    have h1ηβ : 0 < 1 - η - β := by linarith
    set t : ℝ := (α - β) / (1 - η - β) with ht
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hβα) h1ηβ.le
    have ht1 : t < 1 := (div_lt_one h1ηβ).mpr (by linarith)
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hmem : ∀ w ∈ unitBallSlice E f β, t • z + (1 - t) • w ∈ unitBallSlice E f α := by
      intro w hw
      rw [mem_unitBallSlice_iff] at hw
      refine ⟨norm_smul_add_one_sub_smul_le_one ht0 ht1.le hz1.le hw.1, ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have heq : t * (1 - η) + (1 - t) * β = α := by
        dsimp only [t]
        field_simp [h1ηβ.ne']
        ring
      have hlt1 : t * (1 - η) ≤ t * f z := mul_le_mul_of_nonneg_left hfz.le ht0
      have hlt2 : (1 - t) * β < (1 - t) * f w := mul_lt_mul_of_pos_left hw.2 h1t
      linarith
    have hu'S : t • z + (1 - t) • u ∈ unitBallSlice E f α := hmem u hu
    have hv'S : t • z + (1 - t) • v ∈ unitBallSlice E f α := hmem v hv
    have hdiff : (t • z + (1 - t) • u) - (t • z + (1 - t) • v) = (1 - t) • (u - v) := by
      module
    have hdist_le : dist u v ≤ (1 - t)⁻¹ * diam (unitBallSlice E f α) := by
      have hd := dist_le_diam_of_mem (isBounded_unitBallSlice f α) hu'S hv'S
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg h1t.le] at hd
      rw [dist_eq_norm, inv_mul_eq_div, le_div_iff₀ h1t, mul_comm]
      exact hd
    have hinv_le : (1 - t)⁻¹ - (1 - β) / (1 - α) ≤ δ / 3 := by
      have h1t_eq : 1 - t = (1 - η - α) / (1 - η - β) := by
        dsimp only [t]
        field_simp [h1ηβ.ne']
        ring
      have h1ηα : 0 < 1 - η - α := by linarith
      rw [h1t_eq, inv_div]
      have hdiff_eq : (1 - η - β) / (1 - η - α) - (1 - β) / (1 - α) =
          (α - β) * η / ((1 - η - α) * (1 - α)) := by
        field_simp [h1ηα.ne', h1α.ne']
        ring
      rw [hdiff_eq]
      have hden_ge : (1 - α) ^ 2 / 2 ≤ (1 - η - α) * (1 - α) := by nlinarith
      have hnum_le : (α - β) * η ≤ (1 - β) * η :=
        mul_le_mul_of_nonneg_right (by linarith) hηpos.le
      have hη_bound : η ≤ (1 - α) ^ 2 * δ / (6 * (1 - β) + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hden_pos' : 0 < (1 - α) ^ 2 / 2 := by positivity
      calc (α - β) * η / ((1 - η - α) * (1 - α))
          ≤ (1 - β) * η / ((1 - α) ^ 2 / 2) :=
            div_le_div₀ (mul_nonneg h1β.le hηpos.le) hnum_le hden_pos' hden_ge
        _ = 2 * (1 - β) * η / (1 - α) ^ 2 := by
            have hne : 1 - α ≠ 0 := h1α.ne'
            field_simp
        _ ≤ 2 * (1 - β) * ((1 - α) ^ 2 * δ / (6 * (1 - β) + 1)) / (1 - α) ^ 2 := by
            gcongr
        _ = (2 * (1 - β) / (6 * (1 - β) + 1)) * δ := by
            field_simp [h1α.ne']
        _ ≤ (1 / 3) * δ := by
            have hcoef : 2 * (1 - β) / (6 * (1 - β) + 1) ≤ 1 / 3 := by
              rw [div_le_div_iff₀ (by linarith) zero_lt_three]
              linarith
            exact mul_le_mul_of_nonneg_right hcoef hδ.le
        _ = δ / 3 := by ring
    have hdiam2 : diam (unitBallSlice E f α) ≤ 2 := diam_unitBallSlice_le_two f α
    calc dist u v ≤ (1 - t)⁻¹ * diam (unitBallSlice E f α) := hdist_le
      _ = ((1 - β) / (1 - α)) * diam (unitBallSlice E f α) +
            ((1 - t)⁻¹ - (1 - β) / (1 - α)) * diam (unitBallSlice E f α) := by ring
      _ ≤ ((1 - β) / (1 - α)) * diam (unitBallSlice E f α) + (δ / 3) * 2 := by
            gcongr
      _ ≤ ((1 - β) / (1 - α)) * diam (unitBallSlice E f α) + δ := by linarith
  exact le_of_forall_pos_le_add hex

/-- Dantas–Hájek–Russo diameter comparison for weak-star slices: for `x ∈ S(E)` and `β ≤ α < 1`,
`diam (weakStarUnitBallSlice E x β) ≤ ((1 - β) / (1 - α)) * diam (weakStarUnitBallSlice E x α)`.
-/
theorem diam_weakStarUnitBallSlice_le_ratio {x : E} (hx : ‖x‖ = 1)
    {α β : ℝ} (hβα : β ≤ α) (hα1 : α < 1) :
    diam (weakStarUnitBallSlice E x β) ≤
      ((1 - β) / (1 - α)) * diam (weakStarUnitBallSlice E x α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨f₀, hf₀⟩ := unitSupportSet_nonempty hx
  rw [mem_unitSupportSet_iff] at hf₀
  set lam : ℝ := (α - β) / (1 - β)
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hβα) h1β.le
  have hlam1 : lam < 1 := (div_lt_one h1β).mpr (by linarith)
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hinv : (1 - lam)⁻¹ = (1 - β) / (1 - α) := by
    dsimp only [lam]
    field_simp [h1β.ne', h1α.ne']
    ring
  refine diam_le_of_forall_dist_le
    (mul_nonneg (div_nonneg h1β.le h1α.le) diam_nonneg) fun g hg h hh ↦ ?_
  rw [mem_weakStarUnitBallSlice_iff] at hg hh
  set g' : StrongDual ℝ E := lam • f₀ + (1 - lam) • g
  set h' : StrongDual ℝ E := lam • f₀ + (1 - lam) • h
  have heq : lam + (1 - lam) * β = α := by
    dsimp only [lam]
    field_simp [h1β.ne']
    ring
  have hg'S : g' ∈ weakStarUnitBallSlice E x α := by
    refine ⟨norm_smul_add_one_sub_smul_le_one hlam0 hlam1.le hf₀.1.le hg.1, ?_⟩
    simp only [g', add_apply, smul_apply, smul_eq_mul, hf₀.2, mul_one]
    have hlt := mul_lt_mul_of_pos_left hg.2 h1lam
    linarith
  have hh'S : h' ∈ weakStarUnitBallSlice E x α := by
    refine ⟨norm_smul_add_one_sub_smul_le_one hlam0 hlam1.le hf₀.1.le hh.1, ?_⟩
    simp only [h', add_apply, smul_apply, smul_eq_mul, hf₀.2, mul_one]
    have hlt := mul_lt_mul_of_pos_left hh.2 h1lam
    linarith
  have hdiff : g' - h' = (1 - lam) • (g - h) := by
    dsimp only [g', h']
    module
  have hd := dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x α) hg'S hh'S
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg h1lam.le] at hd
  rw [dist_eq_norm, ← hinv, inv_mul_eq_div, le_div_iff₀ h1lam, mul_comm]
  exact hd

/-- Widening a weak-star slice `weakStarUnitBallSlice E x α` (`‖x‖ = 1`, `α < 1`) to threshold
`1 - c * (1 - α)` (`1 ≤ c`) scales the diameter by at most `c`. -/
theorem diam_weakStarUnitBallSlice_le_mul_of_one_sub {x : E} (hx : ‖x‖ = 1)
    {α c : ℝ} (hα1 : α < 1) (hc : 1 ≤ c) :
    diam (weakStarUnitBallSlice E x (1 - c * (1 - α))) ≤
      c * diam (weakStarUnitBallSlice E x α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hle : 1 - c * (1 - α) ≤ α := by nlinarith
  have h := diam_weakStarUnitBallSlice_le_ratio hx hle hα1
  have hrat : (1 - (1 - c * (1 - α))) / (1 - α) = c := by
    field_simp [h1α.ne']
    ring
  rwa [hrat] at h

end SliceDiamRatio

end NormedSpace

/-! ### Bandyopadhyay–Ganesh–Gothwal Slice Containment and Ball Enclosure -/

namespace StrongDual

open NormedSpace

/-- **Bandyopadhyay–Ganesh–Gothwal slice containment lemma.** If `f, g ∈ S(E*)`, `0 ≤ ε`, and
the primal slice `unitBallSlice E f ε` is contained in `{x : E | 0 < g x}`, then
`‖f - g‖ ≤ 2 * ε`. -/
theorem norm_sub_le_two_mul_of_unitBallSlice_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : StrongDual ℝ E} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) {ε : ℝ}
    (hε : 0 ≤ ε) (hsub : ∀ x ∈ unitBallSlice E f ε, 0 < g x) : ‖f - g‖ ≤ 2 * ε := by
  by_cases hε1 : 1 ≤ ε
  · calc ‖f - g‖ ≤ ‖f‖ + ‖g‖ := norm_sub_le f g
      _ = 2 := by rw [hf, hg]; norm_num
      _ ≤ 2 * ε := by linarith
  push Not at hε1
  have hker : ∀ y : E, g y = 0 → |f y| ≤ ε * ‖y‖ := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hyne
    · simp
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
    rw [abs_le]
    constructor
    · by_contra! hlt
      have hz : -(‖y‖⁻¹ • y) ∈ unitBallSlice E f ε := by
        refine ⟨?_, ?_⟩
        · rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hypos.le),
            inv_mul_cancel₀ hypos.ne']
        · rw [map_neg, map_smul, smul_eq_mul, inv_mul_eq_div, lt_neg, div_lt_iff₀ hypos]
          linarith
      have hpos := hsub _ hz
      simp [hy] at hpos
    · by_contra! hlt
      have hz : ‖y‖⁻¹ • y ∈ unitBallSlice E f ε := by
        refine ⟨?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hypos.le), inv_mul_cancel₀ hypos.ne']
        · rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hypos]
          exact hlt
      have hpos := hsub _ hz
      simp [hy] at hpos
  let N : Submodule ℝ E := LinearMap.ker (g : E →ₗ[ℝ] ℝ)
  obtain ⟨f₁, hf₁, hf₁_norm⟩ := exists_extension_norm_eq N (f.comp N.subtypeL)
  have hf₁_le : ‖f₁‖ ≤ ε := hf₁_norm ▸ (f.comp N.subtypeL).opNorm_le_bound hε fun y ↦ by
    simpa [Real.norm_eq_abs] using hker y y.property
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, f x - f₁ x = c * g x := by
    have hle : ⨅ _ : Unit, LinearMap.ker (g : E →ₗ[ℝ] ℝ) ≤
        LinearMap.ker ((f - f₁ : StrongDual ℝ E) : E →ₗ[ℝ] ℝ) := by
      rw [iInf_const]
      intro y hy
      simpa [sub_eq_zero] using (hf₁ ⟨y, hy⟩).symm
    have hmem := mem_span_of_iInf_ker_le_ker hle
    rw [range_const, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, fun x ↦ by simpa using (LinearMap.congr_fun hc x).symm⟩
  obtain ⟨x₀, hx₀⟩ := unitBallSlice_nonempty hf hε1
  rw [mem_unitBallSlice_iff] at hx₀
  have hgx₀ : 0 < g x₀ := hsub x₀ hx₀
  have hc_pos : 0 < c := by
    have hf₁_x₀ : f₁ x₀ ≤ ε := by
      calc f₁ x₀ ≤ |f₁ x₀| := le_abs_self _
        _ = ‖f₁ x₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f₁‖ * ‖x₀‖ := f₁.le_opNorm x₀
        _ ≤ ε * 1 := mul_le_mul hf₁_le hx₀.1 (norm_nonneg _) hε
        _ = ε := mul_one ε
    have hprod : 0 < c * g x₀ := by
      rw [← hc]
      linarith [hx₀.2]
    exact (pos_iff_pos_of_mul_pos hprod).2 hgx₀
  have hf_sub_cg : ‖f - c • g‖ ≤ ε := by
    have heq : f - c • g = f₁ := by
      ext x
      simp only [sub_apply, smul_apply, smul_eq_mul]
      have hcx := hc x
      linarith
    rwa [heq]
  have h1c : |1 - c| ≤ ε := by
    have hrev := norm_sub_norm_le f (c • g)
    rw [hf, norm_smul, Real.norm_of_nonneg hc_pos.le, hg, mul_one] at hrev
    have hrev' := norm_sub_norm_le (c • g) f
    rw [norm_sub_rev, hf, norm_smul, Real.norm_of_nonneg hc_pos.le, hg, mul_one] at hrev'
    rw [abs_le]
    constructor <;> linarith
  calc ‖f - g‖ = ‖(f - c • g) + (c - 1) • g‖ := by congr 1; ext x; simp; ring
    _ ≤ ‖f - c • g‖ + ‖(c - 1) • g‖ := norm_add_le _ _
    _ = ‖f - c • g‖ + |c - 1| * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ε + ε * 1 := by
        rw [hg, abs_sub_comm]
        exact add_le_add hf_sub_cg (by gcongr)
    _ = 2 * ε := by ring

end StrongDual

namespace NormedSpace

section Containment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma weakStarSlice_key_gt
    {D : Set E} {x z : E} (hx : ‖x‖ = 1) {η r M : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hr : 0 < r)
    (hrz : r ≤ ‖z‖) (hzM : ‖z‖ ≤ M) (hz : z ∈ D)
    (hslice : ∀ g ∈ weakStarUnitBallSlice E x η, ∀ w ∈ D, 0 ≤ g w)
    {g : StrongDual ℝ E} (hg1 : ‖g‖ ≤ 1) (hgη : η < g x) :
    r * (1 - η) / (1 + η) ≤ (M / (1 - η)) * (1 - g x) + g z := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have h1pη : 0 < 1 + η := by linarith
  have h1gx : 0 < 1 + g x := by linarith
  have hrM : r ≤ M := hrz.trans hzM
  have hd_le_M : r * (1 - η) / (1 + η) ≤ M := by
    have hfrac : (1 - η) / (1 + η) ≤ 1 := (div_le_one h1pη).mpr (by linarith)
    calc r * (1 - η) / (1 + η) = r * ((1 - η) / (1 + η)) := by ring
      _ ≤ M * 1 := mul_le_mul hrM hfrac (by positivity) (hr.le.trans hrM)
      _ = M := mul_one M
  have hlin_le : r * (1 - η) / (1 + η) ≤
      (M / (1 - η)) * (1 - g x) + r * (g x - η) / (1 + η) := by
    have hgx_le1 : g x ≤ 1 :=
      (le_abs_self (g x)).trans ((g.le_opNorm x).trans (by rw [hx, mul_one]; exact hg1))
    have ht1 : (g x - η) / (1 - η) ≤ 1 := (div_le_one h1η).mpr (by linarith)
    have hconv : (M / (1 - η)) * (1 - g x) + r * (g x - η) / (1 + η) =
        (1 - (g x - η) / (1 - η)) * M + ((g x - η) / (1 - η)) * (r * (1 - η) / (1 + η)) := by
      field_simp [h1η.ne', h1pη.ne']
      ring
    rw [hconv]
    have h1mt : 0 ≤ 1 - (g x - η) / (1 - η) := sub_nonneg.mpr ht1
    calc r * (1 - η) / (1 + η)
        = (1 - (g x - η) / (1 - η)) * (r * (1 - η) / (1 + η)) +
            ((g x - η) / (1 - η)) * (r * (1 - η) / (1 + η)) := by ring
      _ ≤ (1 - (g x - η) / (1 - η)) * M +
            ((g x - η) / (1 - η)) * (r * (1 - η) / (1 + η)) := by gcongr
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨k, hk1, hkz⟩ := exists_dual_vector'' ℝ z
  have hkz' : k z = ‖z‖ := by simpa using hkz
  let u₀ : ℝ := min ((g x - η) / 2) (δ * (1 + η) ^ 2 / (2 * (r * (1 + g x) + 1)))
  have hu₀_pos : 0 < u₀ := lt_min (half_pos (sub_pos.mpr hgη)) (by positivity)
  have hu₀_left : u₀ ≤ (g x - η) / 2 := min_le_left _ _
  let t : ℝ := (g x - η - u₀) / (1 + g x)
  have ht_pos : 0 < t := div_pos (by linarith) h1gx
  have ht_lt1 : t < 1 := (div_lt_one h1gx).mpr (by linarith)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  let h : StrongDual ℝ E := t • (-k) + (1 - t) • g
  have hhS : h ∈ weakStarUnitBallSlice E x η := by
    refine ⟨norm_smul_add_one_sub_smul_le_one ht_pos.le ht_lt1.le (by simpa using hk1) hg1, ?_⟩
    simp only [h, add_apply, smul_apply, neg_apply, smul_eq_mul]
    have hkx : |k x| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      calc ‖k x‖ ≤ ‖k‖ * ‖x‖ := k.le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul hk1 (by rw [hx]) (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    have hkx_ge : -1 ≤ -k x := by linarith [(abs_le.mp hkx).2]
    have heq : -t + (1 - t) * g x = η + u₀ := by
      dsimp only [t]
      field_simp [h1gx.ne']
      ring
    nlinarith
  have hhz := hslice h hhS z hz
  simp only [h, add_apply, smul_apply, neg_apply, smul_eq_mul, hkz'] at hhz
  have h1t_eq : 1 - t = (1 + η + u₀) / (1 + g x) := by
    dsimp only [t]
    field_simp [h1gx.ne']
    ring
  have hgz_lb : r * (g x - η - u₀) / (1 + η + u₀) ≤ g z := by
    have hpos1 : 0 < 1 + η + u₀ := by linarith
    have htr' : t * r ≤ t * ‖z‖ := mul_le_mul_of_nonneg_left hrz ht_pos.le
    have htr : t * r ≤ (1 - t) * g z := by linarith
    rw [div_le_iff₀ hpos1]
    have h1 : t * (1 + g x) * r ≤ (1 - t) * (1 + g x) * g z := by nlinarith
    have h2 : t * (1 + g x) = g x - η - u₀ := by
      dsimp only [t]
      field_simp [h1gx.ne']
    have h3 : (1 - t) * (1 + g x) = 1 + η + u₀ := by
      rw [h1t_eq]
      field_simp [h1gx.ne']
    nlinarith
  have hgap : r * (g x - η) / (1 + η) - r * (g x - η - u₀) / (1 + η + u₀) ≤ δ := by
    have hpos1 : 0 < 1 + η + u₀ := by linarith
    have hdiff_eq : r * (g x - η) / (1 + η) - r * (g x - η - u₀) / (1 + η + u₀) =
        r * (1 + g x) * u₀ / ((1 + η) * (1 + η + u₀)) := by
      field_simp [h1pη.ne', hpos1.ne']
      ring
    rw [hdiff_eq]
    have hu₀_le : u₀ ≤ δ * (1 + η) ^ 2 / (2 * (r * (1 + g x) + 1)) := min_le_right _ _
    have hden : (1 + η) ^ 2 ≤ (1 + η) * (1 + η + u₀) := by nlinarith
    calc r * (1 + g x) * u₀ / ((1 + η) * (1 + η + u₀))
        ≤ r * (1 + g x) * u₀ / ((1 + η) ^ 2) :=
          div_le_div₀ (by positivity) le_rfl (sq_pos_of_pos h1pη) hden
      _ ≤ (r * (1 + g x) + 1) * (δ * (1 + η) ^ 2 / (2 * (r * (1 + g x) + 1))) /
            (1 + η) ^ 2 := by
          gcongr
          linarith
      _ = δ / 2 := by
          have hpos2 : 0 < r * (1 + g x) + 1 := by positivity
          field_simp [hpos2.ne', h1pη.ne']
      _ ≤ δ := by linarith
  linarith only [hlin_le, hgz_lb, hgap]

private lemma weakStarSlice_key_le
    {D : Set E} {x z : E} (hx : ‖x‖ = 1) {η r M : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hr : 0 < r)
    (hrz : r ≤ ‖z‖) (hzM : ‖z‖ ≤ M) (hz : z ∈ D)
    (hslice : ∀ g ∈ weakStarUnitBallSlice E x η, ∀ w ∈ D, 0 ≤ g w)
    {g : StrongDual ℝ E} (hg1 : ‖g‖ ≤ 1) (hgη : g x ≤ η) :
    r * (1 - η) / (1 + η) ≤ (M / (1 - η)) * (1 - g x) + g z := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have h1pη : 0 < 1 + η := by linarith
  have h1gx : 0 < 1 - g x := by linarith
  have hrM : r ≤ M := hrz.trans hzM
  have hM_nonneg : 0 ≤ M := hr.le.trans hrM
  have hd_le_M : r * (1 - η) / (1 + η) ≤ M := by
    have hfrac : (1 - η) / (1 + η) ≤ 1 := (div_le_one h1pη).mpr (by linarith)
    calc r * (1 - η) / (1 + η) = r * ((1 - η) / (1 + η)) := by ring
      _ ≤ M * 1 := mul_le_mul hrM hfrac (by positivity) hM_nonneg
      _ = M := mul_one M
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨f₀, hf₀⟩ := unitSupportSet_nonempty hx
  rw [mem_unitSupportSet_iff] at hf₀
  have hf₀z_le : f₀ z ≤ M :=
    (le_abs_self (f₀ z)).trans ((f₀.le_opNorm z).trans (by rw [hf₀.1, one_mul]; exact hzM))
  let u₀ : ℝ := min ((1 - η) / 2) (δ * (1 - η) ^ 2 / (2 * (M * (1 - g x) + 1)))
  have hu₀_pos : 0 < u₀ := lt_min (half_pos h1η) (by positivity)
  have hu₀_half : u₀ ≤ (1 - η) / 2 := min_le_left _ _
  let s : ℝ := (η - g x + u₀) / (1 - g x)
  have hs_pos : 0 < s := div_pos (by linarith) h1gx
  have hs_lt1 : s < 1 := (div_lt_one h1gx).mpr (by linarith)
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
  let h : StrongDual ℝ E := s • f₀ + (1 - s) • g
  have hhS : h ∈ weakStarUnitBallSlice E x η := by
    refine ⟨norm_smul_add_one_sub_smul_le_one hs_pos.le hs_lt1.le hf₀.1.le hg1, ?_⟩
    simp only [h, add_apply, smul_apply, smul_eq_mul, hf₀.2, mul_one]
    have heq : s + (1 - s) * g x = η + u₀ := by
      dsimp only [s]
      field_simp [h1gx.ne']
      ring
    linarith
  have hhz := hslice h hhS z hz
  simp only [h, add_apply, smul_apply, smul_eq_mul] at hhz
  have h1s_eq : 1 - s = (1 - η - u₀) / (1 - g x) := by
    dsimp only [s]
    field_simp [h1gx.ne']
    ring
  have hgz_lb : -(M * (η - g x + u₀) / (1 - η - u₀)) ≤ g z := by
    have hpos1 : 0 < 1 - η - u₀ := by linarith
    have hsfM : s * f₀ z ≤ s * M := mul_le_mul_of_nonneg_left hf₀z_le hs_pos.le
    have hle1 : 0 ≤ s * M + (1 - s) * g z := by linarith
    rw [neg_le, le_div_iff₀ hpos1]
    have h1 : (1 - s) * (1 - g x) * (-g z) ≤ s * (1 - g x) * M := by nlinarith
    have h2 : (1 - s) * (1 - g x) = 1 - η - u₀ := by
      rw [h1s_eq]
      field_simp [h1gx.ne']
    have h3 : s * (1 - g x) = η - g x + u₀ := by
      dsimp only [s]
      field_simp [h1gx.ne']
    rw [h2, h3] at h1
    linarith
  have hgap : M * (η - g x + u₀) / (1 - η - u₀) - M * (η - g x) / (1 - η) ≤ δ := by
    have hpos1 : 0 < 1 - η - u₀ := by linarith
    have hdiff_eq : M * (η - g x + u₀) / (1 - η - u₀) - M * (η - g x) / (1 - η) =
        M * (1 - g x) * u₀ / ((1 - η) * (1 - η - u₀)) := by
      field_simp [hpos1.ne', h1η.ne']
      ring
    rw [hdiff_eq]
    have hu₀_le : u₀ ≤ δ * (1 - η) ^ 2 / (2 * (M * (1 - g x) + 1)) := min_le_right _ _
    have hden : (1 - η) ^ 2 / 2 ≤ (1 - η) * (1 - η - u₀) := by nlinarith
    have hden_pos : 0 < (1 - η) ^ 2 / 2 := by positivity
    calc M * (1 - g x) * u₀ / ((1 - η) * (1 - η - u₀))
        ≤ M * (1 - g x) * u₀ / ((1 - η) ^ 2 / 2) :=
          div_le_div₀ (by positivity) le_rfl hden_pos hden
      _ ≤ (M * (1 - g x) + 1) * (δ * (1 - η) ^ 2 / (2 * (M * (1 - g x) + 1))) /
            ((1 - η) ^ 2 / 2) := by
          gcongr
          linarith
      _ = δ := by
          have hpos2 : 0 < M * (1 - g x) + 1 := by positivity
          field_simp [hpos2.ne', h1η.ne']
  have hM_eq : (M / (1 - η)) * (1 - g x) - M * (η - g x) / (1 - η) = M := by
    field_simp [h1η.ne']
    ring
  linarith only [hd_le_M, hgz_lb, hgap, hM_eq]

/-- **Bandyopadhyay–Ganesh–Gothwal ball enclosure theorem.** Let `D ⊆ E` satisfy `r ≤ ‖z‖ ≤ M`
for all `z ∈ D` (`0 < r`). If `x ∈ S(E)` and `0 ≤ η < 1` satisfy `0 ≤ g z` for every
`g ∈ weakStarUnitBallSlice E x η` and `z ∈ D`, then with `lam := M / (1 - η)` and
`d := r * (1 - η) / (1 + η)`, we have `D ⊆ closedBall (lam • x) (lam - d)`. -/
theorem subset_closedBall_of_weakStarUnitBallSlice_subset {D : Set E} {x : E} (hx : ‖x‖ = 1)
    {η r M : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hr : 0 < r)
    (hD : ∀ z ∈ D, r ≤ ‖z‖ ∧ ‖z‖ ≤ M)
    (hslice : ∀ g ∈ weakStarUnitBallSlice E x η, ∀ z ∈ D, 0 ≤ g z) :
    D ⊆ closedBall ((M / (1 - η)) • x) (M / (1 - η) - r * (1 - η) / (1 + η)) := by
  intro z hz
  obtain ⟨hrz, hzM⟩ := hD z hz
  obtain ⟨g, hg1, hgx_norm⟩ := exists_dual_vector'' ℝ ((M / (1 - η)) • x - z)
  have hgx_norm' : g ((M / (1 - η)) • x - z) = ‖(M / (1 - η)) • x - z‖ := by simpa using hgx_norm
  have hkey : r * (1 - η) / (1 + η) ≤ (M / (1 - η)) * (1 - g x) + g z := by
    by_cases hgη : η < g x
    · exact weakStarSlice_key_gt hx hη0 hη1 hr hrz hzM hz hslice hg1 hgη
    · exact weakStarSlice_key_le hx hη0 hη1 hr hrz hzM hz hslice hg1 (not_lt.mp hgη)
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev, ← hgx_norm', map_sub, map_smul, smul_eq_mul]
  linarith only [hkey]

end Containment

end NormedSpace
