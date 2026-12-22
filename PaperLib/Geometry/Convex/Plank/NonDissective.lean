module

public import PaperLib.Geometry.Convex.Plank.Basic
public import PaperLib.Geometry.Sphere.CapVolume
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Non-Dissective Plank Coverings, Groemer's Bound, and the Makai–Pach Conjecture

Reusable theory of translative and non-dissective coverings by Euclidean planks in general real
inner product spaces and `EuclideanSpace ℝ (Fin d)`:

- **Translative plank coverings and the Makai–Pach conjecture (1983)**:
  `Convex.Plank.PermitsTranslativeCovering`, its monotonicity and Tarski total-width lower bound on
  the closed unit ball
  (`Convex.Plank.two_mul_le_totalWidth_of_permitsTranslativeCovering_closedBall`),
  and the canonical open conjecture definitions `Convex.MakaiPachPlankConjectureAt` and
  `Convex.MakaiPachPlankConjecture`, together with unconditional proofs in dimensions $d = 0$ and
  $d = 1$ (`Convex.makaiPachPlankConjectureAt_zero`, `Convex.makaiPachPlankConjectureAt_one`).
- **Non-dissective plank coverings and convex cut preservation**:
  `Convex.Plank.IsNonDissectiveCovering`, `Convex.Plank.PermitsNonDissectiveCovering`, and the
  dichotomy `Convex.Plank.diff_closedSet_eq_lt_or_gt_of_isPreconnected` showing that removing a
  plank from a convex set without disconnecting it leaves a convex open half-space intersection
  (`Convex.Plank.convex_diff_closedSet_of_isPreconnected`).
- **Outer parallel bodies and supporting plank steps**:
  `Convex.Plank.closedBall_subset_cthickening_of_isMaxOn`,
  `Convex.Plank.exists_mem_closure_closedBall_subset_cthickening_of_mem_frontier`,
  `Convex.Plank.cthickening_diff_supporting_plank_subset`, and the volume lower bound
  `Convex.Plank.volume_real_closedBall_le_cthickening_of_nonempty` for nonempty bounded sets in
  `EuclideanSpace ℝ (Fin d)`.
- **Non-dissective covering number and Groemer's theorem (1981)**:
  `Convex.Plank.nonDissectiveCoverNum`, Groemer's greedy supporting-plank upper bound
  `Convex.Plank.groemer_exists_nonDissectiveCovering` and
  `Convex.Plank.nonDissectiveCoverNum_le_groemer`
  via spherical cap asymptotics (`Metric.volume_real_unitBallCap_eq`, `Metric.capVolume_asymp`),
  and Tarski's linear lower bound `Convex.Plank.two_div_le_nonDissectiveCoverNum`.
- **Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  width-$2$ non-dissective covering and sub-$2$ impossibility for `Convex.Plank.unitHorizPlank2`,
  `2 ≤ Convex.Plank.nonDissectiveCoverNum 2 1`, a $2$-plank non-dissective covering of the unit
  disk, and a central plank dissection witness.

All results in this module are proved unconditionally from standard Lean axioms.

## Main declarations

- `Convex.Plank.PermitsTranslativeCovering`, `Convex.Plank.permitsTranslativeCovering_def`,
  `Convex.Plank.permitsTranslativeCovering_iff`, `Convex.Plank.PermitsTranslativeCovering.mono`,
  `Convex.Plank.two_mul_le_totalWidth_of_permitsTranslativeCovering_closedBall`.
- `Convex.MakaiPachPlankConjectureAt`, `Convex.makaiPachPlankConjectureAt_def`,
  `Convex.makaiPachPlankConjectureAt_iff`, `Convex.MakaiPachPlankConjecture`,
  `Convex.makaiPachPlankConjecture_def`, `Convex.makaiPachPlankConjecture_iff`,
  `Convex.makaiPachPlankConjectureAt_zero`, `Convex.makaiPachPlankConjectureAt_one`.
- `Convex.Plank.IsNonDissectiveCovering`, `Convex.Plank.isNonDissectiveCovering_def`,
  `Convex.Plank.isNonDissectiveCovering_iff`,
  `Convex.Plank.IsNonDissectiveCovering.permitsTranslativeCovering`.
- `Convex.Plank.PermitsNonDissectiveCovering`, `Convex.Plank.permitsNonDissectiveCovering_def`,
  `Convex.Plank.permitsNonDissectiveCovering_iff`,
  `Convex.Plank.PermitsNonDissectiveCovering.permitsTranslativeCovering`.
- `Convex.Plank.diff_closedSet_eq_lt_or_gt_of_isPreconnected`,
  `Convex.Plank.convex_diff_closedSet_of_isPreconnected`.
- `Convex.Plank.closedBall_subset_cthickening_of_mem_closure`,
  `Convex.Plank.closedBall_subset_cthickening_of_isMaxOn`,
  `Convex.Plank.exists_mem_closure_closedBall_subset_cthickening_of_mem_frontier`,
  `Convex.Plank.diff_supporting_plank_eq`,
  `Convex.Plank.cthickening_diff_supporting_plank_subset`,
  `Convex.Plank.ofReal_unitBallVolume_le_volume_cthickening_of_nonempty`,
  `Convex.Plank.volume_real_closedBall_le_cthickening_of_nonempty`,
  `Convex.Plank.eq_empty_of_volume_real_cthickening_lt_unitBallVolume`.
- `Convex.Plank.nonDissectiveCoverNum`, `Convex.Plank.nonDissectiveCoverNum_def`,
  `Convex.Plank.groemer_exists_nonDissectiveCovering`, `Convex.Plank.nonDissectiveCoverNum_mem`,
  `Convex.Plank.two_div_le_nonDissectiveCoverNum`, `Convex.Plank.nonDissectiveCoverNum_le_groemer`.
- `Convex.Plank.permitsNonDissectiveCovering_scaleWidth_two_unitHorizPlank2`,
  `Convex.Plank.not_permitsTranslativeCovering_scaleWidth_unitHorizPlank2_of_lt_two`,
  `Convex.Plank.not_permitsNonDissectiveCovering_scaleWidth_unitHorizPlank2_of_lt_two`,
  `Convex.Plank.two_le_nonDissectiveCoverNum_two_one`,
  `Convex.Plank.permitsNonDissectiveCovering_two_unitHorizPlank2`,
  `Convex.Plank.not_isPreconnected_closedBall_diff_central_unitHorizPlank2`.

## References

* Andrey Kupavskii, János Pach, *Non-dissective coverings by planks*, arXiv:2511.20047 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Translative plank coverings and the Makai–Pach conjecture -/

namespace Plank

section Translative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A family `P : ι → Plank E` permits a translative covering of `S : Set E` if there exist
translation vectors `c : ι → E` such that the closed translates `(P i).translate (c i)` cover
`S`. -/
def PermitsTranslativeCovering {ι : Type*} (P : ι → Plank E) (S : Set E) : Prop :=
  ∃ c : ι → E, S ⊆ ⋃ i : ι, ((P i).translate (c i)).closedSet

/-- Definitional unfolding of `Convex.Plank.PermitsTranslativeCovering`. -/
theorem permitsTranslativeCovering_def {ι : Type*} (P : ι → Plank E) (S : Set E) :
    PermitsTranslativeCovering P S =
      (∃ c : ι → E, S ⊆ ⋃ i : ι, ((P i).translate (c i)).closedSet) := by rfl

/-- Characterization of `Convex.Plank.PermitsTranslativeCovering`. -/
@[simp, grind =]
theorem permitsTranslativeCovering_iff {ι : Type*} (P : ι → Plank E) (S : Set E) :
    PermitsTranslativeCovering P S ↔
      ∃ c : ι → E, S ⊆ ⋃ i : ι, ((P i).translate (c i)).closedSet :=
  Iff.rfl

/-- Monotonicity of `Convex.Plank.PermitsTranslativeCovering` in the covered set. -/
theorem PermitsTranslativeCovering.mono {ι : Type*} {P : ι → Plank E} {S₁ S₂ : Set E}
    (h : PermitsTranslativeCovering P S₂) (hS : S₁ ⊆ S₂) :
    PermitsTranslativeCovering P S₁ := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, hS.trans hc⟩

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (g : β → ℝ) (hg : ∀ x ∈ s, 0 ≤ g (f x)) :
    ∑ y ∈ s.image f, g y ≤ ∑ x ∈ s, g (f x) := by
  classical
  have hfib : ∑ y ∈ s.image f, ∑ x ∈ s with f x = y, g (f x) = ∑ x ∈ s, g (f x) :=
    Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem f hx) _
  rw [← hfib]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨x₀, hx₀, rfl⟩
  have hx₀_mem : x₀ ∈ {x ∈ s | f x = f x₀} := Finset.mem_filter.mpr ⟨hx₀, rfl⟩
  calc g (f x₀)
      ≤ ∑ x ∈ {x ∈ s | f x = f x₀}, g (f x₀) :=
        Finset.single_le_sum (fun _ _ ↦ hg x₀ hx₀) hx₀_mem
    _ = ∑ x ∈ {x ∈ s | f x = f x₀}, g (f x) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

/-- Tarski's lower bound for translative plank coverings of the unit ball: any finite family of
planks permitting a translative covering of `Metric.closedBall (0 : E) 1` has total width at least
`2`. -/
theorem two_mul_le_totalWidth_of_permitsTranslativeCovering_closedBall
    {ι : Type*} [Fintype ι] {P : ι → Plank E}
    (hP : PermitsTranslativeCovering P (Metric.closedBall (0 : E) 1)) :
    2 ≤ ∑ i : ι, (P i).width := by
  classical
  rcases hP with ⟨c, hc⟩
  let Q : ι → Plank E := fun i ↦ (P i).translate (c i)
  let C : Finset (Plank E) := Finset.univ.image Q
  have hC : ClosedCovers C (Metric.closedBall (0 : E) 1) := by
    rw [closedCovers_iff]
    intro x hx
    rcases Set.mem_iUnion.mp (hc hx) with ⟨i, hi⟩
    exact ⟨Q i, Finset.mem_image_of_mem Q (Finset.mem_univ i), hi⟩
  have htarski : 2 ≤ totalWidth C := by
    simpa only [mul_one] using two_mul_le_totalWidth_of_closedCovers_closedBall hC
  have hle : totalWidth C ≤ ∑ i : ι, (P i).width := by
    rw [totalWidth_def]
    calc ∑ R ∈ C, R.width
        ≤ ∑ i : ι, (Q i).width :=
          sum_image_le_of_nonneg Finset.univ Q Plank.width fun i _ ↦ (Q i).width_nonneg
      _ = ∑ i : ι, (P i).width := by simp [Q]
  exact htarski.trans hle

end Translative

end Plank

section Conjecture

/-- Dimension-`d` instance of the Makai–Pach (1983) inverse plank conjecture: there exists `C > 0`
such that any `n ≥ C / ε` planks of equal width `ε > 0` in `EuclideanSpace ℝ (Fin d)` admit a
translative covering of the closed unit ball `Metric.closedBall 0 1`. -/
def MakaiPachPlankConjectureAt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → C * ε⁻¹ ≤ (n : ℝ) →
    ∀ P : Fin n → Plank (EuclideanSpace ℝ (Fin d)), (∀ i, (P i).width = ε) →
      Plank.PermitsTranslativeCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Definitional unfolding of `Convex.MakaiPachPlankConjectureAt`. -/
theorem makaiPachPlankConjectureAt_def (d : ℕ) :
    MakaiPachPlankConjectureAt d =
      (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → C * ε⁻¹ ≤ (n : ℝ) →
        ∀ P : Fin n → Plank (EuclideanSpace ℝ (Fin d)), (∀ i, (P i).width = ε) →
          Plank.PermitsTranslativeCovering P
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by rfl

/-- Equivalent propositional form of `Convex.MakaiPachPlankConjectureAt`. -/
theorem makaiPachPlankConjectureAt_iff (d : ℕ) :
    MakaiPachPlankConjectureAt d ↔
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → C * ε⁻¹ ≤ (n : ℝ) →
        ∀ P : Fin n → Plank (EuclideanSpace ℝ (Fin d)), (∀ i, (P i).width = ε) →
          Plank.PermitsTranslativeCovering P
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  Iff.rfl

/-- The Makai–Pach (1983) inverse plank conjecture: `Convex.MakaiPachPlankConjectureAt d` holds in
every dimension `d ≥ 3`. -/
def MakaiPachPlankConjecture : Prop :=
  ∀ d : ℕ, 3 ≤ d → MakaiPachPlankConjectureAt d

/-- Definitional unfolding of `Convex.MakaiPachPlankConjecture`. -/
theorem makaiPachPlankConjecture_def :
    MakaiPachPlankConjecture = ∀ d : ℕ, 3 ≤ d → MakaiPachPlankConjectureAt d := by rfl

/-- Equivalent propositional form of `Convex.MakaiPachPlankConjecture`. -/
theorem makaiPachPlankConjecture_iff :
    MakaiPachPlankConjecture ↔ ∀ d : ℕ, 3 ≤ d → MakaiPachPlankConjectureAt d :=
  Iff.rfl

/-- Unconditional `d = 0` case of the Makai–Pach plank conjecture (no planks exist in
`EuclideanSpace ℝ (Fin 0)`). -/
theorem makaiPachPlankConjectureAt_zero : MakaiPachPlankConjectureAt 0 := by
  refine ⟨1, one_pos, fun _ _ n hn _ P _ ↦ ?_⟩
  exact absurd (Subsingleton.elim (P ⟨0, hn⟩).crossNormal 0) (P ⟨0, hn⟩).crossNormal_ne_zero

private lemma euclideanFinOne_unit_eq (u : EuclideanSpace ℝ (Fin 1)) (hu : ‖u‖ = 1) :
    u = EuclideanSpace.single 0 1 ∨ u = -EuclideanSpace.single 0 1 := by
  have hu_sq : (u 0) ^ 2 = 1 := by
    have hnorm := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Finset.sum_singleton] at hnorm
    simpa using hnorm
  rcases sq_eq_one_iff.mp hu_sq with h1 | h1
  · left; ext i; fin_cases i; simp [h1]
  · right; ext i; fin_cases i; simp [h1]

/-- Unconditional `d = 1` case of the Makai–Pach plank conjecture with optimal constant `C = 2`. -/
theorem makaiPachPlankConjectureAt_one : MakaiPachPlankConjectureAt 1 := by
  refine ⟨2, two_pos, fun ε hε n hn hne P hwidth ↦ ?_⟩
  classical
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let mid : Fin n → ℝ := fun i ↦ -1 + (i : ℝ) * ε + ε / 2
  let target : Fin n → ℝ := fun i ↦
    if (P i).unitNormal = e₀ then mid i else -mid i
  let c : Fin n → EuclideanSpace ℝ (Fin 1) := fun i ↦
    (target i - (P i).shift) • (P i).unitNormal
  refine ⟨c, fun x hx ↦ ?_⟩
  have hxnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hx0_abs : |x 0| ≤ 1 := by
    have hle : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    simpa [Real.norm_eq_abs] using hle.trans hxnorm
  have hx0_mem : x 0 ∈ Icc (-1 : ℝ) 1 := abs_le.mp hx0_abs
  let k : ℕ := min (Nat.floor ((x 0 + 1) / ε)) (n - 1)
  have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn one_pos)
  let idx : Fin n := ⟨k, hk_lt⟩
  have hne_mul : 2 ≤ (n : ℝ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right hne hε.le
    rwa [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] at hmul
  have hk_lo : -1 + (idx : ℝ) * ε ≤ x 0 := by
    by_cases hle : Nat.floor ((x 0 + 1) / ε) ≤ n - 1
    · have hk_eq : (idx : ℝ) = (Nat.floor ((x 0 + 1) / ε) : ℝ) := by
        simp [idx, k, min_eq_left hle]
      rw [hk_eq]
      have hfl : (Nat.floor ((x 0 + 1) / ε) : ℝ) ≤ (x 0 + 1) / ε :=
        Nat.floor_le (div_nonneg (by linarith [hx0_mem.1]) hε.le)
      have hmul := (le_div_iff₀ hε).mp hfl
      linarith
    · have hge : n ≤ Nat.floor ((x 0 + 1) / ε) := by omega
      have hfl : (n : ℝ) ≤ (x 0 + 1) / ε :=
        (Nat.le_floor_iff (div_nonneg (by linarith [hx0_mem.1]) hε.le)).mp hge
      have hmul : (n : ℝ) * ε ≤ x 0 + 1 := (le_div_iff₀ hε).mp hfl
      have hk_eq : (idx : ℝ) = (n : ℝ) - 1 := by
        have hk_nat : k = n - 1 := min_eq_right (by omega)
        change ((k : ℕ) : ℝ) = (n : ℝ) - 1
        rw [hk_nat, Nat.cast_sub hn, Nat.cast_one]
      rw [hk_eq]
      linarith
  have hk_hi : x 0 ≤ -1 + (idx : ℝ) * ε + ε := by
    by_cases hle : Nat.floor ((x 0 + 1) / ε) ≤ n - 1
    · have hk_eq : (idx : ℝ) = (Nat.floor ((x 0 + 1) / ε) : ℝ) := by
        simp [idx, k, min_eq_left hle]
      rw [hk_eq]
      have hfl := Nat.lt_floor_add_one ((x 0 + 1) / ε)
      have hmul := (div_lt_iff₀ hε).mp hfl
      linarith
    · have hk_eq : (idx : ℝ) = (n : ℝ) - 1 := by
        have hk_nat : k = n - 1 := min_eq_right (by omega)
        change ((k : ℕ) : ℝ) = (n : ℝ) - 1
        rw [hk_nat, Nat.cast_sub hn, Nat.cast_one]
      rw [hk_eq]
      linarith [hx0_mem.2]
  refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
  rw [Plank.mem_closedSet_iff, Plank.unitNormal_translate, Plank.shift_translate,
    Plank.width_translate, hwidth idx]
  have hinner_c : ⟪c idx, (P idx).unitNormal⟫ = target idx - (P idx).shift := by
    simp [c, inner_smul_left, (P idx).norm_unitNormal]
  rw [hinner_c, add_sub_cancel]
  have hsub : |x 0 - mid idx| ≤ ε / 2 :=
    abs_le.mpr ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  rcases euclideanFinOne_unit_eq (P idx).unitNormal (P idx).norm_unitNormal with hu | hu
  · have htarg : target idx = mid idx := by simp [target, e₀, hu]
    have hx_inner : ⟪x, (P idx).unitNormal⟫ = x 0 := by
      rw [hu]; simp [EuclideanSpace.inner_single_right]
    rwa [htarg, hx_inner]
  · have hne0 : (P idx).unitNormal ≠ e₀ := by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hu.symm.trans h)
      simp [e₀] at this
      norm_num at this
    have htarg : target idx = -mid idx := by simp [target, hne0]
    have hx_inner : ⟪x, (P idx).unitNormal⟫ = -x 0 := by
      rw [hu, inner_neg_right]; simp [EuclideanSpace.inner_single_right]
    rw [htarg, hx_inner, show -x 0 - -mid idx = -(x 0 - mid idx) by ring, abs_neg]
    exact hsub

end Conjecture

/-! ### 2. Non-dissective plank coverings and convex cut preservation -/

namespace Plank

section NonDissective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A translation vector family `c : Fin f → E` gives a non-dissective covering of `S : Set E`
by planks `P : Fin f → Plank E` if the translated closed planks cover `S` and there exists an
ordering `σ : Equiv.Perm (Fin f)` such that every prefix remainder
`S \ ⋃ i : {k : Fin f // k ≤ j}, ((P (σ i)).translate (c (σ i))).closedSet` is preconnected. -/
def IsNonDissectiveCovering {f : ℕ} (P : Fin f → Plank E) (c : Fin f → E) (S : Set E) : Prop :=
  ∃ σ : Equiv.Perm (Fin f),
    (∀ j : Fin f,
      IsPreconnected
        (S \ ⋃ i : {k : Fin f // k ≤ j}, ((P (σ i)).translate (c (σ i))).closedSet)) ∧
    S ⊆ ⋃ i : Fin f, ((P i).translate (c i)).closedSet

/-- Definitional unfolding of `Convex.Plank.IsNonDissectiveCovering`. -/
theorem isNonDissectiveCovering_def {f : ℕ} (P : Fin f → Plank E) (c : Fin f → E) (S : Set E) :
    IsNonDissectiveCovering P c S =
      (∃ σ : Equiv.Perm (Fin f),
        (∀ j : Fin f,
          IsPreconnected
            (S \ ⋃ i : {k : Fin f // k ≤ j}, ((P (σ i)).translate (c (σ i))).closedSet)) ∧
        S ⊆ ⋃ i : Fin f, ((P i).translate (c i)).closedSet) := by rfl

/-- Characterization of `Convex.Plank.IsNonDissectiveCovering`. -/
@[simp, grind =]
theorem isNonDissectiveCovering_iff {f : ℕ} (P : Fin f → Plank E) (c : Fin f → E) (S : Set E) :
    IsNonDissectiveCovering P c S ↔
      ∃ σ : Equiv.Perm (Fin f),
        (∀ j : Fin f,
          IsPreconnected
            (S \ ⋃ i : {k : Fin f // k ≤ j}, ((P (σ i)).translate (c (σ i))).closedSet)) ∧
        S ⊆ ⋃ i : Fin f, ((P i).translate (c i)).closedSet :=
  Iff.rfl

/-- Every non-dissective covering of `S` by `P` at translation `c` witnesses a translative covering
of `S` by `P`. -/
theorem IsNonDissectiveCovering.permitsTranslativeCovering {f : ℕ} {P : Fin f → Plank E}
    {c : Fin f → E} {S : Set E} (h : IsNonDissectiveCovering P c S) :
    PermitsTranslativeCovering P S := by
  rcases h with ⟨_, _, hcov⟩
  exact ⟨c, hcov⟩

/-- A finite indexed family `P : Fin f → Plank E` permits a non-dissective covering of `S : Set E`
if there exists `c : Fin f → E` forming a non-dissective covering of `S`. -/
def PermitsNonDissectiveCovering {f : ℕ} (P : Fin f → Plank E) (S : Set E) : Prop :=
  ∃ c : Fin f → E, IsNonDissectiveCovering P c S

/-- Definitional unfolding of `Convex.Plank.PermitsNonDissectiveCovering`. -/
theorem permitsNonDissectiveCovering_def {f : ℕ} (P : Fin f → Plank E) (S : Set E) :
    PermitsNonDissectiveCovering P S =
      (∃ c : Fin f → E, IsNonDissectiveCovering P c S) := by rfl

/-- Characterization of `Convex.Plank.PermitsNonDissectiveCovering`. -/
theorem permitsNonDissectiveCovering_iff {f : ℕ} (P : Fin f → Plank E) (S : Set E) :
    PermitsNonDissectiveCovering P S ↔ ∃ c : Fin f → E, IsNonDissectiveCovering P c S :=
  Iff.rfl

/-- Every family permitting a non-dissective covering of `S` also permits a translative covering
of `S`. -/
theorem PermitsNonDissectiveCovering.permitsTranslativeCovering {f : ℕ} {P : Fin f → Plank E}
    {S : Set E} (h : PermitsNonDissectiveCovering P S) :
    PermitsTranslativeCovering P S := by
  rcases h with ⟨c, hc⟩
  exact hc.permitsTranslativeCovering

/-- If removing a closed plank `P.closedSet` from `K` leaves a preconnected set, then the
remainder lies entirely in one of the two open half-spaces bounded by `P`. -/
theorem diff_closedSet_eq_lt_or_gt_of_isPreconnected {K : Set E} (P : Plank E)
    (hconn : IsPreconnected (K \ P.closedSet)) :
    K \ P.closedSet = {x ∈ K | ⟪x, P.unitNormal⟫ < P.shift - P.width / 2} ∨
      K \ P.closedSet = {x ∈ K | P.shift + P.width / 2 < ⟪x, P.unitNormal⟫} := by
  let U : Set E := {x | ⟪x, P.unitNormal⟫ < P.shift - P.width / 2}
  let V : Set E := {x | P.shift + P.width / 2 < ⟪x, P.unitNormal⟫}
  have hcont : Continuous (fun x : E ↦ ⟪x, P.unitNormal⟫) := continuous_id.inner continuous_const
  have hU : IsOpen U := isOpen_lt hcont continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const hcont
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    change ⟪x, P.unitNormal⟫ < P.shift - P.width / 2 at hxU
    change P.shift + P.width / 2 < ⟪x, P.unitNormal⟫ at hxV
    linarith [P.width_pos]
  have hsub : K \ P.closedSet ⊆ U ∪ V := by
    intro x hx
    rw [Set.mem_sdiff, mem_closedSet_iff, not_le, lt_abs] at hx
    rcases hx.2 with hgt | hlt
    · right; change P.shift + P.width / 2 < ⟪x, P.unitNormal⟫; linarith
    · left; change ⟪x, P.unitNormal⟫ < P.shift - P.width / 2; linarith
  rcases hconn.subset_or_subset hU hV hdisj hsub with hLU | hRV
  · left
    ext x
    refine ⟨fun hx ↦ ⟨hx.1, hLU hx⟩, fun ⟨hxK, hxU⟩ ↦ ⟨hxK, ?_⟩⟩
    rw [mem_closedSet_iff, not_le]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · right
    ext x
    refine ⟨fun hx ↦ ⟨hx.1, hRV hx⟩, fun ⟨hxK, hxV⟩ ↦ ⟨hxK, ?_⟩⟩
    rw [mem_closedSet_iff, not_le]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- Removing a closed plank from a convex set without disconnecting it preserves convexity. -/
theorem convex_diff_closedSet_of_isPreconnected {K : Set E} (hK : Convex ℝ K) (P : Plank E)
    (hconn : IsPreconnected (K \ P.closedSet)) :
    Convex ℝ (K \ P.closedSet) := by
  rcases diff_closedSet_eq_lt_or_gt_of_isPreconnected P hconn with heq | heq <;> rw [heq]
  · change Convex ℝ (K ∩ {x : E | ⟪x, P.unitNormal⟫ < P.shift - P.width / 2})
    refine hK.inter ?_
    intro x hx y hy a b ha hb hab
    change ⟪x, P.unitNormal⟫ < P.shift - P.width / 2 at hx
    change ⟪y, P.unitNormal⟫ < P.shift - P.width / 2 at hy
    change ⟪a • x + b • y, P.unitNormal⟫ < P.shift - P.width / 2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 := mul_lt_mul_of_pos_left hx ha_pos
      have h2 := mul_le_mul_of_nonneg_left hy.le hb
      linarith [show a * (P.shift - P.width / 2) + b * (P.shift - P.width / 2) =
        P.shift - P.width / 2 by linear_combination (P.shift - P.width / 2) * hab]
  · change Convex ℝ (K ∩ {x : E | P.shift + P.width / 2 < ⟪x, P.unitNormal⟫})
    refine hK.inter ?_
    intro x hx y hy a b ha hb hab
    change P.shift + P.width / 2 < ⟪x, P.unitNormal⟫ at hx
    change P.shift + P.width / 2 < ⟪y, P.unitNormal⟫ at hy
    change P.shift + P.width / 2 < ⟪a • x + b • y, P.unitNormal⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 := mul_lt_mul_of_pos_left hx ha_pos
      have h2 := mul_le_mul_of_nonneg_left hy.le hb
      linarith [show a * (P.shift + P.width / 2) + b * (P.shift + P.width / 2) =
        P.shift + P.width / 2 by linear_combination (P.shift + P.width / 2) * hab]

end NonDissective

/-! ### 3. Outer parallel bodies and supporting plank steps -/

section OuterParallel

/-- Any closed ball centered at a point `w ∈ closure K` of radius `r` lies inside
`Metric.cthickening r K`. -/
theorem closedBall_subset_cthickening_of_mem_closure {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {w : E} (hw : w ∈ closure K) (r : ℝ) :
    Metric.closedBall w r ⊆ Metric.cthickening r K := by
  refine (Metric.closedBall_subset_cthickening_singleton w r).trans ?_
  exact (Metric.cthickening_subset_of_subset r (Set.singleton_subset_iff.mpr hw)).trans_eq
    Metric.cthickening_closure

/-- If `x ∈ closure K` maximizes `y ↦ ⟪y, u⟫` on `closure K` for a unit vector `u`, then
`Metric.closedBall x 1 ⊆ Metric.cthickening 1 K`, the outer point `x + u` lies on
`frontier (Metric.cthickening 1 K)`, and `x + u` maximizes `y ↦ ⟪y, u⟫` on
`Metric.cthickening 1 K`. -/
theorem closedBall_subset_cthickening_of_isMaxOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {u x : E} (hu : ‖u‖ = 1) (hx : x ∈ closure K)
    (hmax : IsMaxOn (fun y : E ↦ ⟪y, u⟫) (closure K) x) :
    Metric.closedBall x 1 ⊆ Metric.cthickening 1 K ∧
      x + u ∈ frontier (Metric.cthickening 1 K) ∧
      IsMaxOn (fun y : E ↦ ⟪y, u⟫) (Metric.cthickening 1 K) (x + u) := by
  have hsub : Metric.closedBall x 1 ⊆ Metric.cthickening 1 K :=
    closedBall_subset_cthickening_of_mem_closure hx 1
  have hxu_mem : x + u ∈ Metric.cthickening 1 K := hsub <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu]
  have hmax_cthick : IsMaxOn (fun y : E ↦ ⟪y, u⟫) (Metric.cthickening 1 K) (x + u) := by
    intro y hy
    change ⟪y, u⟫ ≤ ⟪x + u, u⟫
    have hy' : y ∈ Metric.cthickening 1 (closure K) := by rwa [Metric.cthickening_closure]
    rw [Metric.mem_cthickening_iff] at hy'
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hlt : Metric.infEDist y (closure K) < ENNReal.ofReal (1 + δ) :=
      hy'.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
    obtain ⟨z, hz, hyz⟩ := Metric.infEDist_lt_iff.mp hlt
    have hdist : dist y z < 1 + δ := by
      rw [edist_dist] at hyz
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hyz
    have hcs : ⟪y - z, u⟫ ≤ ‖y - z‖ * ‖u‖ := real_inner_le_norm _ _
    have hzx : ⟪z, u⟫ ≤ ⟪x, u⟫ := hmax hz
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [inner_sub_left, hu, mul_one, ← dist_eq_norm] at hcs
    rw [inner_add_left, huu]
    linarith
  have hfront : x + u ∈ frontier (Metric.cthickening 1 K) := by
    refine ⟨subset_closure hxu_mem, ?_⟩
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    rcases hint with ⟨ε, hε, hball⟩
    have hpert : x + u + (ε / 2) • u ∈ Metric.cthickening 1 K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu, mul_one]
      linarith
    have hle : ⟪x + u + (ε / 2) • u, u⟫ ≤ ⟪x + u, u⟫ := hmax_cthick hpert
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one] at hle
    linarith
  exact ⟨hsub, hfront, hmax_cthick⟩

/-- In a proper normed space, every point `s` on the frontier of `Metric.cthickening 1 K` belongs
to a unit closed ball centered at some `w ∈ closure K` and contained in `Metric.cthickening 1 K`. -/
theorem exists_mem_closure_closedBall_subset_cthickening_of_mem_frontier {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] {K : Set E} (hKne : K.Nonempty) {s : E}
    (hs : s ∈ frontier (Metric.cthickening 1 K)) :
    ∃ w ∈ closure K, s ∈ Metric.closedBall w 1 ∧
      Metric.closedBall w 1 ⊆ Metric.cthickening 1 K := by
  have hs_mem : s ∈ Metric.cthickening 1 K := by
    simpa [Metric.isClosed_cthickening.closure_eq] using hs.1
  rw [Metric.mem_cthickening_iff, ← Metric.infEDist_closure] at hs_mem
  obtain ⟨w, hw, hdist⟩ := isClosed_closure.exists_infDist_eq_dist hKne.closure s
  have hle : dist s w ≤ 1 := by
    rw [← hdist, Metric.infDist, ← ENNReal.toReal_ofReal zero_le_one]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hs_mem
  exact ⟨w, hw, Metric.mem_closedBall.mpr hle, closedBall_subset_cthickening_of_mem_closure hw 1⟩

private lemma bddAbove_inner_image {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hKb : Bornology.IsBounded K) (u : E) :
    BddAbove ((fun x : E ↦ ⟪x, u⟫) '' K) := by
  rcases hKb.subset_closedBall 0 with ⟨R, hR⟩
  refine ⟨max R 0 * ‖u‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ max R 0 := by
    have := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left R 0)
  exact (real_inner_le_norm x u).trans (mul_le_mul_of_nonneg_right hxR (norm_nonneg u))

/-- Removing a supporting closed plank `P'` tangent from above along `P.unitNormal` from a bounded
set `K` leaves the strict half-space remainder
`{x ∈ K | ⟪x, P.unitNormal⟫ < M - P.width}`. -/
theorem diff_supporting_plank_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hKb : Bornology.IsBounded K) (P : Plank E) :
    let u := P.unitNormal
    let M := sSup ((fun x : E ↦ ⟪x, u⟫) '' K)
    let P' := P.translate ((M - P.width / 2 - P.shift) • u)
    K \ P'.closedSet = {x ∈ K | ⟪x, u⟫ < M - P.width} := by
  intro u M P'
  have hbdd : BddAbove ((fun x : E ↦ ⟪x, u⟫) '' K) := bddAbove_inner_image hKb u
  have hP'_sh : P'.shift = M - P.width / 2 := by
    simp [P', u, inner_smul_left, P.norm_unitNormal]
  ext x
  refine ⟨fun ⟨hxK, hxP'⟩ ↦ ⟨hxK, ?_⟩, fun ⟨hxK, hxlt⟩ ↦ ⟨hxK, ?_⟩⟩
  · have hx_le : ⟪x, u⟫ ≤ M := le_csSup hbdd ⟨x, hxK, rfl⟩
    rw [mem_closedSet_iff, unitNormal_translate, width_translate, hP'_sh, not_le, lt_abs] at hxP'
    rcases hxP' with hgt | hlt
    · linarith
    · linarith
  · rw [mem_closedSet_iff, unitNormal_translate, width_translate, hP'_sh, not_le]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- Outer parallel body inclusion for a supporting plank cut: if `K` is bounded and
`P'` has upper bounding hyperplane `⟪x, u⟫ = sSup ((fun x ↦ ⟪x, u⟫) '' K)` with
`P'' = P'.translate u`, then `cthickening 1 (K \ P'.closedSet) ⊆ cthickening 1 K \ H` and
`cthickening 1 K \ H ⊆ cthickening 1 K \ P''.openSet`, where
`H = {v | M + 1 - P.width < ⟪v, u⟫}`. -/
theorem cthickening_diff_supporting_plank_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hKb : Bornology.IsBounded K)
    (P : Plank E) :
    let u := P.unitNormal
    let M := sSup ((fun x : E ↦ ⟪x, u⟫) '' K)
    let P' := P.translate ((M - P.width / 2 - P.shift) • u)
    let P'' := P'.translate u
    let H : Set E := {v | M + 1 - P.width < ⟪v, u⟫}
    Metric.cthickening 1 (K \ P'.closedSet) ⊆ Metric.cthickening 1 K \ H ∧
      Metric.cthickening 1 K \ H ⊆ Metric.cthickening 1 K \ P''.openSet := by
  intro u M P' P'' H
  have hdiff : K \ P'.closedSet = {x ∈ K | ⟪x, u⟫ < M - P.width} :=
    diff_supporting_plank_eq hKb P
  constructor
  · intro v hv
    refine ⟨Metric.cthickening_subset_of_subset 1 Set.sdiff_subset hv, ?_⟩
    intro hvH
    change M + 1 - P.width < ⟪v, u⟫ at hvH
    have hv_le : ⟪v, u⟫ ≤ M + 1 - P.width := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [Metric.mem_cthickening_iff] at hv
      have hlt : Metric.infEDist v (K \ P'.closedSet) < ENNReal.ofReal (1 + δ) :=
        hv.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      obtain ⟨x, hx, hvx⟩ := Metric.infEDist_lt_iff.mp hlt
      have hdist : dist v x < 1 + δ := by
        rw [edist_dist] at hvx
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hvx
      have hx_lt : ⟪x, u⟫ < M - P.width := by
        have hx' := hx
        rw [hdiff] at hx'
        exact hx'.2
      have hcs : ⟪v - x, u⟫ ≤ ‖v - x‖ * ‖u‖ := real_inner_le_norm _ _
      rw [inner_sub_left, P.norm_unitNormal, mul_one, ← dist_eq_norm] at hcs
      linarith
    linarith
  · intro v ⟨hvK, hvH⟩
    refine ⟨hvK, fun hvP'' ↦ hvH ?_⟩
    have hP''_sh : P''.shift = M + 1 - P.width / 2 := by
      simp [P'', P', u, inner_smul_left, P.norm_unitNormal]
      ring
    rw [mem_openSet_iff, unitNormal_translate, unitNormal_translate, width_translate,
      width_translate, hP''_sh, abs_lt] at hvP''
    change M + 1 - P.width < ⟪v, u⟫
    linarith

/-- For any nonempty subset `K` of `EuclideanSpace ℝ (Fin d)`, the Lebesgue measure of
`Metric.cthickening 1 K` is at least `ENNReal.ofReal (Metric.unitBallVolume d)`. -/
theorem ofReal_unitBallVolume_le_volume_cthickening_of_nonempty {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (hKne : K.Nonempty) :
    ENNReal.ofReal (Metric.unitBallVolume d) ≤ volume (Metric.cthickening 1 K) := by
  rcases hKne with ⟨x, hx⟩
  have hball : Metric.ball x 1 ⊆ Metric.cthickening 1 K :=
    Metric.ball_subset_closedBall.trans
      (closedBall_subset_cthickening_of_mem_closure (subset_closure hx) 1)
  have hvol : ENNReal.ofReal (Metric.unitBallVolume d) = volume (Metric.ball x 1) := by
    rw [Measure.addHaar_ball_center volume x 1, ← Metric.volume_real_unitBall_euclideanSpace,
      Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  exact hvol.trans_le (measure_mono hball)

/-- For any nonempty bounded subset `K` of `EuclideanSpace ℝ (Fin d)`, the real Lebesgue volume of
`Metric.cthickening 1 K` is at least `Metric.unitBallVolume d`. (Boundedness ensures
`volume (Metric.cthickening 1 K) ≠ ⊤`.) -/
theorem volume_real_closedBall_le_cthickening_of_nonempty {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKb : Bornology.IsBounded K) :
    Metric.unitBallVolume d ≤ volume.real (Metric.cthickening 1 K) := by
  have hfin : volume (Metric.cthickening 1 K) ≠ ⊤ :=
    (hKb.cthickening.measure_lt_top).ne
  rw [← ENNReal.ofReal_le_ofReal_iff (measureReal_nonneg), Measure.real_def,
    ENNReal.ofReal_toReal hfin]
  exact ofReal_unitBallVolume_le_volume_cthickening_of_nonempty K hKne

/-- Contrapositive of `Convex.Plank.volume_real_closedBall_le_cthickening_of_nonempty`: if a bounded
set `K` in `EuclideanSpace ℝ (Fin d)` has `volume.real (Metric.cthickening 1 K) < unitBallVolume d`,
then `K = ∅`. -/
theorem eq_empty_of_volume_real_cthickening_lt_unitBallVolume {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKb : Bornology.IsBounded K)
    (hlt : volume.real (Metric.cthickening 1 K) < Metric.unitBallVolume d) :
    K = ∅ := by
  by_contra hne
  exact absurd (volume_real_closedBall_le_cthickening_of_nonempty
    (Set.ne_empty_iff_nonempty.mp hne) hKb) (not_le_of_gt hlt)

end OuterParallel

/-! ### 4. Non-dissective covering number and Groemer's theorem (1981) -/

section Groemer

/-- The non-dissective covering number `f_d(ε)` of the closed unit ball in `ℝ^d` by planks of
equal width `ε`. -/
noncomputable def nonDissectiveCoverNum (d : ℕ) (ε : ℝ) : ℕ :=
  sInf {f : ℕ | ∀ P : Fin f → Plank (EuclideanSpace ℝ (Fin d)), (∀ i, (P i).width = ε) →
    PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)}

/-- Definitional unfolding of `Convex.Plank.nonDissectiveCoverNum`. -/
theorem nonDissectiveCoverNum_def (d : ℕ) (ε : ℝ) :
    nonDissectiveCoverNum d ε =
      sInf {f : ℕ | ∀ P : Fin f → Plank (EuclideanSpace ℝ (Fin d)), (∀ i, (P i).width = ε) →
        PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)} := by
  rfl

private noncomputable def greedySupportVec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set E) (Q : Plank E) : E :=
  by
    classical
    exact if K.Nonempty then
      (sSup ((fun x : E ↦ ⟪x, Q.unitNormal⟫) '' K) - Q.width / 2 - Q.shift) • Q.unitNormal
    else 0

private lemma greedySupportVec_of_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : K.Nonempty) (Q : Plank E) :
    greedySupportVec K Q =
      (sSup ((fun x : E ↦ ⟪x, Q.unitNormal⟫) '' K) - Q.width / 2 - Q.shift) • Q.unitNormal := by
  classical
  simp [greedySupportVec, hK]

private lemma volume_real_cthickening_greedy_step {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKb : Bornology.IsBounded K)
    (Q : Plank (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hw : Q.width = ε) (hε : ε ≤ 2) :
    volume.real (Metric.cthickening 1 (K \ (Q.translate (greedySupportVec K Q)).closedSet)) ≤
      volume.real (Metric.cthickening 1 K) -
        Metric.unitBallVolume d * Metric.capVolume d (1 - ε) := by
  let u := Q.unitNormal
  let M := sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) '' K)
  let P' := Q.translate ((M - Q.width / 2 - Q.shift) • u)
  let H : Set (EuclideanSpace ℝ (Fin d)) := {v | M + 1 - Q.width < ⟪v, u⟫}
  have hP'_eq : Q.translate (greedySupportVec K Q) = P' := by
    rw [greedySupportVec_of_nonempty hKne Q]
  rw [hP'_eq]
  have hsub_step := (cthickening_diff_supporting_plank_subset hKb Q).1
  change Metric.cthickening 1 (K \ P'.closedSet) ⊆ Metric.cthickening 1 K \ H at hsub_step
  have hA_fin : volume (Metric.cthickening 1 K) ≠ ⊤ := hKb.cthickening.measure_lt_top.ne
  have hH_meas : MeasurableSet H :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hmono : volume.real (Metric.cthickening 1 (K \ P'.closedSet)) ≤
      volume.real (Metric.cthickening 1 K \ H) :=
    measureReal_mono hsub_step (measure_ne_top_of_subset Set.sdiff_subset hA_fin)
  have hsplit : volume.real (Metric.cthickening 1 K \ H) +
      volume.real (Metric.cthickening 1 K ∩ H) = volume.real (Metric.cthickening 1 K) :=
    measureReal_sdiff_add_inter hH_meas hA_fin
  have hcomp : IsCompact (closure K) := hKb.isCompact_closure
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, u⟫) (closure K) :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hcomp.exists_isMaxOn hKne.closure hcont
  have hx₀_eq : ⟪x₀, u⟫ = M := by
    have hbdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) '' K) :=
      bddAbove_inner_image hKb u
    have hle1 : M ≤ ⟪x₀, u⟫ := by
      refine csSup_le (hKne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hx₀_max (subset_closure hy)
    have hle2 : ⟪x₀, u⟫ ≤ M := by
      have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | ⟪x, u⟫ ≤ M} :=
        isClosed_le (continuous_id.inner continuous_const) continuous_const
      exact hclosed.closure_subset_iff.mpr (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hx₀_mem
    exact le_antisymm hle2 hle1
  let cap0 : Set (EuclideanSpace ℝ (Fin d)) :=
    {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 | 1 - ε < ⟪y, u⟫}
  have hcap_sub : x₀ +ᵥ cap0 ⊆ Metric.cthickening 1 K ∩ H := by
    rintro _ ⟨y, ⟨hyb, hyu⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact closedBall_subset_cthickening_of_mem_closure hx₀_mem 1 (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        change ‖x₀ + y - x₀‖ ≤ 1
        rw [add_sub_cancel_left]
        have hy1 : ‖y‖ ≤ 1 := by
          simpa [dist_zero_right] using (Metric.mem_ball.mp hyb).le
        exact hy1)
    · change M + 1 - Q.width < ⟪x₀ +ᵥ y, u⟫
      rw [vadd_eq_add, inner_add_left, hx₀_eq, hw]
      linarith
  have hcap_vol : volume.real (x₀ +ᵥ cap0) =
      Metric.unitBallVolume d * Metric.capVolume d (1 - ε) := by
    have hvadd : volume (x₀ +ᵥ cap0) = volume cap0 := by
      have hpre : x₀ +ᵥ cap0 = (fun y : EuclideanSpace ℝ (Fin d) ↦ -x₀ + y) ⁻¹' cap0 := by
        ext z
        simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      rw [hpre, MeasureTheory.measure_preimage_add volume (-x₀) cap0]
    rw [Measure.real_def, hvadd, ← Measure.real_def]
    have ht_mem : 1 - ε ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [Q.width_pos]⟩
    rw [Metric.volume_real_openUnitBallCap_eq hd Q.norm_unitNormal ht_mem,
      Metric.volume_real_unitBallCap_eq hd Q.norm_unitNormal ht_mem]
  have hinter_ge : Metric.unitBallVolume d * Metric.capVolume d (1 - ε) ≤
      volume.real (Metric.cthickening 1 K ∩ H) := by
    rw [← hcap_vol]
    exact measureReal_mono hcap_sub (measure_ne_top_of_subset Set.inter_subset_left hA_fin)
  linarith

private lemma permitsNonDissectiveCovering_of_capVolume_mul_gt {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε2 : ε ≤ 2) {f : ℕ}
    (hf_gt : (2 : ℝ) ^ d < (f : ℝ) * Metric.capVolume d (1 - ε))
    (P : Fin f → Plank (EuclideanSpace ℝ (Fin d))) (hwidth : ∀ i, (P i).width = ε) :
    PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := Metric.closedBall 0 1
  let K : ℕ → Set E := Nat.rec B fun k prev ↦
    if hk : k < f then prev \ ((P ⟨k, hk⟩).translate (greedySupportVec prev (P ⟨k, hk⟩))).closedSet
    else prev
  let c : Fin f → E := fun i ↦ greedySupportVec (K i.val) (P i)
  have hK_step : ∀ k (hk : k < f),
      K (k + 1) = K k \ ((P ⟨k, hk⟩).translate (c ⟨k, hk⟩)).closedSet := by
    intro k hk
    dsimp only [K, c]
    split_ifs
    rfl
  have hK_sub : ∀ k, K k ⊆ B := fun k ↦ by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      by_cases hk : k < f
      · rw [hK_step k hk]; exact Set.sdiff_subset.trans ih
      · dsimp only [K]; split_ifs; exact ih
  have hK_conv : ∀ k, Convex ℝ (K k) := fun k ↦ by
    induction k with
    | zero => exact convex_closedBall (0 : E) 1
    | succ k ih =>
      by_cases hk : k < f
      · rw [hK_step k hk]
        by_cases hne : (K k).Nonempty
        · have hb : Bornology.IsBounded (K k) := (isBounded_closedBall).subset (hK_sub k)
          let u := (P ⟨k, hk⟩).unitNormal
          let M := sSup ((fun x : E ↦ ⟪x, u⟫) '' K k)
          have heq_vec : c ⟨k, hk⟩ =
              (M - (P ⟨k, hk⟩).width / 2 - (P ⟨k, hk⟩).shift) • u :=
            greedySupportVec_of_nonempty hne (P ⟨k, hk⟩)
          have hdiff := diff_supporting_plank_eq hb (P ⟨k, hk⟩)
          dsimp only at hdiff
          rw [heq_vec, hdiff]
          change Convex ℝ (K k ∩ {x : E | ⟪x, u⟫ < M - (P ⟨k, hk⟩).width})
          refine ih.inter fun x hx y hy a b ha hb hab ↦ ?_
          change ⟪x, u⟫ < M - (P ⟨k, hk⟩).width at hx
          change ⟪y, u⟫ < M - (P ⟨k, hk⟩).width at hy
          change ⟪a • x + b • y, u⟫ < M - (P ⟨k, hk⟩).width
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · have h1 := mul_lt_mul_of_pos_left hx ha_pos
            have h2 := mul_le_mul_of_nonneg_left hy.le hb
            linarith [show a * (M - (P ⟨k, hk⟩).width) + b * (M - (P ⟨k, hk⟩).width) =
              M - (P ⟨k, hk⟩).width by linear_combination (M - (P ⟨k, hk⟩).width) * hab]
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.empty_sdiff]
          exact convex_empty
      · dsimp only [K]; split_ifs; exact ih
  have hK_eq : ∀ j : Fin f,
      B \ ⋃ i : {k : Fin f // k ≤ j}, ((P i.val).translate (c i.val)).closedSet =
          K (j.val + 1) := by
    intro j
    rcases j with ⟨j, hj⟩
    induction j with
    | zero =>
      rw [hK_step 0 hj]
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists]
      constructor
      · rintro ⟨hxB, hnot⟩
        exact ⟨hxB, fun h0 ↦ hnot ⟨⟨0, hj⟩, le_rfl⟩ h0⟩
      · rintro ⟨hxB, hnot⟩
        refine ⟨hxB, fun ⟨i, hi⟩ hxi ↦ ?_⟩
        have hi0 : i = ⟨0, hj⟩ := Fin.ext (Nat.le_zero.mp hi)
        exact hnot (hi0 ▸ hxi)
    | succ j ih =>
      have hj' : j < f := Nat.lt_of_succ_lt hj
      rw [hK_step (j + 1) hj, ← ih hj']
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists]
      constructor
      · rintro ⟨hxB, hnot⟩
        refine ⟨⟨hxB, fun ⟨i, hi⟩ ↦ hnot ⟨i, Nat.le_succ_of_le hi⟩⟩, hnot ⟨⟨j + 1, hj⟩, le_rfl⟩⟩
      · rintro ⟨⟨hxB, hnot1⟩, hnot2⟩
        refine ⟨hxB, fun ⟨i, hi⟩ ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hi with hlt | heq
        · exact hnot1 ⟨i, Nat.lt_succ_iff.mp hlt⟩
        · have hi' : i = ⟨j + 1, hj⟩ := Fin.ext heq
          exact hi' ▸ hnot2
  have hKf_empty : K f = ∅ := by
    refine Classical.byContradiction fun hne ↦ ?_
    have hKne : (K f).Nonempty := Set.ne_empty_iff_nonempty.mp hne
    have hK_ne_le : ∀ k ≤ f, (K k).Nonempty := by
      intro k hk
      suffices K f ⊆ K k from hKne.mono this
      have hdiff_le : ∀ m n : ℕ, m ≤ n → K n ⊆ K m := by
        intro m n hmn
        induction hmn with
        | refl => exact Subset.rfl
        | @step n _ ih =>
          refine Subset.trans ?_ ih
          by_cases hn : n < f
          · rw [hK_step n hn]; exact Set.sdiff_subset
          · dsimp only [K]; simp [hn]
      exact hdiff_le k f hk
    have hvol_drop : ∀ k ≤ f,
        volume.real (Metric.cthickening 1 (K k)) ≤
          Metric.unitBallVolume d * (2 : ℝ) ^ d -
            (k : ℝ) * (Metric.unitBallVolume d * Metric.capVolume d (1 - ε)) := by
      intro k hk
      induction k with
      | zero =>
        have hct : Metric.cthickening 1 (K 0) = Metric.closedBall (0 : E) 2 := by
          change Metric.cthickening 1 (Metric.closedBall (0 : E) 1) = Metric.closedBall (0 : E) 2
          rw [cthickening_closedBall zero_le_one zero_le_one, one_add_one_eq_two]
        rw [hct, Measure.addHaar_real_closedBall volume (0 : E) (by norm_num : (0 : ℝ) ≤ 2),
          finrank_euclideanSpace_fin, Metric.volume_real_unitBall_euclideanSpace]
        simp [mul_comm]
      | succ k ih =>
        have hk_lt : k < f := hk
        have hdrop := volume_real_cthickening_greedy_step hd (hK_ne_le k hk_lt.le)
          ((isBounded_closedBall).subset (hK_sub k)) (P ⟨k, hk_lt⟩) (hwidth ⟨k, hk_lt⟩) hε2
        rw [← hK_step k hk_lt] at hdrop
        have ihk := ih hk_lt.le
        push_cast
        linarith
    have hvol_f := hvol_drop f le_rfl
    have hvol_lb := volume_real_closedBall_le_cthickening_of_nonempty hKne
      ((isBounded_closedBall).subset (hK_sub f))
    have hpos_v : 0 < Metric.unitBallVolume d := Metric.unitBallVolume_pos d
    have hmul_lt : Metric.unitBallVolume d * (2 : ℝ) ^ d <
        Metric.unitBallVolume d * ((f : ℝ) * Metric.capVolume d (1 - ε)) :=
      mul_lt_mul_of_pos_left hf_gt hpos_v
    nlinarith
  have hf_pos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with rfl | hpos
    · simp only [Nat.cast_zero, zero_mul] at hf_gt
      have : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      linarith
    · exact hpos
  refine ⟨c, Equiv.refl (Fin f), fun j ↦ ?_, ?_⟩
  · dsimp only [Equiv.refl_apply]
    rw [hK_eq j]
    exact (hK_conv (j.val + 1)).isPreconnected
  · have hcov : B \ ⋃ i : Fin f, ((P i).translate (c i)).closedSet = ∅ := by
      let last : Fin f := ⟨f - 1, Nat.sub_lt hf_pos one_pos⟩
      have hlast := hK_eq last
      have hlast_eq : last.val + 1 = f := Nat.sub_add_cancel hf_pos
      rw [hlast_eq, hKf_empty] at hlast
      convert hlast using 2
      ext x
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, Nat.le_sub_one_of_lt i.isLt⟩, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩⟩
    exact Set.sdiff_eq_empty.mp hcov

/-- Groemer's theorem (1981): for every dimension `d ≥ 1`, there exists a constant `C > 0`
depending only on `d` such that for every plank width `ε > 0`, there is an integer
`f ≤ C * max 1 (ε ^ (-(d + 1) / 2))` for which any `f` planks of width `ε` admit a
non-dissective covering of the closed unit ball in `EuclideanSpace ℝ (Fin d)`. -/
theorem groemer_exists_nonDissectiveCovering {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ f : ℕ,
      (f : ℝ) ≤ C * max 1 (ε ^ (-(((d : ℝ) + 1) / 2))) ∧
        ∀ P : Fin f → Plank (EuclideanSpace ℝ (Fin d)), (∀ i, (P i).width = ε) →
          PermitsNonDissectiveCovering P
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let κ : ℝ := Real.exp (-1) / (4 * Real.sqrt (2 * Real.pi) * Real.sqrt d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsd_ge1 : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hκ_pos : 0 < κ := by positivity
  let C : ℝ := max ((2 : ℝ) ^ (d + 1) + 1) ((2 : ℝ) ^ d / κ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  by_cases hε1 : ε ≤ 1
  · have ht_mem : 1 - ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hasymp := (Metric.capVolume_asymp hd ht_mem).1
    have hnum : ε ^ (((d : ℝ) + 1) / 2) ≤ (1 - (1 - ε) ^ 2) ^ (((d : ℝ) + 1) / 2) := by
      refine Real.rpow_le_rpow hε.le ?_ (by positivity)
      nlinarith
    have hden_pos : 0 < (1 - ε) * Real.sqrt d + 1 := by positivity
    have hden_le : (1 - ε) * Real.sqrt d + 1 ≤ 2 * Real.sqrt d := by nlinarith
    have hfrac : ε ^ (((d : ℝ) + 1) / 2) / (2 * Real.sqrt d) ≤
        (1 - (1 - ε) ^ 2) ^ (((d : ℝ) + 1) / 2) / ((1 - ε) * Real.sqrt d + 1) :=
      (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans
        (div_le_div_of_nonneg_right hnum hden_pos.le)
    have hcap_lb : κ * ε ^ (((d : ℝ) + 1) / 2) ≤ Metric.capVolume d (1 - ε) := by
      have hid : κ * ε ^ (((d : ℝ) + 1) / 2) =
          (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
            (ε ^ (((d : ℝ) + 1) / 2) / (2 * Real.sqrt d)) := by
        dsimp only [κ]; ring
      rw [hid]
      exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans hasymp
    have hcap_pos : 0 < Metric.capVolume d (1 - ε) :=
      lt_of_lt_of_le (mul_pos hκ_pos (Real.rpow_pos_of_pos hε _)) hcap_lb
    let f : ℕ := Nat.floor ((2 : ℝ) ^ d / Metric.capVolume d (1 - ε)) + 1
    have hf_gt : (2 : ℝ) ^ d < (f : ℝ) * Metric.capVolume d (1 - ε) := by
      have hlt : (2 : ℝ) ^ d / Metric.capVolume d (1 - ε) < (f : ℝ) := by
        simpa [f] using Nat.lt_floor_add_one ((2 : ℝ) ^ d / Metric.capVolume d (1 - ε))
      exact (div_lt_iff₀ hcap_pos).mp hlt
    have hrpow_ge1 : 1 ≤ ε ^ (-(((d : ℝ) + 1) / 2)) := by
      rw [Real.rpow_neg hε.le]
      have hr1 : ε ^ (((d : ℝ) + 1) / 2) ≤ 1 :=
        Real.rpow_le_one hε.le hε1 (by positivity)
      exact one_le_inv₀ (Real.rpow_pos_of_pos hε _) |>.mpr hr1
    have hf_le : (f : ℝ) ≤ C * max 1 (ε ^ (-(((d : ℝ) + 1) / 2))) := by
      have hfl : ((Nat.floor ((2 : ℝ) ^ d / Metric.capVolume d (1 - ε)) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ d / Metric.capVolume d (1 - ε) :=
        Nat.floor_le (div_nonneg (by positivity) hcap_pos.le)
      have hinv_le : ((2 : ℝ) ^ d / Metric.capVolume d (1 - ε)) ≤
          ((2 : ℝ) ^ d / κ) * ε ^ (-(((d : ℝ) + 1) / 2)) := by
        rw [Real.rpow_neg hε.le, show ((2 : ℝ) ^ d / κ) * (ε ^ (((d : ℝ) + 1) / 2))⁻¹ =
            (2 : ℝ) ^ d / (κ * ε ^ (((d : ℝ) + 1) / 2)) by ring]
        exact div_le_div_of_nonneg_left (by positivity)
          (mul_pos hκ_pos (Real.rpow_pos_of_pos hε _)) hcap_lb
      have hf_cast : (f : ℝ) ≤ (2 : ℝ) ^ d / Metric.capVolume d (1 - ε) + 1 := by
        dsimp [f]; push_cast; linarith
      have hbound1 : (f : ℝ) ≤ ((2 : ℝ) ^ d / κ + 1) * ε ^ (-(((d : ℝ) + 1) / 2)) := by
        nlinarith [hrpow_ge1]
      have hC_ge : (2 : ℝ) ^ d / κ + 1 ≤ C := le_max_right _ _
      exact hbound1.trans (mul_le_mul hC_ge (le_max_right _ _) (by positivity) hC_pos.le)
    exact ⟨f, hf_le, fun P hwidth ↦
      permitsNonDissectiveCovering_of_capVolume_mul_gt hd (by linarith) hf_gt P hwidth⟩
  · by_cases hε2 : ε ≤ 2
    · let f : ℕ := 2 ^ (d + 1) + 1
      have hcap_ge : 1 / 2 ≤ Metric.capVolume d (1 - ε) := by
        rw [← Metric.capVolume_zero hd]
        exact Metric.capVolume_antitoneOn hd ⟨by linarith, by linarith⟩
          ⟨by norm_num, by norm_num⟩ (by linarith)
      have hf_gt : (2 : ℝ) ^ d < (f : ℝ) * Metric.capVolume d (1 - ε) := by
        have hf_cast : (f : ℝ) = (2 : ℝ) ^ (d + 1) + 1 := by dsimp [f]; push_cast; ring
        rw [hf_cast, pow_succ]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ d by positivity]
      have hf_le : (f : ℝ) ≤ C * max 1 (ε ^ (-(((d : ℝ) + 1) / 2))) := by
        have hf_cast : (f : ℝ) = (2 : ℝ) ^ (d + 1) + 1 := by dsimp [f]; push_cast; ring
        have hC_ge : (f : ℝ) ≤ C := hf_cast ▸ le_max_left _ _
        exact hC_ge.trans (le_mul_of_one_le_right hC_pos.le (le_max_left _ _))
      exact ⟨f, hf_le, fun P hwidth ↦
        permitsNonDissectiveCovering_of_capVolume_mul_gt hd hε2 hf_gt P hwidth⟩
    · refine ⟨1, ?_, fun P hwidth ↦ ?_⟩
      · have hC_ge : (1 : ℝ) ≤ C := le_trans (by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
          linarith) (le_max_left _ _)
        simpa using hC_ge.trans (le_mul_of_one_le_right hC_pos.le (le_max_left _ _))
      · let c : Fin 1 → EuclideanSpace ℝ (Fin d) := fun i ↦ (-(P i).shift) • (P i).unitNormal
        refine ⟨c, Equiv.refl (Fin 1), fun j ↦ ?_, fun x hx ↦ ?_⟩
        · have hj0 : j = 0 := Fin.eq_zero j
          subst hj0
          have hcov1 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
              ((P 0).translate (c 0)).closedSet := by
            intro y hy
            rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate,
              hwidth 0]
            have hc0 : ⟪c 0, (P 0).unitNormal⟫ = -(P 0).shift := by
              simp [c, inner_smul_left, (P 0).norm_unitNormal]
            rw [hc0, add_neg_cancel, sub_zero]
            have hynorm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
            have hcs : |⟪y, (P 0).unitNormal⟫| ≤ ‖y‖ * ‖(P 0).unitNormal‖ :=
              abs_real_inner_le_norm _ _
            rw [(P 0).norm_unitNormal, mul_one] at hcs
            linarith
          have hemp : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 \
              ⋃ i : {k : Fin 1 // k ≤ 0}, ((P i.val).translate (c i.val)).closedSet = ∅ := by
            rw [Set.sdiff_eq_empty]
            intro y hy
            exact Set.mem_iUnion.mpr ⟨⟨0, le_rfl⟩, hcov1 hy⟩
          simpa [Equiv.refl_apply, hemp] using isPreconnected_empty
        · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
          rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate, hwidth 0]
          have hc0 : ⟪c 0, (P 0).unitNormal⟫ = -(P 0).shift := by
            simp [c, inner_smul_left, (P 0).norm_unitNormal]
          rw [hc0, add_neg_cancel, sub_zero]
          have hxnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          have hcs : |⟪x, (P 0).unitNormal⟫| ≤ ‖x‖ * ‖(P 0).unitNormal‖ :=
            abs_real_inner_le_norm _ _
          rw [(P 0).norm_unitNormal, mul_one] at hcs
          linarith

/-- For `d ≥ 1` and `ε > 0`, `nonDissectiveCoverNum d ε` satisfies the defining covering property:
any `nonDissectiveCoverNum d ε` planks of width `ε` permit a non-dissective covering of the unit
ball. -/
theorem nonDissectiveCoverNum_mem {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ P : Fin (nonDissectiveCoverNum d ε) → Plank (EuclideanSpace ℝ (Fin d)),
      (∀ i, (P i).width = ε) →
        PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rcases groemer_exists_nonDissectiveCovering hd with ⟨_, _, h⟩
  rcases h ε hε with ⟨f, _, hf⟩
  exact Nat.sInf_mem
    (s := {g : ℕ | ∀ P : Fin g → Plank (EuclideanSpace ℝ (Fin d)), (∀ i, (P i).width = ε) →
      PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)})
    ⟨f, hf⟩

/-- Tarski lower bound on the non-dissective covering number: for `d ≥ 1` and `ε > 0`,
`2 / ε ≤ nonDissectiveCoverNum d ε`. -/
theorem two_div_le_nonDissectiveCoverNum {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    2 / ε ≤ (nonDissectiveCoverNum d ε : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let P : Fin (nonDissectiveCoverNum d ε) → Plank (EuclideanSpace ℝ (Fin d)) :=
    fun _ ↦ ofUnitNormal e₀ he₀ ε hε 0
  have hcov : PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    nonDissectiveCoverNum_mem hd hε P fun _ ↦ width_ofUnitNormal _ _ _ _ _
  have htarski := two_mul_le_totalWidth_of_permitsTranslativeCovering_closedBall
    hcov.permitsTranslativeCovering
  have hsum : ∑ i : Fin (nonDissectiveCoverNum d ε), (P i).width =
      (nonDissectiveCoverNum d ε : ℝ) * ε := by
    simp [P]
  rw [hsum] at htarski
  exact (div_le_iff₀ hε).mpr htarski

/-- Groemer's asymptotic upper bound on `nonDissectiveCoverNum`: for every `d ≥ 1`, there exists
`C > 0` (depending only on `d`) such that for all `0 < ε ≤ 1`,
`nonDissectiveCoverNum d ε ≤ C * ε ^ (-(((d : ℝ) + 1) / 2))`. -/
theorem nonDissectiveCoverNum_le_groemer {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (nonDissectiveCoverNum d ε : ℝ) ≤ C * ε ^ (-(((d : ℝ) + 1) / 2)) := by
  rcases groemer_exists_nonDissectiveCovering hd with ⟨C, hC, h⟩
  refine ⟨C, hC, fun ε hε hε1 ↦ ?_⟩
  rcases h ε hε with ⟨f, hf_le, hf_cov⟩
  have hle : nonDissectiveCoverNum d ε ≤ f := Nat.sInf_le hf_cov
  have hrpow_ge1 : 1 ≤ ε ^ (-(((d : ℝ) + 1) / 2)) := by
    rw [Real.rpow_neg hε.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε _)).mpr
      (Real.rpow_le_one hε.le hε1 (by positivity))
  have hmax : max 1 (ε ^ (-(((d : ℝ) + 1) / 2))) = ε ^ (-(((d : ℝ) + 1) / 2)) :=
    max_eq_right hrpow_ge1
  have hle_real : (nonDissectiveCoverNum d ε : ℝ) ≤ (f : ℝ) := by exact_mod_cast hle
  exact hle_real.trans (hmax ▸ hf_le)

end Groemer

/-! ### 5. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive non-dissective covering witness: scaling `unitHorizPlank2` to width `2` permits a
non-dissective covering of the unit closed disk in `EuclideanSpace ℝ (Fin 2)`. -/
theorem permitsNonDissectiveCovering_scaleWidth_two_unitHorizPlank2 :
    PermitsNonDissectiveCovering
      (fun _ : Fin 1 ↦ unitHorizPlank2.scaleWidth 2 (by norm_num))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ (-1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨c, Equiv.refl (Fin 1), fun j ↦ ?_, fun x hx ↦ ?_⟩
  · have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    have hcov : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        ((unitHorizPlank2.scaleWidth 2 (by norm_num)).translate (c 0)).closedSet := by
      intro y hy
      rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate,
        unitNormal_scaleWidth, shift_scaleWidth, width_scaleWidth, width_unitHorizPlank2,
        unitNormal_unitHorizPlank2]
      have hc0 : ⟪c 0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = -1 / 2 := by
        simp [c, EuclideanSpace.inner_single_right]
      rw [hc0]
      have hsh : unitHorizPlank2.shift = 1 / 2 := rfl
      rw [hsh]
      have hynorm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hcs : |⟪y, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫| ≤
          ‖y‖ * ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ :=
        abs_real_inner_le_norm _ _
      rw [PiLp.norm_single] at hcs
      norm_num at hcs ⊢
      linarith
    have hemp : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
        ⋃ i : {k : Fin 1 // k ≤ 0},
          ((unitHorizPlank2.scaleWidth 2 (by norm_num)).translate (c i.val)).closedSet = ∅ := by
      rw [Set.sdiff_eq_empty]
      intro y hy
      exact Set.mem_iUnion.mpr ⟨⟨0, le_rfl⟩, hcov hy⟩
    simpa [Equiv.refl_apply, hemp] using isPreconnected_empty
  · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate,
      unitNormal_scaleWidth, shift_scaleWidth, width_scaleWidth, width_unitHorizPlank2,
      unitNormal_unitHorizPlank2]
    have hc0 : ⟪c 0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = -1 / 2 := by
      simp [c, EuclideanSpace.inner_single_right]
    rw [hc0]
    have hsh : unitHorizPlank2.shift = 1 / 2 := rfl
    rw [hsh]
    have hxnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hcs : |⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫| ≤
        ‖x‖ * ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ :=
      abs_real_inner_le_norm _ _
    rw [PiLp.norm_single] at hcs
    norm_num at hcs ⊢
    linarith

/-- Sharpness witness (impossibility below width `2`): scaling `unitHorizPlank2` to any width
`0 < w < 2` fails to permit a translative covering of the unit closed disk in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_permitsTranslativeCovering_scaleWidth_unitHorizPlank2_of_lt_two {w : ℝ}
    (hw0 : 0 < w) (hw2 : w < 2) :
    ¬ PermitsTranslativeCovering (fun _ : Fin 1 ↦ unitHorizPlank2.scaleWidth w hw0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hcov
  have hle := two_mul_le_totalWidth_of_permitsTranslativeCovering_closedBall hcov
  simp at hle
  linarith

/-- Sharpness witness (impossibility below width `2` for non-dissective coverings): scaling
`unitHorizPlank2` to any width `0 < w < 2` fails to permit a non-dissective covering of the unit
closed disk in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_permitsNonDissectiveCovering_scaleWidth_unitHorizPlank2_of_lt_two {w : ℝ}
    (hw0 : 0 < w) (hw2 : w < 2) :
    ¬ PermitsNonDissectiveCovering (fun _ : Fin 1 ↦ unitHorizPlank2.scaleWidth w hw0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  fun h ↦ not_permitsTranslativeCovering_scaleWidth_unitHorizPlank2_of_lt_two hw0 hw2
    h.permitsTranslativeCovering

/-- Non-triviality witness for `nonDissectiveCoverNum`: at least `2` planks of width `1` are
needed to cover the unit closed disk in `EuclideanSpace ℝ (Fin 2)` non-dissectively. -/
theorem two_le_nonDissectiveCoverNum_two_one : 2 ≤ nonDissectiveCoverNum 2 1 := by
  have hle := two_div_le_nonDissectiveCoverNum (d := 2) (by norm_num) (ε := 1) one_pos
  rw [div_one] at hle
  exact_mod_cast hle

private lemma inner_unitHorizPlank2_unitNormal (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, unitHorizPlank2.unitNormal⟫ = y 0 := by
  rw [unitNormal_unitHorizPlank2, EuclideanSpace.inner_single_right]
  simp

/-- Two-plank non-dissective covering witness: two copies of `unitHorizPlank2` cover the closed
unit disk in `EuclideanSpace ℝ (Fin 2)` non-dissectively in sequence. -/
theorem permitsNonDissectiveCovering_two_unitHorizPlank2 :
    PermitsNonDissectiveCovering (fun _ : Fin 2 ↦ unitHorizPlank2)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then 0 else (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hc0 : ⟪c 0, unitHorizPlank2.unitNormal⟫ = 0 := by simp [c]
  have hc1 : ⟪c 1, unitHorizPlank2.unitNormal⟫ = -1 := by
    simp [c, unitNormal_unitHorizPlank2]
  have hsh : unitHorizPlank2.shift = 1 / 2 := rfl
  refine ⟨c, Equiv.refl (Fin 2), fun j ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases j
    · have hconv : Convex ℝ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
            ⋃ i : {k : Fin 2 // k ≤ 0}, (unitHorizPlank2.translate (c i.val)).closedSet) := by
        have heq : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
              ⋃ i : {k : Fin 2 // k ≤ 0}, (unitHorizPlank2.translate (c i.val)).closedSet =
            {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | x 0 < 0} := by
          ext y
          simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hyB, hnot⟩
            refine ⟨hyB, ?_⟩
            have hy_not := hnot ⟨0, le_rfl⟩
            rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate, hc0,
              add_zero, hsh, width_unitHorizPlank2, inner_unitHorizPlank2_unitNormal,
              not_le] at hy_not
            have hy0_le1 : y 0 ≤ 1 := by
              have h1 : ‖y 0‖ ≤ ‖y‖ := PiLp.norm_apply_le y 0
              have h2 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hyB
              rw [Real.norm_eq_abs] at h1
              exact (abs_le.mp (h1.trans h2)).2
            rcases lt_abs.mp hy_not with hgt | hlt <;> linarith
          · rintro ⟨hyB, hy0⟩
            refine ⟨hyB, fun ⟨i, hi⟩ hyi ↦ ?_⟩
            have hi0 : i = 0 := Fin.ext (Nat.le_zero.mp hi)
            subst hi0
            rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate, hc0,
              add_zero, hsh, width_unitHorizPlank2, inner_unitHorizPlank2_unitNormal,
              abs_le] at hyi
            linarith
        rw [heq]
        change Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 0 < 0})
        refine (convex_closedBall _ _).inter fun x hx y hy a b ha hb hab ↦ ?_
        change x 0 < 0 at hx
        change y 0 < 0 at hy
        change (a • x + b • y) 0 < 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left hy.le hb]
      simpa [Equiv.refl_apply] using hconv.isPreconnected
    · have hemp : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
          ⋃ i : {k : Fin 2 // k ≤ 1}, (unitHorizPlank2.translate (c i.val)).closedSet = ∅ := by
        rw [Set.sdiff_eq_empty]
        intro y hy
        have hy0_abs : |y 0| ≤ 1 := by
          have h1 : ‖y 0‖ ≤ ‖y‖ := PiLp.norm_apply_le y 0
          have h2 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
          simpa [Real.norm_eq_abs] using h1.trans h2
        have hy0_mem := abs_le.mp hy0_abs
        by_cases h0 : 0 ≤ y 0
        · refine Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, ?_⟩
          rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate, hc0,
            add_zero, hsh, width_unitHorizPlank2, inner_unitHorizPlank2_unitNormal, abs_le]
          constructor <;> linarith
        · refine Set.mem_iUnion.mpr ⟨⟨1, le_rfl⟩, ?_⟩
          rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate, hc1,
            hsh, width_unitHorizPlank2, inner_unitHorizPlank2_unitNormal, abs_le]
          constructor <;> linarith
      simpa [Equiv.refl_apply, hemp] using isPreconnected_empty
  · have hx0_abs : |x 0| ≤ 1 := by
      have h1 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      have h2 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hx0_mem := abs_le.mp hx0_abs
    by_cases h0 : 0 ≤ x 0
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate, hc0, add_zero,
        hsh, width_unitHorizPlank2, inner_unitHorizPlank2_unitNormal, abs_le]
      constructor <;> linarith
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate, hc1, hsh,
        width_unitHorizPlank2, inner_unitHorizPlank2_unitNormal, abs_le]
      constructor <;> linarith

/-- Dissection witness: placing `unitHorizPlank2` symmetrically through the origin splits the unit
closed disk in `EuclideanSpace ℝ (Fin 2)` into two disconnected open halves. -/
theorem not_isPreconnected_closedBall_diff_central_unitHorizPlank2 :
    ¬ IsPreconnected
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
        (unitHorizPlank2.translate ((-1 / 2 : ℝ) • EuclideanSpace.single 0 1)).closedSet) := by
  intro hconn
  let P0 := unitHorizPlank2.translate ((-1 / 2 : ℝ) • EuclideanSpace.single 0 1)
  let xPos : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let xNeg : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1)
  have hxPos_mem : xPos ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ P0.closedSet := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single]; norm_num
    · rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate,
        unitNormal_unitHorizPlank2, width_unitHorizPlank2]
      have hc : ⟪(-1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = -1 / 2 := by
        simp [EuclideanSpace.inner_single_right]
      have hsh : unitHorizPlank2.shift = 1 / 2 := rfl
      rw [hc, hsh]
      simp [xPos]
      norm_num
  have hxNeg_mem : xNeg ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ P0.closedSet := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single]; norm_num
    · rw [mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate,
        unitNormal_unitHorizPlank2, width_unitHorizPlank2]
      have hc : ⟪(-1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = -1 / 2 := by
        simp [EuclideanSpace.inner_single_right]
      have hsh : unitHorizPlank2.shift = 1 / 2 := rfl
      rw [hc, hsh]
      simp [xNeg, EuclideanSpace.inner_single_right]
      norm_num
  have hsh0 : P0.shift = 0 := by
    rw [shift_translate, unitNormal_unitHorizPlank2]
    have hsh : unitHorizPlank2.shift = 1 / 2 := rfl
    rw [hsh]
    simp [EuclideanSpace.inner_single_right]
    norm_num
  rcases diff_closedSet_eq_lt_or_gt_of_isPreconnected P0 hconn with heq | heq
  · have hxPos_in : xPos ∈ {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        ⟪x, P0.unitNormal⟫ < P0.shift - P0.width / 2} := heq ▸ hxPos_mem
    have hlt := hxPos_in.2
    rw [unitNormal_translate, unitNormal_unitHorizPlank2, hsh0, width_translate,
      width_unitHorizPlank2] at hlt
    simp [xPos] at hlt
    norm_num at hlt
  · have hxNeg_in : xNeg ∈ {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        P0.shift + P0.width / 2 < ⟪x, P0.unitNormal⟫} := heq ▸ hxNeg_mem
    have hlt := hxNeg_in.2
    rw [unitNormal_translate, unitNormal_unitHorizPlank2, hsh0, width_translate,
      width_unitHorizPlank2] at hlt
    simp [xNeg, EuclideanSpace.inner_single_right] at hlt
    norm_num at hlt

end Witnesses

end Plank

end Convex
