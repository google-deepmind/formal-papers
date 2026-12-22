module

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import PaperLib.Dynamics.SymbolicDynamics.Cocycle
public import PaperLib.Dynamics.Topological.GluingOrbit
public import Mathlib.Topology.Perfect
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Multidimensional Shift Metrics, Blocking Patterns, and Almost Equicontinuity

This module develops discrete-time equicontinuity and almost equicontinuity on uniform and
pseudometric spaces (building on `Dynamics.IsSensitiveWith` and `Dynamics.IsSensitive` from
`PaperLib.Dynamics.Topological.GluingOrbit`); constructs the Chebyshev box ultrametrics on
`(Fin D → ℤ) → A`, `ℤ → A`, and `(ℤ × ℤ) → A` with underlying topologies definitionally equal to
the product topology; proves compactness, total disconnectedness, and perfectness of
multidimensional configuration spaces; and proves Kurka's one-dimensional blocking-word
classification theorem and Burkhead's multidimensional fully-blocking theorem with concrete
witnesses on `Bool`.

## Main declarations

* `Dynamics.IsEquicontinuousAt`, `Dynamics.equicontinuityPoints`,
  `Dynamics.IsEquicontinuousIter`, `Dynamics.IsAlmostEquicontinuous`: discrete-time equicontinuity,
  residual almost equicontinuity, and Baire mutual exclusion with `Dynamics.IsSensitive`
  (`Dynamics.IsSensitive.equicontinuityPoints_eq_empty`,
  `Dynamics.IsAlmostEquicontinuous.not_isSensitive`).
* `Dynamics.zdSupNorm`, `Dynamics.zdBox`, `Dynamics.zdFirstDiffRadius`,
  `Dynamics.zdChebyshevDist`, `Dynamics.zdShiftMetricSpace`, `Dynamics.z1FirstDiffRadius`,
  `Dynamics.z1ChebyshevDist`, `Dynamics.z1ShiftMetricSpace`, `Dynamics.z2FirstDiffRadius`,
  `Dynamics.z2ChebyshevDist`, `Dynamics.z2ShiftMetricSpace`: Chebyshev box ultrametrics with
  product-compatible topology and topological structure (`Dynamics.compactSpace_zdConfig`,
  `Dynamics.totallyDisconnectedSpace_zdConfig`, `Dynamics.perfectSpace_zdConfig`,
  `Dynamics.compactSpace_z2Config`, `Dynamics.totallyDisconnectedSpace_z2Config`,
  `Dynamics.perfectSpace_z2Config`).
* `Dynamics.z1WordCylinder`, `Dynamics.IsBlockingWord`, `Dynamics.AdmitsBlockingWord`,
  `Dynamics.kurka_slidingBlockCode_tfae`, `Dynamics.kurka_twoSidedCA_tfae`: 1D blocking words and
  Kurka's classification theorem.
* `Dynamics.zdRectCylinder`, `Dynamics.IsBlockingZdPattern`, `Dynamics.AdmitsBlockingZdPattern`,
  `Dynamics.IsFullyBlockingZdPattern`, `Dynamics.admitsBlockingZdPattern_of_not_isSensitive`,
  `Dynamics.isAlmostEquicontinuous_of_isFullyBlockingZdPattern`: multidimensional blocking patterns
  and Burkhead's theorem.
* `Dynamics.isSensitiveWith_half_twoSidedShift_bool`, `Dynamics.orRightCA`,
  `Dynamics.isAlmostEquicontinuous_orRightCA`,
  `Dynamics.not_isEquicontinuousAt_orRightCA_const_false`, `Dynamics.orDiagZdCA`: concrete
  non-vacuity and separation witnesses on `Bool`.

## References

* Ait Sadi Nassima, Chemlal Rezki, *Dynamical Properties of A Cellular Automaton Model of
  Language Shift in Algeria*, arXiv:2304.01229 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open SymbolicDynamics.FullShift

/-! ### 1. Discrete-time equicontinuity, almost equicontinuity, and sensitivity -/

section EquicontinuityDefs

variable {X : Type*} [UniformSpace X]

/-- Pointwise equicontinuity of the forward-iterate family `n ↦ F^[n]` of `F : X → X` at `x : X`. -/
def IsEquicontinuousAt (F : X → X) (x : X) : Prop := EquicontinuousAt (fun n : ℕ ↦ F^[n]) x

theorem isEquicontinuousAt_def (F : X → X) (x : X) :
    IsEquicontinuousAt F x = EquicontinuousAt (fun n : ℕ ↦ F^[n]) x := rfl

@[simp, grind =] theorem isEquicontinuousAt_iff {F : X → X} {x : X} :
    IsEquicontinuousAt F x ↔ EquicontinuousAt (fun n : ℕ ↦ F^[n]) x := Iff.rfl

/-- The set of equicontinuity points of `F : X → X`. -/
def equicontinuityPoints (F : X → X) : Set X := {x : X | IsEquicontinuousAt F x}

theorem equicontinuityPoints_def (F : X → X) :
    equicontinuityPoints F = {x : X | IsEquicontinuousAt F x} := rfl

@[simp, grind =] theorem mem_equicontinuityPoints_iff {F : X → X} {x : X} :
    x ∈ equicontinuityPoints F ↔ IsEquicontinuousAt F x := Iff.rfl

/-- Global discrete-time equicontinuity of `F : X → X` at every point of `X`. -/
def IsEquicontinuousIter (F : X → X) : Prop := ∀ x : X, IsEquicontinuousAt F x

theorem isEquicontinuousIter_def (F : X → X) :
    IsEquicontinuousIter F = ∀ x : X, IsEquicontinuousAt F x := rfl

@[simp, grind =] theorem isEquicontinuousIter_iff {F : X → X} :
    IsEquicontinuousIter F ↔ ∀ x : X, IsEquicontinuousAt F x := Iff.rfl

/-- `IsEquicontinuousIter F` is equivalent to `Equicontinuous (fun n : ℕ ↦ F^[n])`. -/
theorem isEquicontinuousIter_iff_equicontinuous {F : X → X} :
    IsEquicontinuousIter F ↔ Equicontinuous (fun n : ℕ ↦ F^[n]) := Iff.rfl

/-- `IsEquicontinuousIter F` holds iff `equicontinuityPoints F = Set.univ`. -/
theorem isEquicontinuousIter_iff_equicontinuityPoints_eq_univ {F : X → X} :
    IsEquicontinuousIter F ↔ equicontinuityPoints F = Set.univ := by
  simp only [isEquicontinuousIter_iff, Set.eq_univ_iff_forall, mem_equicontinuityPoints_iff]

/-- `F : X → X` is *almost equicontinuous* if `equicontinuityPoints F` is residual in `X`. -/
def IsAlmostEquicontinuous (F : X → X) : Prop := equicontinuityPoints F ∈ residual X

theorem isAlmostEquicontinuous_def (F : X → X) :
    IsAlmostEquicontinuous F = (equicontinuityPoints F ∈ residual X) := rfl

@[simp, grind =] theorem isAlmostEquicontinuous_iff {F : X → X} :
    IsAlmostEquicontinuous F ↔ equicontinuityPoints F ∈ residual X := Iff.rfl

/-- Every globally equicontinuous discrete-time system is almost equicontinuous. -/
theorem IsEquicontinuousIter.isAlmostEquicontinuous {F : X → X} (h : IsEquicontinuousIter F) :
    IsAlmostEquicontinuous F := by
  rw [isAlmostEquicontinuous_iff, isEquicontinuousIter_iff_equicontinuityPoints_eq_univ.mp h]
  exact Filter.univ_mem

/-- Characterization of `IsAlmostEquicontinuous F` via a countable intersection of dense open sets
contained in `equicontinuityPoints F`. -/
theorem isAlmostEquicontinuous_iff_exists_iInter_dense_isOpen {F : X → X} :
    IsAlmostEquicontinuous F ↔
      ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧
        (⋂ n, U n) ⊆ equicontinuityPoints F := by
  rw [isAlmostEquicontinuous_iff, mem_residual_iff]
  refine ⟨fun ⟨S, hOpen, hDense, hCount, hSub⟩ ↦ ?_, fun ⟨U, hU, hSub⟩ ↦ ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨isOpen_univ, dense_univ⟩,
        by simpa only [Set.sInter_empty, Set.iInter_univ] using hSub⟩
    · obtain ⟨U, rfl⟩ := hCount.exists_eq_range hS
      exact ⟨U, fun n ↦ ⟨hOpen _ (Set.mem_range_self n), hDense _ (Set.mem_range_self n)⟩,
        by rwa [← Set.sInter_range]⟩
  · exact ⟨Set.range U, Set.forall_mem_range.mpr fun n ↦ (hU n).1,
      Set.forall_mem_range.mpr fun n ↦ (hU n).2, Set.countable_range U, by rwa [Set.sInter_range]⟩

end EquicontinuityDefs

section SensitivityAndMetricEquicontinuity

variable {X : Type*} [PseudoMetricSpace X]

/-- Metric characterization of `IsEquicontinuousAt F x`. -/
theorem isEquicontinuousAt_iff_dist {F : X → X} {x : X} :
    IsEquicontinuousAt F x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → ∀ n : ℕ, dist (F^[n] x) (F^[n] y) < ε := by
  rw [isEquicontinuousAt_iff, Metric.equicontinuousAt_iff]; simp_rw [dist_comm _ x]

/-- Every sensitive dynamical system has no equicontinuity points. -/
theorem IsSensitive.equicontinuityPoints_eq_empty {F : X → X} (h : IsSensitive F) :
    equicontinuityPoints F = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  obtain ⟨ε, hε, hsens⟩ := h
  obtain ⟨δ, hδ, heq⟩ := (isEquicontinuousAt_iff_dist.mp hx) ε hε
  obtain ⟨y, hyδ, n, hyn⟩ := hsens x δ hδ
  rw [dist_comm] at hyδ
  exact hyn.not_gt (heq y hyδ n)

/-- On a nonempty Baire pseudometric space, an almost equicontinuous map cannot be sensitive. -/
theorem IsAlmostEquicontinuous.not_isSensitive [BaireSpace X] [Nonempty X] {F : X → X}
    (h : IsAlmostEquicontinuous F) : ¬ IsSensitive F := by
  intro hsens
  obtain ⟨U, hU, hSub⟩ := isAlmostEquicontinuous_iff_exists_iInter_dense_isOpen.mp h
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen_nat (fun n ↦ (hU n).1) (fun n ↦ (hU n).2)).nonempty
  have hmem : x ∈ equicontinuityPoints F := hSub hx
  rw [hsens.equicontinuityPoints_eq_empty] at hmem; exact hmem

end SensitivityAndMetricEquicontinuity

/-! ### 2. Chebyshev shift ultrametrics and product-topology properties -/

section BoxFiltrationEngine

variable {G A : Type*}

private lemma exists_mem_box_ne {B : ℕ → Finset G} (hexh : ∀ g, ∃ r, g ∈ B r)
    {x y : G → A} (h : x ≠ y) : ∃ r : ℕ, ∃ u ∈ B r, x u ≠ y u :=
  let ⟨g, hg⟩ := Function.ne_iff.mp h; let ⟨r, hr⟩ := hexh g; ⟨r, g, hr, hg⟩

private noncomputable def boxFirstDiff (B : ℕ → Finset G) (hexh : ∀ g, ∃ r, g ∈ B r)
    (x y : G → A) : ℕ :=
  @dite _ (x ≠ y) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) (exists_mem_box_ne hexh h)) (fun _ ↦ 0)

private lemma exists_mem_boxFirstDiff_ne {B : ℕ → Finset G} (hexh : ∀ g, ∃ r, g ∈ B r)
    {x y : G → A} (h : x ≠ y) : ∃ u ∈ B (boxFirstDiff B hexh x y), x u ≠ y u := by
  unfold boxFirstDiff; rw [dite_eq_left h]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_mem_box_ne hexh h)

private lemma apply_eq_of_lt_boxFirstDiff {B : ℕ → Finset G} (hexh : ∀ g, ∃ r, g ∈ B r)
    {x y : G → A} {r : ℕ} (hr : r < boxFirstDiff B hexh x y) {u : G} (hu : u ∈ B r) :
    x u = y u := by
  by_cases h : x = y
  · rw [h]
  · unfold boxFirstDiff at hr; rw [dite_eq_left h] at hr
    have hmin := @Nat.find_min _ (Classical.decPred _) (exists_mem_box_ne hexh h) r hr
    push Not at hmin; exact hmin u hu

private lemma boxFirstDiff_le_of_ne {B : ℕ → Finset G} (hexh : ∀ g, ∃ r, g ∈ B r)
    {x y : G → A} {r : ℕ} {u : G} (hu : u ∈ B r) (hne : x u ≠ y u) :
    boxFirstDiff B hexh x y ≤ r := by
  have hxy : x ≠ y := fun h ↦ hne (congrFun h u)
  unfold boxFirstDiff; rw [dite_eq_left hxy]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_mem_box_ne hexh hxy) r ⟨u, hu, hne⟩

private lemma boxFirstDiff_comm (B : ℕ → Finset G) (hexh : ∀ g, ∃ r, g ∈ B r) (x y : G → A) :
    boxFirstDiff B hexh x y = boxFirstDiff B hexh y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · refine le_antisymm ?_ ?_
    · obtain ⟨u, hu, hne⟩ := exists_mem_boxFirstDiff_ne hexh h.symm
      exact boxFirstDiff_le_of_ne hexh hu hne.symm
    · obtain ⟨u, hu, hne⟩ := exists_mem_boxFirstDiff_ne hexh h
      exact boxFirstDiff_le_of_ne hexh hu hne.symm

private noncomputable def boxDist (B : ℕ → Finset G) (hexh : ∀ g, ∃ r, g ∈ B r)
    (x y : G → A) : ℝ :=
  @ite _ (x ≠ y) (Classical.propDecidable _) ((2 : ℝ) ^ (-(boxFirstDiff B hexh x y : ℤ))) 0

private lemma boxDist_self (B : ℕ → Finset G) (hexh : ∀ g, ∃ r, g ∈ B r) (x : G → A) :
    boxDist B hexh x x = 0 := by unfold boxDist; exact ite_eq_right (not_not.mpr rfl)

private lemma boxDist_eq_inv_two_pow_of_ne {B : ℕ → Finset G} (hexh : ∀ g, ∃ r, g ∈ B r)
    {x y : G → A} (h : x ≠ y) : boxDist B hexh x y = (1 / 2 : ℝ) ^ boxFirstDiff B hexh x y := by
  unfold boxDist; rw [ite_eq_left h, zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma boxDist_comm (B : ℕ → Finset G) (hexh : ∀ g, ∃ r, g ∈ B r) (x y : G → A) :
    boxDist B hexh x y = boxDist B hexh y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [boxDist_eq_inv_two_pow_of_ne hexh h, boxDist_eq_inv_two_pow_of_ne hexh h.symm,
      boxFirstDiff_comm]

private lemma boxDist_nonneg (B : ℕ → Finset G) (hexh : ∀ g, ∃ r, g ∈ B r) (x y : G → A) :
    0 ≤ boxDist B hexh x y := by
  rcases eq_or_ne x y with rfl | h
  · rw [boxDist_self]
  · rw [boxDist_eq_inv_two_pow_of_ne hexh h]; positivity

private lemma boxDist_le_one (B : ℕ → Finset G) (hexh : ∀ g, ∃ r, g ∈ B r) (x y : G → A) :
    boxDist B hexh x y ≤ 1 := by
  rcases eq_or_ne x y with rfl | h
  · rw [boxDist_self]; norm_num
  · rw [boxDist_eq_inv_two_pow_of_ne hexh h]; exact pow_le_one₀ (by positivity) (by norm_num)

private lemma boxDist_eq_zero_iff {B : ℕ → Finset G} (hexh : ∀ g, ∃ r, g ∈ B r) {x y : G → A} :
    boxDist B hexh x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ boxDist_self B hexh x⟩
  rw [boxDist_eq_inv_two_pow_of_ne hexh hne] at h0
  exact (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ boxFirstDiff B hexh x y).ne' h0

private lemma boxDist_triangle_max {B : ℕ → Finset G} (hexh : ∀ g, ∃ r, g ∈ B r)
    (x y z : G → A) : boxDist B hexh x z ≤ max (boxDist B hexh x y) (boxDist B hexh y z) := by
  rcases eq_or_ne x z with rfl | hxz
  · rw [boxDist_self]; exact le_max_of_le_left (boxDist_nonneg B hexh x y)
  · obtain ⟨u, hu, hne⟩ := exists_mem_boxFirstDiff_ne hexh hxz
    by_cases hxy_u : x u = y u
    · have hyz_u : y u ≠ z u := fun hyz ↦ hne (hxy_u.trans hyz)
      rw [boxDist_eq_inv_two_pow_of_ne hexh hxz,
        boxDist_eq_inv_two_pow_of_ne hexh (fun h ↦ hyz_u (congrFun h u))]
      exact le_max_of_le_right
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (boxFirstDiff_le_of_ne hexh hu hyz_u))
    · rw [boxDist_eq_inv_two_pow_of_ne hexh hxz,
        boxDist_eq_inv_two_pow_of_ne hexh (fun h ↦ hxy_u (congrFun h u))]
      exact le_max_of_le_left
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (boxFirstDiff_le_of_ne hexh hu hxy_u))

private lemma boxDist_triangle {B : ℕ → Finset G} (hexh : ∀ g, ∃ r, g ∈ B r) (x y z : G → A) :
    boxDist B hexh x z ≤ boxDist B hexh x y + boxDist B hexh y z :=
  (boxDist_triangle_max hexh x y z).trans
    (max_le_add_of_nonneg (boxDist_nonneg B hexh x y) (boxDist_nonneg B hexh y z))

private lemma boxDist_lt_inv_two_pow_iff {B : ℕ → Finset G} (hmono : Monotone B)
    (hexh : ∀ g, ∃ r, g ∈ B r) {x y : G → A} {r : ℕ} :
    boxDist B hexh x y < (1 / 2 : ℝ) ^ r ↔ ∀ u ∈ B r, x u = y u := by
  rcases eq_or_ne x y with rfl | h
  · rw [boxDist_self]; exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ by positivity⟩
  · rw [boxDist_eq_inv_two_pow_of_ne hexh h,
      pow_lt_pow_iff_right_of_lt_one₀ (by positivity) (by norm_num)]
    refine ⟨fun hr u hu ↦ apply_eq_of_lt_boxFirstDiff hexh hr hu, fun hagree ↦ ?_⟩
    by_contra! hle
    obtain ⟨u, hu, hne⟩ := exists_mem_boxFirstDiff_ne hexh h
    exact hne (hagree u (hmono hle hu))

private lemma isOpen_iff_boxDist [TopologicalSpace A] [DiscreteTopology A] {B : ℕ → Finset G}
    (hmono : Monotone B) (hexh : ∀ g, ∃ r, g ∈ B r) (s : Set (G → A)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, boxDist B hexh x y < ε → y ∈ s := by
  let R : G → ℕ := fun g ↦ (hexh g).choose
  have hR : ∀ g, g ∈ B (R g) := fun g ↦ (hexh g).choose_spec
  refine ⟨fun hs x hx ↦ ?_, fun h ↦ isOpen_pi_iff.mpr fun x hx ↦ ?_⟩
  · obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hs x hx
    refine ⟨(1 / 2 : ℝ) ^ (I.sup R), by positivity, fun y hy ↦ hsub fun g hg ↦ ?_⟩
    have hxy := (boxDist_lt_inv_two_pow_iff hmono hexh).mp hy g
      (hmono (Finset.le_sup (f := R) (Finset.mem_coe.mp hg)) (hR g))
    rw [← hxy]; exact (hu g hg).2
  · obtain ⟨ε, hε, hball⟩ := h x hx
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨B r, fun g ↦ {x g}, fun g _ ↦ ⟨isOpen_discrete _, rfl⟩, fun y hy ↦ hball y ?_⟩
    refine ((boxDist_lt_inv_two_pow_iff hmono hexh).mpr fun g hg ↦ ?_).trans hr
    exact (Set.mem_singleton_iff.mp (hy g (Finset.mem_coe.mpr hg))).symm

end BoxFiltrationEngine

section ZdChebyshevMetric

/-- The Chebyshev sup-norm `max_d |u d|` on `Fin D → ℤ` (equal to `0` when `D = 0`). -/
def zdSupNorm {D : ℕ} (u : Fin D → ℤ) : ℕ := Finset.univ.sup fun d ↦ (u d).natAbs

theorem zdSupNorm_def {D : ℕ} (u : Fin D → ℤ) :
    zdSupNorm u = Finset.univ.sup fun d ↦ (u d).natAbs := rfl

/-- The centered `D`-dimensional Chebyshev cube `[-r, r]^D` in `Fin D → ℤ`. -/
def zdBox (D r : ℕ) : Finset (Fin D → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(r : ℤ)) r

theorem zdBox_def (D r : ℕ) :
    zdBox D r = Fintype.piFinset fun _ ↦ Finset.Icc (-(r : ℤ)) r := rfl

@[simp, grind =] theorem mem_zdBox_iff {D r : ℕ} {u : Fin D → ℤ} :
    u ∈ zdBox D r ↔ ∀ d, |u d| ≤ (r : ℤ) := by
  simp only [zdBox_def, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- A vector `u : Fin D → ℤ` belongs to `zdBox D r` iff `zdSupNorm u ≤ r`. -/
theorem mem_zdBox_iff_zdSupNorm_le {D r : ℕ} {u : Fin D → ℤ} :
    u ∈ zdBox D r ↔ zdSupNorm u ≤ r := by
  rw [mem_zdBox_iff, zdSupNorm_def, Finset.sup_le_iff]
  exact forall_congr' fun d ↦ by simp only [Finset.mem_univ, forall_true_left, abs_le]; omega

/-- The origin `0 : Fin D → ℤ` belongs to `zdBox D r` for every `D, r : ℕ`. -/
theorem zero_mem_zdBox (D r : ℕ) : (0 : Fin D → ℤ) ∈ zdBox D r := by rw [mem_zdBox_iff]; simp

/-- Monotonicity of `zdBox D r` in the radius `r`. -/
theorem zdBox_mono {D r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : zdBox D r₁ ⊆ zdBox D r₂ := fun _ hu ↦
  mem_zdBox_iff_zdSupNorm_le.mpr ((mem_zdBox_iff_zdSupNorm_le.mp hu).trans h)

/-- Every finite subset of `Fin D → ℤ` is contained in `zdBox D r` for some `r : ℕ`. -/
theorem exists_subset_zdBox {D : ℕ} (S : Finset (Fin D → ℤ)) : ∃ r : ℕ, S ⊆ zdBox D r :=
  ⟨S.sup zdSupNorm, fun _ hu ↦ mem_zdBox_iff_zdSupNorm_le.mpr (Finset.le_sup hu)⟩

private lemma exists_mem_zdBox {D : ℕ} (u : Fin D → ℤ) : ∃ r : ℕ, u ∈ zdBox D r :=
  ⟨zdSupNorm u, mem_zdBox_iff_zdSupNorm_le.mpr le_rfl⟩

variable {D : ℕ} {A : Type*}

/-- Smallest Chebyshev radius `r : ℕ` on which `x ≠ y` in `(Fin D → ℤ) → A` disagree inside
`zdBox D r` (and `0` when `x = y`). -/
noncomputable def zdFirstDiffRadius (x y : (Fin D → ℤ) → A) : ℕ :=
  @dite _ (x ≠ y) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _)
      (show ∃ r : ℕ, ∃ u ∈ zdBox D r, x u ≠ y u from
        let ⟨u, hu⟩ := Function.ne_iff.mp h
        ⟨zdSupNorm u, u, mem_zdBox_iff_zdSupNorm_le.mpr le_rfl, hu⟩))
    (fun _ ↦ 0)

/-- Chebyshev shift ultrametric distance on `(Fin D → ℤ) → A`. -/
noncomputable def zdChebyshevDist (x y : (Fin D → ℤ) → A) : ℝ :=
  @ite _ (x ≠ y) (Classical.propDecidable _) ((2 : ℝ) ^ (-(zdFirstDiffRadius x y : ℤ))) 0

theorem zdChebyshevDist_def (x y : (Fin D → ℤ) → A) :
    zdChebyshevDist x y =
      @ite _ (x ≠ y) (Classical.propDecidable _) ((2 : ℝ) ^ (-(zdFirstDiffRadius x y : ℤ))) 0 :=
  rfl

@[simp, grind =] theorem zdChebyshevDist_self (x : (Fin D → ℤ) → A) : zdChebyshevDist x x = 0 :=
  boxDist_self (zdBox D) exists_mem_zdBox x

theorem zdChebyshevDist_comm (x y : (Fin D → ℤ) → A) : zdChebyshevDist x y = zdChebyshevDist y x :=
  boxDist_comm (zdBox D) exists_mem_zdBox x y

theorem zdChebyshevDist_nonneg (x y : (Fin D → ℤ) → A) : 0 ≤ zdChebyshevDist x y :=
  boxDist_nonneg (zdBox D) exists_mem_zdBox x y

theorem zdChebyshevDist_le_one (x y : (Fin D → ℤ) → A) : zdChebyshevDist x y ≤ 1 :=
  boxDist_le_one (zdBox D) exists_mem_zdBox x y

theorem zdChebyshevDist_eq_inv_two_pow_of_ne {x y : (Fin D → ℤ) → A} (h : x ≠ y) :
    zdChebyshevDist x y = (1 / 2 : ℝ) ^ zdFirstDiffRadius x y :=
  boxDist_eq_inv_two_pow_of_ne exists_mem_zdBox h

theorem zdChebyshevDist_triangle_max (x y z : (Fin D → ℤ) → A) :
    zdChebyshevDist x z ≤ max (zdChebyshevDist x y) (zdChebyshevDist y z) :=
  boxDist_triangle_max exists_mem_zdBox x y z

@[simp, grind =] theorem zdChebyshevDist_eq_zero_iff {x y : (Fin D → ℤ) → A} :
    zdChebyshevDist x y = 0 ↔ x = y := boxDist_eq_zero_iff exists_mem_zdBox

theorem zdChebyshevDist_lt_inv_two_pow_iff {x y : (Fin D → ℤ) → A} {r : ℕ} :
    zdChebyshevDist x y < (1 / 2 : ℝ) ^ r ↔ ∀ u ∈ zdBox D r, x u = y u :=
  boxDist_lt_inv_two_pow_iff (fun _ _ h ↦ zdBox_mono h) exists_mem_zdBox

/-- Chebyshev shift metric space on `(Fin D → ℤ) → A` over a discrete alphabet `A`, whose
underlying topology is definitionally equal to `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def zdShiftMetricSpace (D : ℕ) (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace ((Fin D → ℤ) → A) :=
  MetricSpace.ofDistTopology zdChebyshevDist zdChebyshevDist_self zdChebyshevDist_comm
    (by exact boxDist_triangle exists_mem_zdBox)
    (by exact isOpen_iff_boxDist (fun _ _ h ↦ zdBox_mono h) exists_mem_zdBox)
    (fun _ _ h ↦ zdChebyshevDist_eq_zero_iff.mp h)

/-- Over a finite discrete uniform alphabet `A`, the uniformity of `zdShiftMetricSpace D A`
equals `Pi.uniformSpace`. -/
theorem zdShiftMetricSpace_toUniformSpace_eq (D : ℕ) (A : Type*) [UniformSpace A]
    [DiscreteTopology A] [Finite A] :
    (zdShiftMetricSpace D A).toUniformSpace = Pi.uniformSpace (fun _ : Fin D → ℤ ↦ A) :=
  unique_uniformity_of_compact rfl rfl

section ZdShiftMetricAPI
variable [TopologicalSpace A] [DiscreteTopology A]
attribute [local instance] zdShiftMetricSpace
theorem zdShiftMetricSpace_dist_eq (x y : (Fin D → ℤ) → A) : dist x y = zdChebyshevDist x y := rfl

theorem zdShiftMetricSpace_dist_lt_inv_two_pow_iff {x y : (Fin D → ℤ) → A} {r : ℕ} :
    dist x y < (1 / 2 : ℝ) ^ r ↔ ∀ u ∈ zdBox D r, x u = y u := zdChebyshevDist_lt_inv_two_pow_iff
end ZdShiftMetricAPI

end ZdChebyshevMetric

section Z1ChebyshevMetric

private lemma z1Box_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    Finset.Icc (-(r₁ : ℤ)) r₁ ⊆ Finset.Icc (-(r₂ : ℤ)) r₂ := fun _ hi ↦ by
  rw [Finset.mem_Icc] at hi ⊢; omega

private lemma exists_mem_z1Box (i : ℤ) : ∃ r : ℕ, i ∈ Finset.Icc (-(r : ℤ)) r :=
  ⟨i.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

variable {A : Type*}

/-- Smallest symmetric radius `r : ℕ` on which `x ≠ y` in `ℤ → A` disagree inside `[-r, r]`. -/
noncomputable def z1FirstDiffRadius (x y : ℤ → A) : ℕ :=
  @dite _ (x ≠ y) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _)
      (show ∃ r : ℕ, ∃ i ∈ Finset.Icc (-(r : ℤ)) r, x i ≠ y i from
        let ⟨i, hi⟩ := Function.ne_iff.mp h
        ⟨i.natAbs, i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hi⟩))
    (fun _ ↦ 0)

/-- One-dimensional Chebyshev shift ultrametric distance on `ℤ → A`. -/
noncomputable def z1ChebyshevDist (x y : ℤ → A) : ℝ :=
  @ite _ (x ≠ y) (Classical.propDecidable _) ((2 : ℝ) ^ (-(z1FirstDiffRadius x y : ℤ))) 0

theorem z1ChebyshevDist_def (x y : ℤ → A) :
    z1ChebyshevDist x y =
      @ite _ (x ≠ y) (Classical.propDecidable _) ((2 : ℝ) ^ (-(z1FirstDiffRadius x y : ℤ))) 0 :=
  rfl

@[simp, grind =] theorem z1ChebyshevDist_self (x : ℤ → A) : z1ChebyshevDist x x = 0 :=
  boxDist_self _ exists_mem_z1Box x

theorem z1ChebyshevDist_comm (x y : ℤ → A) : z1ChebyshevDist x y = z1ChebyshevDist y x :=
  boxDist_comm _ exists_mem_z1Box x y

theorem z1ChebyshevDist_nonneg (x y : ℤ → A) : 0 ≤ z1ChebyshevDist x y :=
  boxDist_nonneg _ exists_mem_z1Box x y

theorem z1ChebyshevDist_le_one (x y : ℤ → A) : z1ChebyshevDist x y ≤ 1 :=
  boxDist_le_one _ exists_mem_z1Box x y

theorem z1ChebyshevDist_eq_inv_two_pow_of_ne {x y : ℤ → A} (h : x ≠ y) :
    z1ChebyshevDist x y = (1 / 2 : ℝ) ^ z1FirstDiffRadius x y :=
  boxDist_eq_inv_two_pow_of_ne exists_mem_z1Box h

theorem z1ChebyshevDist_triangle_max (x y z : ℤ → A) :
    z1ChebyshevDist x z ≤ max (z1ChebyshevDist x y) (z1ChebyshevDist y z) :=
  boxDist_triangle_max exists_mem_z1Box x y z

@[simp, grind =] theorem z1ChebyshevDist_eq_zero_iff {x y : ℤ → A} :
    z1ChebyshevDist x y = 0 ↔ x = y := boxDist_eq_zero_iff exists_mem_z1Box

theorem z1ChebyshevDist_lt_inv_two_pow_iff {x y : ℤ → A} {r : ℕ} :
    z1ChebyshevDist x y < (1 / 2 : ℝ) ^ r ↔ ∀ i ∈ Finset.Icc (-(r : ℤ)) r, x i = y i :=
  boxDist_lt_inv_two_pow_iff (fun _ _ h ↦ z1Box_mono h) exists_mem_z1Box

/-- One-dimensional Chebyshev shift metric space on `ℤ → A` over a discrete alphabet `A`, whose
underlying topology is definitionally equal to `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def z1ShiftMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace (ℤ → A) :=
  MetricSpace.ofDistTopology z1ChebyshevDist z1ChebyshevDist_self z1ChebyshevDist_comm
    (by exact boxDist_triangle exists_mem_z1Box)
    (by exact isOpen_iff_boxDist (fun _ _ h ↦ z1Box_mono h) exists_mem_z1Box)
    (fun _ _ h ↦ z1ChebyshevDist_eq_zero_iff.mp h)

/-- Over a finite discrete uniform alphabet `A`, the uniformity of `z1ShiftMetricSpace A` equals
`Pi.uniformSpace`. -/
theorem z1ShiftMetricSpace_toUniformSpace_eq (A : Type*) [UniformSpace A] [DiscreteTopology A]
    [Finite A] : (z1ShiftMetricSpace A).toUniformSpace = Pi.uniformSpace (fun _ : ℤ ↦ A) :=
  unique_uniformity_of_compact rfl rfl

section Z1ShiftMetricAPI
variable [TopologicalSpace A] [DiscreteTopology A]
attribute [local instance] z1ShiftMetricSpace
theorem z1ShiftMetricSpace_dist_eq (x y : ℤ → A) : dist x y = z1ChebyshevDist x y := rfl

theorem z1ShiftMetricSpace_dist_lt_inv_two_pow_iff {x y : ℤ → A} {r : ℕ} :
    dist x y < (1 / 2 : ℝ) ^ r ↔ ∀ i ∈ Finset.Icc (-(r : ℤ)) r, x i = y i :=
  z1ChebyshevDist_lt_inv_two_pow_iff
end Z1ShiftMetricAPI

end Z1ChebyshevMetric

section Z2ChebyshevMetric

private lemma exists_mem_z2Box (p : ℤ × ℤ) : ∃ r : ℕ, p ∈ z2Box r :=
  ⟨max p.1.natAbs p.2.natAbs, mem_z2Box_iff_max_natAbs.mpr le_rfl⟩

variable {A : Type*}

/-- Smallest Chebyshev radius `r : ℕ` on which `x ≠ y` in `(ℤ × ℤ) → A` disagree inside `z2Box r`.
-/
noncomputable def z2FirstDiffRadius (x y : (ℤ × ℤ) → A) : ℕ :=
  @dite _ (x ≠ y) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _)
      (show ∃ r : ℕ, ∃ p ∈ z2Box r, x p ≠ y p from
        let ⟨p, hp⟩ := Function.ne_iff.mp h
        ⟨max p.1.natAbs p.2.natAbs, p, mem_z2Box_iff_max_natAbs.mpr le_rfl, hp⟩))
    (fun _ ↦ 0)

/-- Two-dimensional Chebyshev shift ultrametric distance on `(ℤ × ℤ) → A`. -/
noncomputable def z2ChebyshevDist (x y : (ℤ × ℤ) → A) : ℝ :=
  @ite _ (x ≠ y) (Classical.propDecidable _) ((2 : ℝ) ^ (-(z2FirstDiffRadius x y : ℤ))) 0

theorem z2ChebyshevDist_def (x y : (ℤ × ℤ) → A) :
    z2ChebyshevDist x y =
      @ite _ (x ≠ y) (Classical.propDecidable _) ((2 : ℝ) ^ (-(z2FirstDiffRadius x y : ℤ))) 0 :=
  rfl

@[simp, grind =] theorem z2ChebyshevDist_self (x : (ℤ × ℤ) → A) : z2ChebyshevDist x x = 0 :=
  boxDist_self _ exists_mem_z2Box x

theorem z2ChebyshevDist_comm (x y : (ℤ × ℤ) → A) : z2ChebyshevDist x y = z2ChebyshevDist y x :=
  boxDist_comm _ exists_mem_z2Box x y

theorem z2ChebyshevDist_nonneg (x y : (ℤ × ℤ) → A) : 0 ≤ z2ChebyshevDist x y :=
  boxDist_nonneg _ exists_mem_z2Box x y

theorem z2ChebyshevDist_le_one (x y : (ℤ × ℤ) → A) : z2ChebyshevDist x y ≤ 1 :=
  boxDist_le_one _ exists_mem_z2Box x y

theorem z2ChebyshevDist_eq_inv_two_pow_of_ne {x y : (ℤ × ℤ) → A} (h : x ≠ y) :
    z2ChebyshevDist x y = (1 / 2 : ℝ) ^ z2FirstDiffRadius x y :=
  boxDist_eq_inv_two_pow_of_ne exists_mem_z2Box h

theorem z2ChebyshevDist_triangle_max (x y z : (ℤ × ℤ) → A) :
    z2ChebyshevDist x z ≤ max (z2ChebyshevDist x y) (z2ChebyshevDist y z) :=
  boxDist_triangle_max exists_mem_z2Box x y z

@[simp, grind =] theorem z2ChebyshevDist_eq_zero_iff {x y : (ℤ × ℤ) → A} :
    z2ChebyshevDist x y = 0 ↔ x = y := boxDist_eq_zero_iff exists_mem_z2Box

theorem z2ChebyshevDist_lt_inv_two_pow_iff {x y : (ℤ × ℤ) → A} {r : ℕ} :
    z2ChebyshevDist x y < (1 / 2 : ℝ) ^ r ↔ ∀ p ∈ z2Box r, x p = y p :=
  boxDist_lt_inv_two_pow_iff (fun _ _ h ↦ z2Box_mono h) exists_mem_z2Box

theorem z2ChebyshevDist_lt_inv_two_pow_iff_max_natAbs {x y : (ℤ × ℤ) → A} {r : ℕ} :
    z2ChebyshevDist x y < (1 / 2 : ℝ) ^ r ↔
      ∀ p : ℤ × ℤ, max p.1.natAbs p.2.natAbs ≤ r → x p = y p := by
  simp_rw [z2ChebyshevDist_lt_inv_two_pow_iff, mem_z2Box_iff_max_natAbs]

/-- Two-dimensional Chebyshev shift metric space on `(ℤ × ℤ) → A` over a discrete alphabet `A`,
whose underlying topology is definitionally equal to `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def z2ShiftMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace ((ℤ × ℤ) → A) :=
  MetricSpace.ofDistTopology z2ChebyshevDist z2ChebyshevDist_self z2ChebyshevDist_comm
    (by exact boxDist_triangle exists_mem_z2Box)
    (by exact isOpen_iff_boxDist (fun _ _ h ↦ z2Box_mono h) exists_mem_z2Box)
    (fun _ _ h ↦ z2ChebyshevDist_eq_zero_iff.mp h)

/-- Over a finite discrete uniform alphabet `A`, the uniformity of `z2ShiftMetricSpace A` equals
`Pi.uniformSpace`. -/
theorem z2ShiftMetricSpace_toUniformSpace_eq (A : Type*) [UniformSpace A] [DiscreteTopology A]
    [Finite A] : (z2ShiftMetricSpace A).toUniformSpace = Pi.uniformSpace (fun _ : ℤ × ℤ ↦ A) :=
  unique_uniformity_of_compact rfl rfl

section Z2ShiftMetricAPI
variable [TopologicalSpace A] [DiscreteTopology A]
attribute [local instance] z2ShiftMetricSpace
theorem z2ShiftMetricSpace_dist_eq (x y : (ℤ × ℤ) → A) : dist x y = z2ChebyshevDist x y := rfl

theorem z2ShiftMetricSpace_dist_lt_inv_two_pow_iff {x y : (ℤ × ℤ) → A} {r : ℕ} :
    dist x y < (1 / 2 : ℝ) ^ r ↔ ∀ p ∈ z2Box r, x p = y p := z2ChebyshevDist_lt_inv_two_pow_iff

theorem z2ShiftMetricSpace_dist_lt_inv_two_pow_iff_max_natAbs {x y : (ℤ × ℤ) → A} {r : ℕ} :
    dist x y < (1 / 2 : ℝ) ^ r ↔ ∀ p : ℤ × ℤ, max p.1.natAbs p.2.natAbs ≤ r → x p = y p :=
  z2ChebyshevDist_lt_inv_two_pow_iff_max_natAbs
end Z2ShiftMetricAPI

end Z2ChebyshevMetric

section ConfigSpaceTopology

private lemma perfectSpace_pi_of_infinite {G A : Type*} [Infinite G] [TopologicalSpace A]
    [Nontrivial A] : PerfectSpace (G → A) := by
  classical
  rw [perfectSpace_def, preperfect_iff_nhds]; intro x _ U hU
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hVopen x hxV
  obtain ⟨g₀, hg₀⟩ := Infinite.exists_notMem_finset I
  obtain ⟨b, hb⟩ := exists_ne (x g₀)
  refine ⟨Function.update x g₀ b, ⟨hVU (hpi fun g hg ↦ ?_), Set.mem_univ _⟩, fun h ↦ hb ?_⟩
  · rw [Function.update_of_ne (by rintro rfl; exact hg₀ (Finset.mem_coe.mp hg))]
    exact (hu g hg).2
  · simpa only [Function.update_self] using congrFun h g₀

/-- Over a finite topological alphabet `A`, `(Fin D → ℤ) → A` is compact. -/
theorem compactSpace_zdConfig (D : ℕ) (A : Type*) [TopologicalSpace A] [Finite A] :
    CompactSpace ((Fin D → ℤ) → A) := inferInstance

/-- Over a discrete alphabet `A`, `(Fin D → ℤ) → A` is totally disconnected. -/
theorem totallyDisconnectedSpace_zdConfig (D : ℕ) (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] : TotallyDisconnectedSpace ((Fin D → ℤ) → A) := inferInstance

/-- Whenever `1 ≤ D` and `A` is nontrivial, `(Fin D → ℤ) → A` is a perfect space. -/
theorem perfectSpace_zdConfig {D : ℕ} (hD : 1 ≤ D) (A : Type*) [TopologicalSpace A]
    [Nontrivial A] : PerfectSpace ((Fin D → ℤ) → A) :=
  let _ : Infinite (Fin D → ℤ) :=
    Infinite.of_injective (fun n : ℕ ↦ fun _ : Fin D ↦ (n : ℤ)) fun _ _ h ↦
      Int.ofNat.inj (congrFun h ⟨0, hD⟩)
  perfectSpace_pi_of_infinite

/-- Over a finite topological alphabet `A`, `(ℤ × ℤ) → A` is compact. -/
theorem compactSpace_z2Config (A : Type*) [TopologicalSpace A] [Finite A] :
    CompactSpace ((ℤ × ℤ) → A) := inferInstance

/-- Over a discrete alphabet `A`, `(ℤ × ℤ) → A` is totally disconnected. -/
theorem totallyDisconnectedSpace_z2Config (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    TotallyDisconnectedSpace ((ℤ × ℤ) → A) := inferInstance

/-- Whenever `A` is nontrivial, `(ℤ × ℤ) → A` is a perfect space. -/
theorem perfectSpace_z2Config (A : Type*) [TopologicalSpace A] [Nontrivial A] :
    PerfectSpace ((ℤ × ℤ) → A) := perfectSpace_pi_of_infinite

end ConfigSpaceTopology

/-! ### 3. One-dimensional blocking words and Kurka's classification theorem -/

section BlockingWordsDefs

variable {A : Type*}

/-- Cylinder set in `ℤ → A` of configurations matching `w : Fin k → A` starting at `pos : ℤ`. -/
def z1WordCylinder (pos : ℤ) {k : ℕ} (w : Fin k → A) : Set (ℤ → A) :=
  {x | ∀ j : Fin k, x (pos + j.val) = w j}

theorem z1WordCylinder_def (pos : ℤ) {k : ℕ} (w : Fin k → A) :
    z1WordCylinder pos w = {x | ∀ j : Fin k, x (pos + j.val) = w j} := rfl

@[simp, grind =] theorem mem_z1WordCylinder_iff {pos : ℤ} {k : ℕ} {w : Fin k → A} {x : ℤ → A} :
    x ∈ z1WordCylinder pos w ↔ ∀ j : Fin k, x (pos + j.val) = w j := Iff.rfl

/-- Over a discrete alphabet `A`, every word cylinder `z1WordCylinder pos w` is open in `ℤ → A`. -/
theorem isOpen_z1WordCylinder [TopologicalSpace A] [DiscreteTopology A]
    (pos : ℤ) {k : ℕ} (w : Fin k → A) : IsOpen (z1WordCylinder pos w) := by
  rw [show z1WordCylinder pos w = ⋂ j : Fin k, (fun x : ℤ → A ↦ x (pos + j.val)) ⁻¹' {w j} by
    ext x; simp only [mem_z1WordCylinder_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]]
  exact isOpen_iInter_of_finite fun j ↦ (isOpen_discrete {w j}).preimage (continuous_apply _)

private lemma shift_mem_z1WordCylinder_zero_iff {pos : ℤ} {k : ℕ} {w : Fin k → A} {x : ℤ → A} :
    shift pos x ∈ z1WordCylinder 0 w ↔ x ∈ z1WordCylinder pos w := by
  simp only [mem_z1WordCylinder_iff, shift_apply, zero_add]

/-- A word `w : Fin k → A` is `(r, p)`-blocking for `F : (ℤ → A) → (ℤ → A)` if `p + r ≤ k` and any
two configurations placing `w` at `0` agree on `[p, p + r)` under all forward iterates `F^[n]`. -/
def IsBlockingWord (F : (ℤ → A) → (ℤ → A)) (r p : ℕ) {k : ℕ} (w : Fin k → A) : Prop :=
  p + r ≤ k ∧ ∀ x ∈ z1WordCylinder 0 w, ∀ y ∈ z1WordCylinder 0 w,
    ∀ n : ℕ, ∀ i : ℕ, i < r → F^[n] x (p + i) = F^[n] y (p + i)

theorem isBlockingWord_def (F : (ℤ → A) → (ℤ → A)) (r p : ℕ) {k : ℕ} (w : Fin k → A) :
    IsBlockingWord F r p w = (p + r ≤ k ∧ ∀ x ∈ z1WordCylinder 0 w, ∀ y ∈ z1WordCylinder 0 w,
      ∀ n : ℕ, ∀ i : ℕ, i < r → F^[n] x (p + i) = F^[n] y (p + i)) := rfl

@[simp, grind =] theorem isBlockingWord_iff {F : (ℤ → A) → (ℤ → A)} {r p k : ℕ} {w : Fin k → A} :
    IsBlockingWord F r p w ↔ p + r ≤ k ∧ ∀ x ∈ z1WordCylinder 0 w, ∀ y ∈ z1WordCylinder 0 w,
      ∀ n : ℕ, ∀ i : ℕ, i < r → F^[n] x (p + i) = F^[n] y (p + i) := Iff.rfl

/-- `F : (ℤ → A) → (ℤ → A)` admits an `r`-blocking word if there exist `k ≥ 1`, `w : Fin k → A`,
and `p : ℕ` such that `IsBlockingWord F r p w`. -/
def AdmitsBlockingWord (r : ℕ) (F : (ℤ → A) → (ℤ → A)) : Prop :=
  ∃ (k : ℕ) (w : Fin k → A) (p : ℕ), 1 ≤ k ∧ IsBlockingWord F r p w

theorem admitsBlockingWord_def (r : ℕ) (F : (ℤ → A) → (ℤ → A)) :
    AdmitsBlockingWord r F = ∃ (k : ℕ) (w : Fin k → A) (p : ℕ), 1 ≤ k ∧ IsBlockingWord F r p w :=
  rfl

@[simp, grind =] theorem admitsBlockingWord_iff {r : ℕ} {F : (ℤ → A) → (ℤ → A)} :
    AdmitsBlockingWord r F ↔ ∃ (k : ℕ) (w : Fin k → A) (p : ℕ), 1 ≤ k ∧ IsBlockingWord F r p w :=
  Iff.rfl

end BlockingWordsDefs

section KurkaTheorem

attribute [local instance] z1ShiftMetricSpace

private lemma slidingBlockCode_iterate_shift {G A : Type*} [AddMonoid G] (U : Finset G)
    (f : (U → A) → A) (v : G) (n : ℕ) (x : G → A) :
    (slidingBlockCode U f)^[n] (shift v x) = shift v ((slidingBlockCode U f)^[n] x) :=
  Function.Commute.iterate_left (slidingBlockCode_shift U f v) n x

/-- Every non-sensitive shift-commuting self-map `F : (ℤ → A) → (ℤ → A)` over a nonempty discrete
alphabet admits an `r`-blocking word for every `r : ℕ`. -/
theorem admitsBlockingWord_of_not_isSensitive {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Nonempty A] (r : ℕ) {F : (ℤ → A) → (ℤ → A)}
    (hcomm : ∀ (v : ℤ) (x : ℤ → A), F (shift v x) = shift v (F x))
    (hns : ¬ IsSensitive F) : AdmitsBlockingWord r F := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, fun _ ↦ Classical.arbitrary A, 0, le_rfl, Nat.zero_le 1,
      fun _ _ _ _ _ _ hi ↦ by omega⟩
  · have hns_r : ¬ IsSensitiveWith F ((1 / 2 : ℝ) ^ (r + 1)) :=
      fun h ↦ hns ⟨(1 / 2 : ℝ) ^ (r + 1), h⟩
    rw [isSensitiveWith_iff] at hns_r; push Not at hns_r
    obtain ⟨x₀, δ, hδ, hclose⟩ := hns_r (by positivity)
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    let M : ℕ := max M₀ r
    have hMδ : (1 / 2 : ℝ) ^ M < δ :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left M₀ r)).trans_lt hM₀
    let w : Fin (2 * M + 1) → A := fun j ↦ x₀ (-(M : ℤ) + j.val)
    have hshift_eq : ∀ z ∈ z1WordCylinder 0 w, ∀ n : ℕ, ∀ i : ℕ, i < r →
        F^[n] z ((M : ℤ) + i) = F^[n] x₀ i := fun z hz n i hi ↦ by
      have hdist : dist (shift (M : ℤ) z) x₀ < δ := by
        rw [dist_comm]
        refine (z1ShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr fun u hu ↦ ?_).trans hMδ
        rw [Finset.mem_Icc] at hu
        let j : Fin (2 * M + 1) := ⟨(u + M).toNat, by omega⟩
        have hzj : z j.val = w j := by simpa only [zero_add] using hz j
        have huM : ((u + (M : ℤ)).toNat : ℤ) = u + M := Int.toNat_of_nonneg (by omega)
        simp only [shift_apply, w, j] at hzj ⊢
        rw [show (M : ℤ) + u = u + M by omega, ← huM, hzj]; exact congrArg x₀ (by omega)
      have hlt_r : dist (F^[n] x₀) (F^[n] (shift (M : ℤ) z)) < (1 / 2 : ℝ) ^ r :=
        (hclose (shift (M : ℤ) z) hdist n).trans_lt
          (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self r))
      have hiter := z1ShiftMetricSpace_dist_lt_inv_two_pow_iff.mp
        hlt_r (i : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rwa [Function.Commute.iterate_left (hcomm (M : ℤ)) n z, shift_apply, eq_comm] at hiter
    exact ⟨2 * M + 1, w, M, by omega, ⟨by omega, fun x hx y hy n i hi ↦
      (hshift_eq x hx n i hi).trans (hshift_eq y hy n i hi).symm⟩⟩

private lemma slidingBlockCode_z1_two_walls {A : Type*} {r k p : ℕ} (hr : 1 ≤ r)
    {f : (Finset.Icc (-(r : ℤ)) r → A) → A} {w : Fin k → A}
    (hw : IsBlockingWord (slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f) r p w)
    {a b : ℤ} {x y : ℤ → A} (hxa : x ∈ z1WordCylinder a w) (hya : y ∈ z1WordCylinder a w)
    (hxb : x ∈ z1WordCylinder b w) (hyb : y ∈ z1WordCylinder b w)
    (hxy : ∀ j : ℤ, a + p ≤ j → j < b + p + r → x j = y j) (n : ℕ) :
    ∀ j : ℤ, a + p ≤ j → j < b + p + r →
      (slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f)^[n] x j =
        (slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f)^[n] y j := by
  have hwall : ∀ (c : ℤ), x ∈ z1WordCylinder c w → y ∈ z1WordCylinder c w →
      ∀ (m : ℕ) (j : ℤ), c + p ≤ j → j < c + p + r →
        (slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f)^[m] x j =
          (slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f)^[m] y j := fun c hxc hyc m j hj₁ hj₂ ↦ by
    have hblk := hw.2 (shift c x) (shift_mem_z1WordCylinder_zero_iff.mpr hxc) (shift c y)
      (shift_mem_z1WordCylinder_zero_iff.mpr hyc) m (j - (c + p)).toNat (by omega)
    rw [slidingBlockCode_iterate_shift, slidingBlockCode_iterate_shift, shift_apply,
      shift_apply] at hblk
    rwa [show c + ((p : ℤ) + ((j - (c + p)).toNat : ℤ)) = j by omega] at hblk
  induction n with
  | zero => exact hxy
  | succ n ih =>
    intro j hj₁ hj₂
    by_cases hja : j < a + p + r
    · exact hwall a hxa hya (n + 1) j hj₁ hja
    · by_cases hjb : b + p ≤ j
      · exact hwall b hxb hyb (n + 1) j hjb hj₂
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact slidingBlockCode_apply_congr f fun u hu ↦
          ih (j + u) (by rw [Finset.mem_Icc] at hu; omega) (by rw [Finset.mem_Icc] at hu; omega)

private lemma isAlmostEquicontinuous_of_admitsBlockingWord {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (r : ℕ) (f : (Finset.Icc (-(r : ℤ)) r → A) → A)
    (h : AdmitsBlockingWord r (slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f)) :
    IsAlmostEquicontinuous (slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f) := by
  let F := slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine IsEquicontinuousIter.isAlmostEquicontinuous fun x ↦ isEquicontinuousAt_iff_dist.mpr ?_
    intro ε hε
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨(1 / 2 : ℝ) ^ R, by positivity, fun y hy n ↦
      (z1ShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr ?_).trans hR⟩
    induction n with
    | zero => exact z1ShiftMetricSpace_dist_lt_inv_two_pow_iff.mp hy
    | succ m ih =>
      intro i hi; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine slidingBlockCode_apply_congr f fun u hu ↦ ?_
      rw [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.mem_singleton] at hu
      subst hu; rw [add_zero]; exact ih i hi
  · obtain ⟨k, w, p, hk, hw⟩ := h
    let U : ℕ → Set (ℤ → A) := fun R ↦
      (⋃ a : ℤ, ⋃ (_ : a + k ≤ -(R : ℤ)), z1WordCylinder a w) ∩
        (⋃ b : ℤ, ⋃ (_ : (R : ℤ) + 1 ≤ b), z1WordCylinder b w)
    refine isAlmostEquicontinuous_iff_exists_iInter_dense_isOpen.mpr ⟨U, fun R ↦ ⟨?_, ?_⟩, ?_⟩
    · exact (isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ isOpen_z1WordCylinder a w).inter
        (isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ isOpen_z1WordCylinder b w)
    · rw [dense_iff_inter_open]; intro V hV ⟨x, hx⟩
      obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hV x hx
      let M : ℕ := max (I.sup Int.natAbs) R
      let a : ℤ := -(M : ℤ) - k
      let b : ℤ := (M : ℤ) + 1
      let z : ℤ → A := fun i ↦
        if h₁ : a ≤ i ∧ i < a + k then w ⟨(i - a).toNat, by omega⟩
        else if h₂ : b ≤ i ∧ i < b + k then w ⟨(i - b).toNat, by omega⟩ else x i
      refine ⟨z, hpi fun i hi ↦ ?_, ⟨Set.mem_iUnion₂.mpr ⟨a, by omega, fun j ↦ ?_⟩,
        Set.mem_iUnion₂.mpr ⟨b, by omega, fun j ↦ ?_⟩⟩⟩
      · have hi_abs : i.natAbs ≤ M :=
          (Finset.le_sup (f := Int.natAbs) (Finset.mem_coe.mp hi)).trans (le_max_left _ _)
        dsimp only [z]
        rw [dite_eq_right (by dsimp [a]; omega), dite_eq_right (by dsimp [b]; omega)]
        exact (hu i hi).2
      · dsimp only [z]; rw [dite_eq_left ⟨by omega, by omega⟩]
        exact congrArg w (Fin.ext (by simp only [add_sub_cancel_left, Int.toNat_natCast]))
      · dsimp only [z]
        rw [dite_eq_right (by dsimp [a, b]; omega), dite_eq_left ⟨by omega, by omega⟩]
        exact congrArg w (Fin.ext (by simp only [add_sub_cancel_left, Int.toNat_natCast]))
    · intro x hx; rw [mem_equicontinuityPoints_iff, isEquicontinuousAt_iff_dist]; intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨⟨a, haR, hxa⟩, ⟨b, hbR, hxb⟩⟩ :=
        And.imp Set.mem_iUnion₂.mp Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx R)
      let N : ℕ := max (-a).toNat (b + k).toNat
      refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun y hy n ↦ ?_⟩
      have hxyN := z1ShiftMetricSpace_dist_lt_inv_two_pow_iff.mp hy
      have hya : y ∈ z1WordCylinder a w := fun j ↦
        (hxyN _ (Finset.mem_Icc.mpr ⟨by dsimp [N]; omega, by dsimp [N]; omega⟩)).symm.trans (hxa j)
      have hyb : y ∈ z1WordCylinder b w := fun j ↦
        (hxyN _ (Finset.mem_Icc.mpr ⟨by dsimp [N]; omega, by dsimp [N]; omega⟩)).symm.trans (hxb j)
      have hpr : p + r ≤ k := hw.1
      have hiter := slidingBlockCode_z1_two_walls hr hw hxa hya hxb hyb
        (fun j hj₁ hj₂ ↦ hxyN j (Finset.mem_Icc.mpr ⟨by dsimp [N]; omega, by dsimp [N]; omega⟩)) n
      refine (z1ShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr fun j hj ↦ ?_).trans hR
      rw [Finset.mem_Icc] at hj; exact hiter j (by omega) (by omega)

/-- **Kurka's Theorem** (sliding-block form): for a one-dimensional sliding-block code on
`Finset.Icc (-r) r` over a finite nonempty discrete alphabet `A`, non-sensitivity, existence of an
`r`-blocking word, and almost equicontinuity are equivalent. -/
theorem kurka_slidingBlockCode_tfae {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] [Nonempty A] (r : ℕ) (f : (Finset.Icc (-(r : ℤ)) r → A) → A) :
    List.TFAE [¬ IsSensitive (slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f),
      AdmitsBlockingWord r (slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f),
      IsAlmostEquicontinuous (slidingBlockCode (Finset.Icc (-(r : ℤ)) r) f)] := by
  tfae_have 1 → 2 := admitsBlockingWord_of_not_isSensitive r (slidingBlockCode_shift _ f)
  tfae_have 2 → 3 := isAlmostEquicontinuous_of_admitsBlockingWord r f
  tfae_have 3 → 1 := fun h ↦ h.not_isSensitive
  tfae_finish

/-- **Kurka's Theorem** (`twoSidedCA` form): for a radius-`r` cellular automaton `twoSidedCA r τ`
over a finite nonempty discrete alphabet `A`, non-sensitivity, existence of an `r`-blocking word,
and almost equicontinuity are equivalent. -/
theorem kurka_twoSidedCA_tfae {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] [Nonempty A] (r : ℕ) (τ : (Fin (2 * r + 1) → A) → A) :
    List.TFAE [¬ IsSensitive (twoSidedCA r τ), AdmitsBlockingWord r (twoSidedCA r τ),
      IsAlmostEquicontinuous (twoSidedCA r τ)] := by
  rw [show twoSidedCA r τ = slidingBlockCode (Finset.Icc (-(r : ℤ)) r)
    (fun w ↦ τ fun k ↦ w ⟨-(r : ℤ) + (k.val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) from
      funext (twoSidedCA_eq_slidingBlockCode r τ)]
  exact kurka_slidingBlockCode_tfae r _

end KurkaTheorem

/-! ### 4. Multidimensional blocking patterns and Burkhead's theorem -/

section ZdBlockingPatternsDefs

variable {D : ℕ} {A : Type*}

/-- Rectangular cylinder set in `(Fin D → ℤ) → A` matching `w` anchored at `pos : Fin D → ℤ`. -/
def zdRectCylinder (pos : Fin D → ℤ) {sz : Fin D → ℕ} (w : (∀ d, Fin (sz d)) → A) :
    Set ((Fin D → ℤ) → A) :=
  {x | ∀ idx : (∀ d, Fin (sz d)), x (fun d ↦ pos d + (idx d : ℤ)) = w idx}

theorem zdRectCylinder_def (pos : Fin D → ℤ) {sz : Fin D → ℕ} (w : (∀ d, Fin (sz d)) → A) :
    zdRectCylinder pos w =
      {x | ∀ idx : (∀ d, Fin (sz d)), x (fun d ↦ pos d + (idx d : ℤ)) = w idx} := rfl

@[simp, grind =] theorem mem_zdRectCylinder_iff {pos : Fin D → ℤ} {sz : Fin D → ℕ}
    {w : (∀ d, Fin (sz d)) → A} {x : (Fin D → ℤ) → A} :
    x ∈ zdRectCylinder pos w ↔
      ∀ idx : (∀ d, Fin (sz d)), x (fun d ↦ pos d + (idx d : ℤ)) = w idx := Iff.rfl

/-- Over a discrete alphabet `A`, every rectangular cylinder `zdRectCylinder pos w` is open. -/
theorem isOpen_zdRectCylinder [TopologicalSpace A] [DiscreteTopology A]
    (pos : Fin D → ℤ) {sz : Fin D → ℕ} (w : (∀ d, Fin (sz d)) → A) :
    IsOpen (zdRectCylinder pos w) := by
  rw [show zdRectCylinder pos w = ⋂ idx : (∀ d, Fin (sz d)),
      (fun x : (Fin D → ℤ) → A ↦ x (fun d ↦ pos d + (idx d : ℤ))) ⁻¹' {w idx} by
    ext x; simp only [mem_zdRectCylinder_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]]
  exact isOpen_iInter_of_finite fun idx ↦ (isOpen_discrete {w idx}).preimage (continuous_apply _)

private lemma shift_mem_zdRectCylinder_zero_iff {pos : Fin D → ℤ} {sz : Fin D → ℕ}
    {w : (∀ d, Fin (sz d)) → A} {x : (Fin D → ℤ) → A} :
    shift pos x ∈ zdRectCylinder 0 w ↔ x ∈ zdRectCylinder pos w := by
  simp only [mem_zdRectCylinder_iff, shift_apply, Pi.zero_apply, zero_add, Pi.add_def]

/-- A rectangular pattern `w : (∀ d, Fin (sz d)) → A` is `(blk, off)`-blocking for `F` if
`off d + blk d ≤ sz d` for every `d` and any two configurations in `zdRectCylinder 0 w` agree on
`∏ d, [off d, off d + blk d)` under all iterates `F^[n]`. -/
def IsBlockingZdPattern (F : ((Fin D → ℤ) → A) → ((Fin D → ℤ) → A)) (blk off : Fin D → ℕ)
    {sz : Fin D → ℕ} (w : (∀ d, Fin (sz d)) → A) : Prop :=
  (∀ d, off d + blk d ≤ sz d) ∧ ∀ x ∈ zdRectCylinder 0 w, ∀ y ∈ zdRectCylinder 0 w,
    ∀ n : ℕ, ∀ u : Fin D → ℤ, (∀ d, (off d : ℤ) ≤ u d ∧ u d < (off d + blk d : ℤ)) →
      F^[n] x u = F^[n] y u

theorem isBlockingZdPattern_def (F : ((Fin D → ℤ) → A) → ((Fin D → ℤ) → A)) (blk off : Fin D → ℕ)
    {sz : Fin D → ℕ} (w : (∀ d, Fin (sz d)) → A) :
    IsBlockingZdPattern F blk off w =
      ((∀ d, off d + blk d ≤ sz d) ∧ ∀ x ∈ zdRectCylinder 0 w, ∀ y ∈ zdRectCylinder 0 w,
        ∀ n : ℕ, ∀ u : Fin D → ℤ, (∀ d, (off d : ℤ) ≤ u d ∧ u d < (off d + blk d : ℤ)) →
          F^[n] x u = F^[n] y u) := rfl

@[simp, grind =] theorem isBlockingZdPattern_iff {F : ((Fin D → ℤ) → A) → ((Fin D → ℤ) → A)}
    {blk off sz : Fin D → ℕ} {w : (∀ d, Fin (sz d)) → A} :
    IsBlockingZdPattern F blk off w ↔
      (∀ d, off d + blk d ≤ sz d) ∧ ∀ x ∈ zdRectCylinder 0 w, ∀ y ∈ zdRectCylinder 0 w,
        ∀ n : ℕ, ∀ u : Fin D → ℤ, (∀ d, (off d : ℤ) ≤ u d ∧ u d < (off d + blk d : ℤ)) →
          F^[n] x u = F^[n] y u := Iff.rfl

/-- `F` admits a `blk`-blocking `D`-dimensional pattern if there exist positive dimensions `sz`,
`w : (∀ d, Fin (sz d)) → A`, and `off` such that `IsBlockingZdPattern F blk off w`. -/
def AdmitsBlockingZdPattern (blk : Fin D → ℕ) (F : ((Fin D → ℤ) → A) → ((Fin D → ℤ) → A)) : Prop :=
  ∃ (sz : Fin D → ℕ) (w : (∀ d, Fin (sz d)) → A) (off : Fin D → ℕ),
    (∀ d, 1 ≤ sz d) ∧ IsBlockingZdPattern F blk off w

theorem admitsBlockingZdPattern_def (blk : Fin D → ℕ)
    (F : ((Fin D → ℤ) → A) → ((Fin D → ℤ) → A)) :
    AdmitsBlockingZdPattern blk F =
      ∃ (sz : Fin D → ℕ) (w : (∀ d, Fin (sz d)) → A) (off : Fin D → ℕ),
        (∀ d, 1 ≤ sz d) ∧ IsBlockingZdPattern F blk off w := rfl

@[simp, grind =] theorem admitsBlockingZdPattern_iff {blk : Fin D → ℕ}
    {F : ((Fin D → ℤ) → A) → ((Fin D → ℤ) → A)} :
    AdmitsBlockingZdPattern blk F ↔
      ∃ (sz : Fin D → ℕ) (w : (∀ d, Fin (sz d)) → A) (off : Fin D → ℕ),
        (∀ d, 1 ≤ sz d) ∧ IsBlockingZdPattern F blk off w := Iff.rfl

/-- A pattern `w : (∀ d, Fin (sz d)) → A` is *fully blocking* for `F` if it blocks its entire
support (`blk = sz`, `off = 0`). -/
def IsFullyBlockingZdPattern (F : ((Fin D → ℤ) → A) → ((Fin D → ℤ) → A)) {sz : Fin D → ℕ}
    (w : (∀ d, Fin (sz d)) → A) : Prop := IsBlockingZdPattern F sz 0 w

theorem isFullyBlockingZdPattern_def (F : ((Fin D → ℤ) → A) → ((Fin D → ℤ) → A)) {sz : Fin D → ℕ}
    (w : (∀ d, Fin (sz d)) → A) : IsFullyBlockingZdPattern F w = IsBlockingZdPattern F sz 0 w := rfl

@[simp, grind =]
theorem isFullyBlockingZdPattern_iff {F : ((Fin D → ℤ) → A) → ((Fin D → ℤ) → A)} {sz : Fin D → ℕ}
    {w : (∀ d, Fin (sz d)) → A} :
    IsFullyBlockingZdPattern F w ↔
      ∀ x ∈ zdRectCylinder 0 w, ∀ y ∈ zdRectCylinder 0 w, ∀ n : ℕ, ∀ idx : (∀ d, Fin (sz d)),
        F^[n] x (fun d ↦ (idx d : ℤ)) = F^[n] y (fun d ↦ (idx d : ℤ)) := by
  rw [isFullyBlockingZdPattern_def, isBlockingZdPattern_iff]
  refine ⟨fun ⟨_, h⟩ x hx y hy n idx ↦ h x hx y hy n (fun d ↦ (idx d : ℤ)) fun d ↦ ?_,
    fun h ↦ ⟨fun d ↦ by simp, fun x hx y hy n u hu ↦ ?_⟩⟩
  · simp only [Pi.zero_apply, Nat.cast_zero, zero_add]
    exact ⟨Int.natCast_nonneg _, Nat.cast_lt.mpr (idx d).isLt⟩
  · let idx : ∀ d, Fin (sz d) := fun d ↦ ⟨(u d).toNat, by
      have hd := hu d; simp only [Pi.zero_apply, Nat.cast_zero, zero_add] at hd; omega⟩
    have hidx : (fun d ↦ ((idx d : ℕ) : ℤ)) = u := funext fun d ↦ Int.toNat_of_nonneg <| by
      have hd := hu d; simp only [Pi.zero_apply, Nat.cast_zero] at hd; exact hd.1
    simpa only [hidx] using h x hx y hy n idx

end ZdBlockingPatternsDefs

section BurkheadTheorem

attribute [local instance] zdShiftMetricSpace

/-- Every non-sensitive shift-commuting self-map `F` on `(Fin D → ℤ) → A` over a nonempty discrete
alphabet admits an `(r, ..., r)`-blocking pattern for every `r : ℕ`. -/
theorem admitsBlockingZdPattern_of_not_isSensitive {D : ℕ} {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] (r : ℕ) {F : ((Fin D → ℤ) → A) → ((Fin D → ℤ) → A)}
    (hcomm : ∀ (v : Fin D → ℤ) (x : (Fin D → ℤ) → A), F (shift v x) = shift v (F x))
    (hns : ¬ IsSensitive F) : AdmitsBlockingZdPattern (fun _ ↦ r) F := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · let sz0 : Fin 0 → ℕ := fun d ↦ Fin.elim0 d
    let idx0 : ∀ d : Fin 0, Fin (sz0 d) := fun d ↦ Fin.elim0 d
    refine ⟨sz0, fun _ ↦ Classical.arbitrary A, sz0, fun d ↦ Fin.elim0 d, fun d ↦ Fin.elim0 d,
      fun x hx y hy n u _ ↦ ?_⟩
    rw [show x = y from funext fun v ↦ by
      rw [Subsingleton.elim v (fun d ↦ (0 : Fin 0 → ℤ) d + ((idx0 d : ℕ) : ℤ))]
      exact (hx idx0).trans (hy idx0).symm]
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨fun _ ↦ 1, fun _ ↦ Classical.arbitrary A, fun _ ↦ 0, fun _ ↦ le_rfl,
        fun _ ↦ Nat.zero_le 1, fun _ _ _ _ _ u hu ↦ ?_⟩
      have hd := hu ⟨0, hD⟩; simp at hd; omega
    · have hns_r : ¬ IsSensitiveWith F ((1 / 2 : ℝ) ^ (r + 1)) :=
        fun h ↦ hns ⟨(1 / 2 : ℝ) ^ (r + 1), h⟩
      rw [isSensitiveWith_iff] at hns_r; push Not at hns_r
      obtain ⟨x₀, δ, hδ, hclose⟩ := hns_r (by positivity)
      obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      let M : ℕ := max M₀ r
      have hMδ : (1 / 2 : ℝ) ^ M < δ :=
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left M₀ r)).trans_lt hM₀
      let w : (Fin D → Fin (2 * M + 1)) → A := fun idx ↦ x₀ (fun d ↦ -(M : ℤ) + (idx d : ℤ))
      let c : Fin D → ℤ := fun _ ↦ (M : ℤ)
      have hshift_eq : ∀ z ∈ zdRectCylinder 0 w, ∀ n : ℕ, ∀ u : Fin D → ℤ,
          (∀ d, (M : ℤ) ≤ u d ∧ u d < (M + r : ℤ)) → F^[n] z u = F^[n] x₀ (u - c) :=
        fun z hz n u hu ↦ by
          have hdist : dist (shift c z) x₀ < δ := by
            rw [dist_comm]
            refine (zdShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr fun v hv ↦ ?_).trans hMδ
            rw [mem_zdBox_iff] at hv
            let idx : Fin D → Fin (2 * M + 1) := fun d ↦
              ⟨((M : ℤ) + v d).toNat, by have := hv d; rw [abs_le] at this; omega⟩
            have hcv : c + v = (fun d ↦ (0 : Fin D → ℤ) d + ((idx d : ℕ) : ℤ)) := funext fun d ↦ by
              have := hv d; rw [abs_le] at this
              simp only [Pi.add_apply, Pi.zero_apply, zero_add, c, idx]
              exact (Int.toNat_of_nonneg (by omega)).symm
            have hx_idx : x₀ v = w idx := congrArg x₀ <| funext fun d ↦ by
              have := hv d; rw [abs_le] at this; simp only [idx]
              have hcast := Int.toNat_of_nonneg (a := (M : ℤ) + v d) (by omega); omega
            rw [hx_idx, ← hz idx, shift_apply, hcv]
          have hv_mem : u - c ∈ zdBox D r := mem_zdBox_iff.mpr fun d ↦ by
            have := hu d; simp only [Pi.sub_apply, c, abs_le]; omega
          have hlt_r : dist (F^[n] x₀) (F^[n] (shift c z)) < (1 / 2 : ℝ) ^ r :=
            (hclose (shift c z) hdist n).trans_lt
              (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self r))
          have hiter := zdShiftMetricSpace_dist_lt_inv_two_pow_iff.mp
            hlt_r (u - c) hv_mem
          rwa [Function.Commute.iterate_left (hcomm c) n z, shift_apply, add_sub_cancel,
            eq_comm] at hiter
      have hrM : r ≤ M := le_max_right M₀ r
      exact ⟨fun _ ↦ 2 * M + 1, w, fun _ ↦ M, fun _ ↦ by dsimp; omega,
        ⟨fun _ ↦ by dsimp; omega, fun x hx y hy n u hu ↦
          (hshift_eq x hx n u hu).trans (hshift_eq y hy n u hu).symm⟩⟩

private lemma mul_bounds_iff_ediv_bounds {k a b z : ℤ} (hk : 0 < k) :
    (a * k ≤ z ∧ z < b * k) ↔ (a ≤ z / k ∧ z / k ≤ b - 1) := by
  have hdiv : z % k + k * (z / k) = z := Int.emod_add_mul_ediv z k
  have hmod₀ : 0 ≤ z % k := Int.emod_nonneg z hk.ne'
  have hmodk : z % k < k := Int.emod_lt_of_pos z hk
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨by linarith [mul_le_mul_of_nonneg_left h₁ hk.le],
     by linarith [mul_le_mul_of_nonneg_left h₂ hk.le]⟩⟩
  · by_contra! hlt; linarith [mul_le_mul_of_nonneg_left (by omega : z / k ≤ a - 1) hk.le]
  · by_contra! hgt; linarith [mul_le_mul_of_nonneg_left (by omega : b ≤ z / k) hk.le]

private def zdShellQuotients (D M : ℕ) : Finset (Fin D → ℤ) :=
  (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc (-(M : ℤ) - 1) (M : ℤ)) \
    (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1))

private lemma mem_zdShellQuotients_iff {D M k : ℕ} (hk : 1 ≤ k) {u : Fin D → ℤ} :
    (fun d ↦ u d / (k : ℤ)) ∈ zdShellQuotients D M ↔
      (∀ d, -((M : ℤ) + 1) * k ≤ u d ∧ u d < ((M : ℤ) + 1) * k) ∧
        ¬ (∀ d, -(M : ℤ) * k ≤ u d ∧ u d < (M : ℤ) * k) := by
  have hk_pos : (0 : ℤ) < k := by omega
  simp only [zdShellQuotients, Finset.mem_sdiff, Fintype.mem_piFinset, Finset.mem_Icc]
  refine and_congr (forall_congr' fun d ↦ ?_) (not_congr (forall_congr' fun d ↦ ?_))
  · simpa only [show -((M : ℤ) + 1) = -(M : ℤ) - 1 by ring, add_sub_cancel_right] using
      (mul_bounds_iff_ediv_bounds (a := -((M : ℤ) + 1)) (b := (M : ℤ) + 1) (z := u d) hk_pos).symm
  · exact (mul_bounds_iff_ediv_bounds (a := -(M : ℤ)) (b := (M : ℤ)) (z := u d) hk_pos).symm

private lemma burkhead_shell_invariant {A : Type*} {D r k M : ℕ} (hrk : r ≤ k) (hk : 1 ≤ k)
    {f : (zdBox D r → A) → A} {w : (Fin D → Fin k) → A}
    (hw : IsFullyBlockingZdPattern (slidingBlockCode (zdBox D r) f) w) {x y : (Fin D → ℤ) → A}
    (hx : ∀ q ∈ zdShellQuotients D M, x ∈ zdRectCylinder (fun d ↦ (k : ℤ) * q d) w)
    (hy : ∀ q ∈ zdShellQuotients D M, y ∈ zdRectCylinder (fun d ↦ (k : ℤ) * q d) w)
    (hxy : ∀ u : Fin D → ℤ, (∀ d, -((M : ℤ) + 1) * k ≤ u d ∧ u d < ((M : ℤ) + 1) * k) →
      x u = y u) (n : ℕ) :
    ∀ u : Fin D → ℤ, (∀ d, -((M : ℤ) + 1) * k ≤ u d ∧ u d < ((M : ℤ) + 1) * k) →
      (slidingBlockCode (zdBox D r) f)^[n] x u = (slidingBlockCode (zdBox D r) f)^[n] y u := by
  have hk_pos : (0 : ℤ) < k := by omega
  induction n with
  | zero => exact hxy
  | succ n ih =>
    intro u hu_out
    by_cases hu_in : ∀ d, -(M : ℤ) * k ≤ u d ∧ u d < (M : ℤ) * k
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine slidingBlockCode_apply_congr f fun v hv ↦ ih (u + v) fun d ↦ ?_
      have hd_in := hu_in d; have hd_v := mem_zdBox_iff.mp hv d; rw [abs_le] at hd_v
      simp only [Pi.add_apply]; constructor <;> nlinarith
    · have hq : (fun d ↦ u d / (k : ℤ)) ∈ zdShellQuotients D M :=
        (mem_zdShellQuotients_iff hk).mpr ⟨hu_out, hu_in⟩
      let pos : Fin D → ℤ := fun d ↦ (k : ℤ) * (u d / (k : ℤ))
      let idx : Fin D → Fin k := fun d ↦ ⟨(u d % (k : ℤ)).toNat, by
        have := Int.emod_lt_of_pos (u d) hk_pos; have := Int.emod_nonneg (u d) hk_pos.ne'; omega⟩
      have hblk := isFullyBlockingZdPattern_iff.mp hw
        (shift pos x) (shift_mem_zdRectCylinder_zero_iff.mpr (hx _ hq))
        (shift pos y) (shift_mem_zdRectCylinder_zero_iff.mpr (hy _ hq)) (n + 1) idx
      rw [slidingBlockCode_iterate_shift, slidingBlockCode_iterate_shift, shift_apply,
        shift_apply] at hblk
      rwa [show pos + (fun d ↦ ((idx d : ℕ) : ℤ)) = u from funext fun d ↦ by
        simp only [Pi.add_apply, pos, idx]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg (u d) hk_pos.ne'), add_comm]
        exact Int.emod_add_mul_ediv (u d) (k : ℤ)] at hblk

/-- **Burkhead's Fully Blocking Theorem**: if a multidimensional sliding-block code on `zdBox D r`
over a discrete alphabet `A` admits a `[k, ..., k]` fully blocking pattern `w` with `r ≤ k`, then
it is almost equicontinuous. -/
theorem isAlmostEquicontinuous_of_isFullyBlockingZdPattern {D r k : ℕ} {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] (hrk : r ≤ k)
    (f : (zdBox D r → A) → A) (w : (Fin D → Fin k) → A)
    (hw : IsFullyBlockingZdPattern (slidingBlockCode (zdBox D r) f) w) :
    IsAlmostEquicontinuous (slidingBlockCode (zdBox D r) f) := by
  let F := slidingBlockCode (zdBox D r) f
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine IsEquicontinuousIter.isAlmostEquicontinuous fun x ↦ isEquicontinuousAt_iff_dist.mpr ?_
    intro ε hε; refine ⟨1, zero_lt_one, fun y hy n ↦ ?_⟩
    have h0 := zdShiftMetricSpace_dist_lt_inv_two_pow_iff.mp (by simpa using hy :
      dist x y < (1 / 2 : ℝ) ^ 0) 0 (zero_mem_zdBox 0 0)
    rw [show x = y from funext fun u ↦ Subsingleton.elim u 0 ▸ h0, dist_self]; exact hε
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine IsEquicontinuousIter.isAlmostEquicontinuous fun x ↦ isEquicontinuousAt_iff_dist.mpr ?_
      intro ε hε
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨(1 / 2 : ℝ) ^ R, by positivity, fun y hy n ↦
        (zdShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr ?_).trans hR⟩
      induction n with
      | zero => exact zdShiftMetricSpace_dist_lt_inv_two_pow_iff.mp hy
      | succ m ih =>
        intro u hu; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine slidingBlockCode_apply_congr f fun v hv ↦ ?_
        have hv0 : v = 0 := funext fun d ↦ by
          simpa only [Nat.cast_zero, abs_nonpos_iff, Pi.zero_apply] using mem_zdBox_iff.mp hv d
        rw [hv0, add_zero]; exact ih u hu
    · have hk : 1 ≤ k := hr.trans_le hrk
      have hk_pos : (0 : ℤ) < k := by omega
      let U : ℕ → Set ((Fin D → ℤ) → A) := fun R ↦
        ⋃ (M : ℕ) (_ : R + 1 ≤ M),
          ⋂ q ∈ zdShellQuotients D M, zdRectCylinder (fun d ↦ (k : ℤ) * q d) w
      refine isAlmostEquicontinuous_iff_exists_iInter_dense_isOpen.mpr ⟨U, fun R ↦ ⟨?_, ?_⟩, ?_⟩
      · exact isOpen_iUnion fun M ↦ isOpen_iUnion fun _ ↦
          isOpen_biInter_finset fun q _ ↦ isOpen_zdRectCylinder _ w
      · rw [dense_iff_inter_open]; intro V hV ⟨x, hx⟩
        obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hV x hx
        obtain ⟨N, hIN⟩ := exists_subset_zdBox I
        let M : ℕ := max N R + 1
        let z : (Fin D → ℤ) → A := fun v ↦
          if (fun d ↦ v d / (k : ℤ)) ∈ zdShellQuotients D M then
            w (fun d ↦ ⟨(v d % (k : ℤ)).toNat, by
              have := Int.emod_lt_of_pos (v d) hk_pos
              have := Int.emod_nonneg (v d) hk_pos.ne'; omega⟩)
          else x v
        refine ⟨z, hpi fun v hv ↦ ?_, Set.mem_iUnion₂.mpr ⟨M, by omega,
          Set.mem_iInter₂.mpr fun q hq idx ↦ ?_⟩⟩
        · have hvN : ∀ d, |v d| ≤ (N : ℤ) := mem_zdBox_iff.mp (hIN (Finset.mem_coe.mp hv))
          have hnot_shell : (fun d ↦ v d / (k : ℤ)) ∉ zdShellQuotients D M := by
            rw [mem_zdShellQuotients_iff hk]; rintro ⟨_, hnot_in⟩; refine hnot_in fun d ↦ ?_
            have hd := hvN d; rw [abs_le] at hd
            have hNM : (N : ℤ) < M := by dsimp [M]; omega
            constructor <;> nlinarith
          dsimp only [z]; rw [ite_eq_right hnot_shell]; exact (hu v hv).2
        · let v : Fin D → ℤ := fun d ↦ (k : ℤ) * q d + (idx d : ℤ)
          have hdiv_eq : ∀ d, v d / (k : ℤ) = q d := fun d ↦ by
            rw [show v d = (idx d : ℤ) + q d * k by dsimp [v]; ring,
              Int.add_mul_ediv_right _ _ hk_pos.ne',
              Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Nat.cast_lt.mpr
                  (idx d).isLt), zero_add]
          have hmod_eq : ∀ d, v d % (k : ℤ) = (idx d : ℤ) := fun d ↦ by
            rw [show v d = (idx d : ℤ) + q d * k by dsimp [v]; ring, Int.add_mul_emod_self_right,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Nat.cast_lt.mpr (idx d).isLt)]
          change z v = w idx; dsimp only [z]
          rw [show (fun d ↦ v d / (k : ℤ)) = q from funext hdiv_eq, ite_eq_left hq]
          exact congrArg w <| funext fun d ↦ Fin.ext <| by simp only [hmod_eq d, Int.toNat_natCast]
      · intro x hx; rw [mem_equicontinuityPoints_iff, isEquicontinuousAt_iff_dist]; intro ε hε
        obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        obtain ⟨M, hMR, hxM⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx R)
        have hx_shell : ∀ q ∈ zdShellQuotients D M,
            x ∈ zdRectCylinder (fun d ↦ (k : ℤ) * q d) w := fun q hq ↦
          Set.mem_iInter₂.mp hxM q hq
        let N : ℕ := (M + 1) * k
        refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun y hy n ↦ ?_⟩
        have hxyN := zdShiftMetricSpace_dist_lt_inv_two_pow_iff.mp hy
        have hy_shell : ∀ q ∈ zdShellQuotients D M,
            y ∈ zdRectCylinder (fun d ↦ (k : ℤ) * q d) w := fun q hq idx ↦ by
          have hq_bds : ∀ d, -(M : ℤ) - 1 ≤ q d ∧ q d ≤ (M : ℤ) := by
            simpa only [Fintype.mem_piFinset, Finset.mem_Icc] using (Finset.mem_sdiff.mp hq).1
          refine (hxyN _ (mem_zdBox_iff.mpr fun d ↦ ?_)).symm.trans (hx_shell q hq idx)
          have hqd := hq_bds d
          have hid : ((idx d : ℕ) : ℤ) < k := Nat.cast_lt.mpr (idx d).isLt
          have hid0 : (0 : ℤ) ≤ (idx d : ℕ) := Int.natCast_nonneg _
          rw [abs_le]; dsimp [N]; constructor <;> nlinarith
        have hxy_out : ∀ u : Fin D → ℤ,
            (∀ d, -((M : ℤ) + 1) * k ≤ u d ∧ u d < ((M : ℤ) + 1) * k) → x u = y u :=
          fun u hu ↦ hxyN u <| mem_zdBox_iff.mpr fun d ↦ by
            have hd := hu d; rw [abs_le]; dsimp [N]; constructor <;> nlinarith
        have hiter := burkhead_shell_invariant hrk hk hw hx_shell hy_shell hxy_out n
        refine (zdShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr fun u hu ↦ ?_).trans hR
        rw [mem_zdBox_iff] at hu; refine hiter u fun d ↦ ?_
        have hd := hu d; rw [abs_le] at hd; constructor <;> nlinarith

end BurkheadTheorem

/-! ### 5. Concrete non-vacuity and separation witnesses -/

section ConcreteWitnesses

section OneDimensionalWitnesses

attribute [local instance] z1ShiftMetricSpace

/-- Under `z1ShiftMetricSpace Bool`, `twoSidedShift Bool` is sensitive with constant `1 / 2`. -/
theorem isSensitiveWith_half_twoSidedShift_bool :
    IsSensitiveWith (⇑(twoSidedShift Bool)) (1 / 2) := by
  refine ⟨by norm_num, fun x δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let y : ℤ → Bool := Function.update x ((N + 1 : ℕ) : ℤ) (!x (N + 1 : ℕ))
  refine ⟨y, ?_, N + 1, ?_⟩
  · rw [dist_comm]
    refine (z1ShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr fun i hi ↦ ?_).trans hN
    rw [Finset.mem_Icc] at hi
    exact (Function.update_of_ne (by omega : i ≠ ((N + 1 : ℕ) : ℤ)) (!x (N + 1 : ℕ)) x).symm
  · by_contra! hle
    have h0 := z1ShiftMetricSpace_dist_lt_inv_two_pow_iff.mp
      (by linarith [show (1 / 2 : ℝ) ^ 0 = 1 by norm_num] :
        dist ((⇑(twoSidedShift Bool))^[N + 1] x) ((⇑(twoSidedShift Bool))^[N + 1] y) <
          (1 / 2 : ℝ) ^ 0) 0 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    simp only [twoSidedShift_iterate_apply, zero_add, y, Function.update_self] at h0
    cases x (N + 1 : ℕ) <;> simp at h0

/-- `twoSidedShift Bool` is sensitive under `z1ShiftMetricSpace Bool`. -/
theorem isSensitive_twoSidedShift_bool : IsSensitive (⇑(twoSidedShift Bool)) :=
  ⟨1 / 2, isSensitiveWith_half_twoSidedShift_bool⟩

/-- `twoSidedShift Bool` is not almost equicontinuous under `z1ShiftMetricSpace Bool`. -/
theorem not_isAlmostEquicontinuous_twoSidedShift_bool :
    ¬ IsAlmostEquicontinuous (⇑(twoSidedShift Bool)) := by
  rw [← z1ShiftMetricSpace_toUniformSpace_eq Bool]
  exact fun h ↦ h.not_isSensitive isSensitive_twoSidedShift_bool

/-- `twoSidedShift Bool` admits no `1`-blocking word. -/
theorem not_admitsBlockingWord_one_twoSidedShift_bool :
    ¬ AdmitsBlockingWord 1 (⇑(twoSidedShift Bool)) := by
  have heq : (⇑(twoSidedShift Bool)) = twoSidedCA 1 (fun w : Fin (2 * 1 + 1) → Bool ↦ w 2) := by
    funext x i; simp only [twoSidedShift_apply, twoSidedCA_apply, twoSidedWindow_apply]
    exact congrArg x (by change i + 1 = i - 1 + 2; omega)
  intro hblk
  have hblk' : AdmitsBlockingWord 1 (twoSidedCA 1 (fun w : Fin (2 * 1 + 1) → Bool ↦ w 2)) :=
    heq ▸ hblk
  have hns := ((kurka_twoSidedCA_tfae 1 (fun w : Fin (2 * 1 + 1) → Bool ↦ w 2)).out 2 1).mp hblk'
  exact hns (heq ▸ isSensitive_twoSidedShift_bool)

/-- Radius-`1` right-neighbor Boolean OR cellular automaton `x i || x (i + 1)` on `ℤ → Bool`. -/
def orRightCA : (ℤ → Bool) → (ℤ → Bool) := twoSidedCA 1 (fun w ↦ w 1 || w 2)

theorem orRightCA_def : orRightCA = twoSidedCA 1 (fun w ↦ w 1 || w 2) := rfl

@[simp, grind =]
theorem orRightCA_apply (x : ℤ → Bool) (i : ℤ) : orRightCA x i = (x i || x (i + 1)) := by
  rw [orRightCA_def, twoSidedCA_apply, twoSidedWindow_apply, twoSidedWindow_apply]
  rw [show i - (1 : ℕ) + ((1 : Fin (2 * 1 + 1)).val : ℤ) = i by change i - 1 + 1 = i; omega,
    show i - (1 : ℕ) + ((2 : Fin (2 * 1 + 1)).val : ℤ) = i + 1 by change i - 1 + 2 = i + 1; omega]

private lemma orRightCA_iterate_true_of_true {x : ℤ → Bool} {i : ℤ} (hx : x i = true) (n : ℕ) :
    orRightCA^[n] x i = true := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply', orRightCA_apply, ih, Bool.true_or]

private lemma orRightCA_iterate_single_true (a : ℤ) (n : ℕ) :
    orRightCA^[n] (fun i ↦ decide (i = a)) (a - n) = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', orRightCA_apply,
      show a - ((n + 1 : ℕ) : ℤ) + 1 = a - (n : ℤ) by omega, ih, Bool.or_true]

/-- The length-`1` word `true` is `(1, 0)`-blocking for `orRightCA`. -/
theorem isBlockingWord_true_orRightCA : IsBlockingWord orRightCA 1 0 (fun _ : Fin 1 ↦ true) := by
  refine ⟨le_rfl, fun x hx y hy n i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  simp only [Nat.cast_zero, add_zero]
  exact (orRightCA_iterate_true_of_true (by simpa using hx 0) n).trans
    (orRightCA_iterate_true_of_true (by simpa using hy 0) n).symm

/-- `orRightCA` admits a `1`-blocking word. -/
theorem admitsBlockingWord_orRightCA : AdmitsBlockingWord 1 orRightCA :=
  ⟨1, fun _ ↦ true, 0, le_rfl, isBlockingWord_true_orRightCA⟩

/-- By Kurka's theorem, `orRightCA` is almost equicontinuous under `z1ShiftMetricSpace Bool`. -/
theorem isAlmostEquicontinuous_orRightCA : IsAlmostEquicontinuous orRightCA := by
  have h := admitsBlockingWord_orRightCA
  rw [← z1ShiftMetricSpace_toUniformSpace_eq Bool, orRightCA_def]
  rw [orRightCA_def] at h
  exact ((kurka_twoSidedCA_tfae (A := Bool) 1
    (fun w : Fin (2 * 1 + 1) → Bool ↦ w 1 || w 2)).out 2 3).mp h

/-- `orRightCA` is not sensitive under `z1ShiftMetricSpace Bool`. -/
theorem not_isSensitive_orRightCA : ¬ IsSensitive orRightCA := by
  have h := isAlmostEquicontinuous_orRightCA
  rw [← z1ShiftMetricSpace_toUniformSpace_eq Bool] at h
  exact h.not_isSensitive

/-- `orRightCA` is not equicontinuous at the constant `false` configuration. -/
theorem not_isEquicontinuousAt_orRightCA_const_false :
    ¬ IsEquicontinuousAt orRightCA (fun _ ↦ false) := by
  rw [← z1ShiftMetricSpace_toUniformSpace_eq Bool, isEquicontinuousAt_iff_dist]
  intro heq
  obtain ⟨δ, hδ, hball⟩ := heq 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let y : ℤ → Bool := fun i ↦ decide (i = ((N + 1 : ℕ) : ℤ))
  have hdist : dist (fun _ : ℤ ↦ false) y < δ := by
    refine (z1ShiftMetricSpace_dist_lt_inv_two_pow_iff.mpr fun i hi ↦ ?_).trans hN
    rw [Finset.mem_Icc] at hi; exact (decide_eq_false (by omega)).symm
  have hfixed : orRightCA^[N + 1] (fun _ : ℤ ↦ false) = (fun _ : ℤ ↦ false) :=
    Function.IsFixedPt.iterate (funext fun _ ↦ rfl) (N + 1)
  have h0 := z1ShiftMetricSpace_dist_lt_inv_two_pow_iff.mp
    (by simpa only [pow_zero] using hball y hdist (N + 1) :
      dist (orRightCA^[N + 1] (fun _ : ℤ ↦ false)) (orRightCA^[N + 1] y) < (1 / 2 : ℝ) ^ 0)
    0 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  have hy0 : orRightCA^[N + 1] y 0 = true := by
    simpa only [sub_self] using orRightCA_iterate_single_true ((N + 1 : ℕ) : ℤ) (N + 1)
  rw [hfixed, hy0] at h0; exact Bool.false_ne_true h0

/-- `orRightCA` separates `IsAlmostEquicontinuous` from `IsEquicontinuousIter`. -/
theorem not_isEquicontinuousIter_orRightCA : ¬ IsEquicontinuousIter orRightCA :=
  fun h ↦ not_isEquicontinuousAt_orRightCA_const_false (h (fun _ ↦ false))

end OneDimensionalWitnesses

section TwoDimensionalWitnesses

attribute [local instance] zdShiftMetricSpace

/-- Two-dimensional radius-`1` diagonal Boolean OR sliding-block code on `(Fin 2 → ℤ) → Bool`. -/
def orDiagZdCA : ((Fin 2 → ℤ) → Bool) → ((Fin 2 → ℤ) → Bool) :=
  slidingBlockCode (zdBox 2 1) fun blk ↦
    blk ⟨0, zero_mem_zdBox 2 1⟩ || blk ⟨fun _ ↦ 1, mem_zdBox_iff.mpr fun _ ↦ by norm_num⟩

theorem orDiagZdCA_def :
    orDiagZdCA = slidingBlockCode (zdBox 2 1) fun blk ↦
      blk ⟨0, zero_mem_zdBox 2 1⟩ || blk ⟨fun _ ↦ 1, mem_zdBox_iff.mpr fun _ ↦ by norm_num⟩ := rfl

@[simp, grind =]
theorem orDiagZdCA_apply (x : (Fin 2 → ℤ) → Bool) (u : Fin 2 → ℤ) :
    orDiagZdCA x u = (x u || x (u + fun _ ↦ 1)) := by
  simp only [orDiagZdCA_def, slidingBlockCode_apply, add_zero]

private lemma orDiagZdCA_iterate_true_of_true {x : (Fin 2 → ℤ) → Bool} {u : Fin 2 → ℤ}
    (hx : x u = true) (n : ℕ) : orDiagZdCA^[n] x u = true := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply', orDiagZdCA_apply, ih, Bool.true_or]

/-- By Burkhead's theorem with the `1 × 1` fully blocking `true` pattern, `orDiagZdCA` is almost
equicontinuous under `zdShiftMetricSpace 2 Bool`. -/
theorem isAlmostEquicontinuous_orDiagZdCA : IsAlmostEquicontinuous orDiagZdCA := by
  rw [← zdShiftMetricSpace_toUniformSpace_eq 2 Bool]
  refine isAlmostEquicontinuous_of_isFullyBlockingZdPattern (k := 1) le_rfl _
    (fun _ : Fin 2 → Fin 1 ↦ true) ?_
  rw [isFullyBlockingZdPattern_iff]; intro x hx y hy n idx
  have hidx0 : (fun d : Fin 2 ↦ ((idx d : ℕ) : ℤ)) = 0 :=
    funext fun d ↦ by simp [Fin.eq_zero (idx d)]
  have hx0 : x 0 = true := by simpa only [Pi.zero_apply, zero_add, hidx0] using hx idx
  have hy0 : y 0 = true := by simpa only [Pi.zero_apply, zero_add, hidx0] using hy idx
  change orDiagZdCA^[n] x (fun d ↦ ((idx d : ℕ) : ℤ)) =
    orDiagZdCA^[n] y (fun d ↦ ((idx d : ℕ) : ℤ))
  rw [hidx0, orDiagZdCA_iterate_true_of_true hx0 n, orDiagZdCA_iterate_true_of_true hy0 n]

end TwoDimensionalWitnesses

end ConcreteWitnesses

end Dynamics
