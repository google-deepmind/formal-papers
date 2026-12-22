module

public import PaperLib.Optimization.Control.PontryaginDifference

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Pointwise

/-!
# Convex Scaling, Interior Tightening, and Box Formulas for Pontryagin Differences

This module extends `PaperLib.Optimization.Control.PontryaginDifference` (`Set.pontryaginDiff`)
with the scaling, interior ball-tightening, boundedness, and interval/box closed-form calculus
used in robust and tube-based model predictive control (MPC):

1. **Additional order, group, and adjunction-unit identities**:
   `PaperLib.Set.pontryaginDiff_mono`, `PaperLib.Set.subset_pontryaginDiff_add`,
   `PaperLib.Set.pontryaginDiff_singleton_eq_sub`,
   `PaperLib.Set.pontryaginDiff_univ_right_of_ne_univ`, `PaperLib.Set.pontryaginDiff_neg_eq`,
   `PaperLib.Set.pontryaginDiff_eq_sub_of_neg_eq`.
2. **Scalar homogeneity, convex interior ball tightening, and boundedness**:
   `PaperLib.Set.smul_pontryaginDiff_subset`, `PaperLib.Set.smul_pontryaginDiff_of_ne_zero`,
   `PaperLib.Set.smul_pontryaginDiff_of_pos`, `PaperLib.Set.smul_subset_of_convex_of_zero_mem`,
   `PaperLib.Set.ball_add_smul_subset_of_convex_ball`,
   `PaperLib.Set.smul_subset_pontryaginDiff_ball_of_convex_ball`,
   `PaperLib.Set.ball_add_smul_subset_of_convex_interior`,
   `PaperLib.Set.exists_smul_subset_pontryaginDiff_ball_of_convex_interior`,
   `PaperLib.Set.exists_smul_subset_pontryaginDiff_closedBall_of_convex_interior`,
   `PaperLib.Set.isBounded_pontryaginDiff`.
3. **Interval and box closed forms and separation witnesses on `ℝ` and `Fin 2 → ℝ`**:
   `PaperLib.Set.pontryaginDiff_Icc_of_le`, `PaperLib.Set.pontryaginDiff_pi_univ`,
   `PaperLib.Set.pontryaginDiff_ne_sub_setOf_asymmetric_real`,
   `PaperLib.Set.not_isBounded_pontryaginDiff_empty_real`,
   `PaperLib.Set.not_isCompact_pontryaginDiff_empty_real`,
   `PaperLib.Set.pontryaginDiff_ne_sub_setOf_asymmetric_fin_two`,
   `PaperLib.Set.pontryaginDiff_add_ssubset_fin_two`.

## Main results

- `PaperLib.Set.pontryaginDiff_mono`, `PaperLib.Set.subset_pontryaginDiff_add`,
  `PaperLib.Set.pontryaginDiff_singleton_eq_sub`,
  `PaperLib.Set.pontryaginDiff_univ_right_of_ne_univ`, `PaperLib.Set.pontryaginDiff_neg_eq`,
  `PaperLib.Set.pontryaginDiff_eq_sub_of_neg_eq`.
- `PaperLib.Set.smul_pontryaginDiff_subset`, `PaperLib.Set.smul_pontryaginDiff_of_ne_zero`,
  `PaperLib.Set.smul_pontryaginDiff_of_pos`, `PaperLib.Set.smul_subset_of_convex_of_zero_mem`,
  `PaperLib.Set.ball_add_smul_subset_of_convex_ball`,
  `PaperLib.Set.smul_subset_pontryaginDiff_ball_of_convex_ball`,
  `PaperLib.Set.ball_add_smul_subset_of_convex_interior`,
  `PaperLib.Set.exists_smul_subset_pontryaginDiff_ball_of_convex_interior`,
  `PaperLib.Set.exists_smul_subset_pontryaginDiff_closedBall_of_convex_interior`,
  `PaperLib.Set.isBounded_pontryaginDiff`.
- `PaperLib.Set.pontryaginDiff_Icc_of_le`, `PaperLib.Set.pontryaginDiff_pi_univ`,
  `PaperLib.Set.pontryaginDiff_ne_sub_setOf_asymmetric_real`,
  `PaperLib.Set.not_isBounded_pontryaginDiff_empty_real`,
  `PaperLib.Set.not_isCompact_pontryaginDiff_empty_real`,
  `PaperLib.Set.pontryaginDiff_ne_sub_setOf_asymmetric_fin_two`,
  `PaperLib.Set.pontryaginDiff_add_ssubset_fin_two`.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
- A. B. Kurzhanski and P. Varaiya, "On Ellipsoidal Techniques for Reachability Analysis. Part I:
  External Approximations", *Optimization Methods and Software*, 17 (2002), 177–206,
  doi:10.1080/1055678021000012426.
- A. B. Kurzhanski and P. Varaiya, "On Ellipsoidal Techniques for Reachability Analysis. Part II:
  Internal Approximations Box-valued Constraints", *Optimization Methods and Software*, 17 (2002),
  207–237, doi:10.1080/1055678021000012435.
- D. Q. Mayne, M. M. Seron, and S. V. Raković, "Robust model predictive control of constrained
  linear systems with bounded disturbances", *Automatica*, 41 (2005), 219–224,
  doi:10.1016/j.automatica.2004.08.019.
- F. Borrelli, A. Bemporad, and M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, doi:10.1017/9781139061759.
* Hassan Jafari Ozoumchelooei, Mehdi Hosseinzadeh, *Robust Steady-State-Aware Model Predictive
  Control for Systems with Limited Computational Resources and External Disturbances*,
  arXiv:2502.12348 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib

open Set

namespace Set

/-! ## Part 1: Joint Monotonicity, Adjunction Unit, and Additive Group Identities -/

section Add

variable {α : Type*} [Add α]

/-- Joint monotonicity of `Set.pontryaginDiff`: covariant in `X` and contravariant in `Y`. -/
theorem pontryaginDiff_mono {X₁ X₂ Y₁ Y₂ : Set α} (hX : X₁ ⊆ X₂) (hY : Y₂ ⊆ Y₁) :
    X₁.pontryaginDiff Y₁ ⊆ X₂.pontryaginDiff Y₂ :=
  fun _ hx y hy ↦ hX (hx y (hY hy))

/-- Unit of the Minkowski–Pontryagin Galois adjunction: `X ⊆ (X + Y).pontryaginDiff Y`. -/
theorem subset_pontryaginDiff_add (X Y : Set α) :
    X ⊆ (X + Y).pontryaginDiff Y :=
  _root_.Set.add_subset_iff_subset_pontryaginDiff.mp Subset.rfl

end Add

section AddGroup

variable {α : Type*} [AddGroup α]

/-- In an additive group, Pontryagin difference by a singleton `{y}` equals `X - {y}`. -/
theorem pontryaginDiff_singleton_eq_sub (X : Set α) (y : α) :
    X.pontryaginDiff {y} = X - {y} := by
  ext x
  simp [sub_eq_iff_eq_add]

/-- In an additive group, Pontryagin difference of any proper subset `X ≠ univ` by `univ` is `∅`. -/
theorem pontryaginDiff_univ_right_of_ne_univ {X : Set α} (hX : X ≠ univ) :
    X.pontryaginDiff univ = ∅ := by
  obtain ⟨z, hz⟩ := nonempty_compl.mpr hX
  ext x
  simp only [_root_.Set.mem_pontryaginDiff_iff, mem_univ, forall_const, mem_empty_iff_false,
    iff_false, not_forall]
  refine ⟨-x + z, ?_⟩
  simpa using hz

/-- Pontryagin difference by `-Y` characterizes elements `x` with `x - y ∈ X` for all `y ∈ Y`. -/
theorem pontryaginDiff_neg_eq (X Y : Set α) :
    X.pontryaginDiff (-Y) = {x | ∀ y ∈ Y, x - y ∈ X} := by
  ext x
  constructor
  · intro hx y hy
    have hny : -y ∈ -Y := neg_mem_neg.mpr hy
    simpa [sub_eq_add_neg] using hx (-y) hny
  · intro hx z hz
    have hnz : -z ∈ Y := mem_neg.mp hz
    simpa [sub_eq_add_neg] using hx (-z) hnz

/-- When `Y` is symmetric (`-Y = Y`), `X.pontryaginDiff Y = {x | ∀ y ∈ Y, x - y ∈ X}`. -/
theorem pontryaginDiff_eq_sub_of_neg_eq {X Y : Set α} (hY : -Y = Y) :
    X.pontryaginDiff Y = {x | ∀ y ∈ Y, x - y ∈ X} := by
  nth_rw 1 [← hY]
  exact pontryaginDiff_neg_eq X Y

end AddGroup

/-! ## Part 2: Scaling, Convex Interior Tightening, and Boundedness -/

section ConvexAndScaling

/-- Pointwise scalar multiplication satisfies the inclusion
`c • (X.pontryaginDiff Y) ⊆ (c • X).pontryaginDiff (c • Y)`. -/
theorem smul_pontryaginDiff_subset {𝕜 E : Type*} [AddZeroClass E] [DistribSMul 𝕜 E]
    (c : 𝕜) (X Y : Set E) :
    c • (X.pontryaginDiff Y) ⊆ (c • X).pontryaginDiff (c • Y) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← smul_add]
  exact smul_mem_smul_set (hx y hy)

/-- For any nonzero scalar `c ≠ 0` in a division semiring, scalar multiplication commutes with
Pontryagin difference: `c • (X.pontryaginDiff Y) = (c • X).pontryaginDiff (c • Y)`. -/
theorem smul_pontryaginDiff_of_ne_zero {𝕜 E : Type*} [DivisionSemiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {c : 𝕜} (hc : c ≠ 0) (X Y : Set E) :
    c • (X.pontryaginDiff Y) = (c • X).pontryaginDiff (c • Y) := by
  refine Subset.antisymm (smul_pontryaginDiff_subset c X Y) fun z hz ↦ ?_
  refine ⟨c⁻¹ • z, fun y hy ↦ ?_, smul_inv_smul₀ hc z⟩
  rcases hz (c • y) (smul_mem_smul_set hy) with ⟨x, hx, hzx⟩
  have hinv := congrArg (c⁻¹ • ·) hzx
  rw [smul_add, inv_smul_smul₀ hc, inv_smul_smul₀ hc] at hinv
  exact hinv ▸ hx

/-- Positive homogeneity of Pontryagin difference: for `0 < c`,
`c • (X.pontryaginDiff Y) = (c • X).pontryaginDiff (c • Y)`. -/
theorem smul_pontryaginDiff_of_pos {𝕜 E : Type*} [DivisionSemiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {c : 𝕜} (hc : 0 < c) (X Y : Set E) :
    c • (X.pontryaginDiff Y) = (c • X).pontryaginDiff (c • Y) :=
  smul_pontryaginDiff_of_ne_zero hc.ne' X Y

/-- Shrinking a convex set `S` containing `0` by a factor `c ∈ [0, 1]` keeps it inside `S`. -/
theorem smul_subset_of_convex_of_zero_mem {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Convex 𝕜 S) (h0 : (0 : E) ∈ S)
    {c : 𝕜} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    c • S ⊆ S := by
  rintro _ ⟨x, hx, rfl⟩
  exact hS.smul_mem_of_zero_mem h0 hx ⟨hc₀, hc₁⟩

/-- **Quantitative convex interior ball-tightening**: if `S` is convex, `Metric.ball 0 δ ⊆ S`, and
`ε ∈ (0, 1)`, then every `z ∈ (1 - ε) • S` and `v` with `‖v‖ < ε * δ` satisfy `z + v ∈ S`. -/
theorem ball_add_smul_subset_of_convex_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {δ ε : ℝ} (hS : Convex ℝ S) (hball : Metric.ball 0 δ ⊆ S)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ z ∈ (1 - ε) • S, ∀ v : E, ‖v‖ < ε * δ → z + v ∈ S := by
  rintro _ ⟨x, hx, rfl⟩ v hv
  have hε_pos : 0 < ε := hε.1
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  have hw_ball : ε⁻¹ • v ∈ Metric.ball (0 : E) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
    exact (inv_mul_lt_iff₀ hε_pos).mpr hv
  have hcombo : (1 - ε) • x + ε • (ε⁻¹ • v) ∈ S :=
    hS hx (hball hw_ball) (sub_nonneg.mpr hε.2.le) hε_pos.le (sub_add_cancel 1 ε)
  rwa [smul_inv_smul₀ hε_ne] at hcombo

/-- Pontryagin-difference form of `PaperLib.Set.ball_add_smul_subset_of_convex_ball`: if `S` is
convex, `Metric.ball 0 δ ⊆ S`, and `ε ∈ (0, 1)`, then
`(1 - ε) • S ⊆ S.pontryaginDiff (Metric.ball 0 (ε * δ))`. -/
theorem smul_subset_pontryaginDiff_ball_of_convex_ball {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {δ ε : ℝ} (hS : Convex ℝ S)
    (hball : Metric.ball 0 δ ⊆ S) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (1 - ε) • S ⊆ S.pontryaginDiff (Metric.ball 0 (ε * δ)) := by
  intro z hz v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  exact ball_add_smul_subset_of_convex_ball hS hball hε z hz v hv

/-- **Convex interior tightening**: if `S` is convex and `0 ∈ interior S`, then for every
`ε ∈ (0, 1)` there exists `r > 0` such that `z + v ∈ S` for all `z ∈ (1 - ε) • S` and `‖v‖ < r`. -/
theorem ball_add_smul_subset_of_convex_interior {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) (h0 : (0 : E) ∈ interior S)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, ∀ z ∈ (1 - ε) • S, ∀ v : E, ‖v‖ < r → z + v ∈ S := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0) with ⟨δ, hδ, hball⟩
  exact ⟨ε * δ, mul_pos hε.1 hδ, ball_add_smul_subset_of_convex_ball hS hball hε⟩

/-- Pontryagin-difference open-ball form of
`PaperLib.Set.ball_add_smul_subset_of_convex_interior`: if `S` is convex and `0 ∈ interior S`, then
for every `ε ∈ (0, 1)` there exists `r > 0` with
`(1 - ε) • S ⊆ S.pontryaginDiff (Metric.ball 0 r)`. -/
theorem exists_smul_subset_pontryaginDiff_ball_of_convex_interior {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S)
    (h0 : (0 : E) ∈ interior S) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, (1 - ε) • S ⊆ S.pontryaginDiff (Metric.ball 0 r) := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0) with ⟨δ, hδ, hball⟩
  exact ⟨ε * δ, mul_pos hε.1 hδ, smul_subset_pontryaginDiff_ball_of_convex_ball hS hball hε⟩

/-- Closed-ball variant of `PaperLib.Set.exists_smul_subset_pontryaginDiff_ball_of_convex_interior`:
if `S` is convex and `0 ∈ interior S`, then for every `ε ∈ (0, 1)` there exists `r > 0` with
`(1 - ε) • S ⊆ S.pontryaginDiff (Metric.closedBall 0 r)`. -/
theorem exists_smul_subset_pontryaginDiff_closedBall_of_convex_interior {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S)
    (h0 : (0 : E) ∈ interior S) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, (1 - ε) • S ⊆ S.pontryaginDiff (Metric.closedBall 0 r) := by
  rcases exists_smul_subset_pontryaginDiff_ball_of_convex_interior hS h0 hε with ⟨r, hr, hsub⟩
  refine ⟨r / 2, half_pos hr, hsub.trans (_root_.Set.pontryaginDiff_anti_right ?_)⟩
  exact Metric.closedBall_subset_ball (half_lt_self hr)

/-- If `X` is bounded in a seminormed additive group and `Y` is nonempty, then
`X.pontryaginDiff Y` is bounded. -/
theorem isBounded_pontryaginDiff {α : Type*} [SeminormedAddGroup α]
    {X Y : Set α} (hX : Bornology.IsBounded X) (hY : Y.Nonempty) :
    Bornology.IsBounded (X.pontryaginDiff Y) := by
  rcases hY with ⟨y₀, hy₀⟩
  have hsingle : Bornology.IsBounded ({y₀} : Set α) := Bornology.isBounded_singleton
  refine (hX.sub hsingle).subset ?_
  calc
    X.pontryaginDiff Y ⊆ X.pontryaginDiff {y₀} :=
      _root_.Set.pontryaginDiff_anti_right (singleton_subset_iff.mpr hy₀)
    _ = X - {y₀} := pontryaginDiff_singleton_eq_sub X y₀

end ConvexAndScaling

/-! ## Part 3: Interval and Box Formulas and Witnesses on `ℝ` and `Fin 2 → ℝ` -/

section ClosedFormsAndWitnesses

/-- Closed-form Pontryagin difference of closed intervals `[a, b] ⊖ [c, d] = [a - c, b - d]` in a
linearly ordered additive commutative group whenever `c ≤ d` (so `[c, d]` is nonempty). -/
theorem pontryaginDiff_Icc_of_le {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {a b c d : α} (hcd : c ≤ d) :
    (Icc a b).pontryaginDiff (Icc c d) = Icc (a - c) (b - d) := by
  ext x
  simp only [_root_.Set.mem_pontryaginDiff_iff, mem_Icc]
  constructor
  · intro h
    have hc : a ≤ x + c ∧ x + c ≤ b := h c ⟨le_rfl, hcd⟩
    have hd : a ≤ x + d ∧ x + d ≤ b := h d ⟨hcd, le_rfl⟩
    exact ⟨sub_le_iff_le_add.mpr hc.1, le_sub_iff_add_le.mpr hd.2⟩
  · rintro ⟨hlo, hhi⟩ y ⟨hyc, hyd⟩
    exact ⟨(sub_le_iff_le_add.mp hlo).trans (add_le_add_right hyc x),
      (add_le_add_right hyd x).trans (le_sub_iff_add_le.mp hhi)⟩

/-- Componentwise Pontryagin difference of Cartesian boxes `(pi univ X) ⊖ (pi univ Y)` when each
coordinate disturbance slice `Y i` is nonempty. -/
theorem pontryaginDiff_pi_univ {ι : Type*} {α : ι → Type*} [∀ i, Add (α i)]
    (X Y : ∀ i, Set (α i)) (hY : ∀ i, (Y i).Nonempty) :
    (pi univ X).pontryaginDiff (pi univ Y) = pi univ (fun i ↦ (X i).pontryaginDiff (Y i)) := by
  classical
  choose y₀ hy₀ using hY
  ext x
  simp only [_root_.Set.mem_pontryaginDiff_iff, mem_univ_pi]
  constructor
  · intro h i yi hyi
    let y : ∀ j, α j := Function.update y₀ i yi
    have hy_mem : ∀ j, y j ∈ Y j := by
      intro j
      by_cases hij : j = i
      · subst hij
        simpa [y] using hyi
      · simpa [y, Function.update_of_ne hij] using hy₀ j
    simpa [y] using h y hy_mem i
  · exact fun h y hy i ↦ h i (y i) (hy i)

/-- **1D asymmetric separation witness on `ℝ`**: for `X = [-1, 1/2]` and asymmetric disturbance
`Y = [0, 1/2]`, `X.pontryaginDiff Y = [-1, 0]` whereas `{x | ∀ y ∈ Y, x - y ∈ X} = [-1/2, 1/2]`,
strictly separating the two sets at both `1/4` and `-3/4`. -/
theorem pontryaginDiff_ne_sub_setOf_asymmetric_real :
    let X : Set ℝ := Icc (-1) (1 / 2)
    let Y : Set ℝ := Icc 0 (1 / 2)
    X.pontryaginDiff Y = Icc (-1) 0 ∧
      {x : ℝ | ∀ y ∈ Y, x - y ∈ X} = Icc (-1 / 2) (1 / 2) ∧
      (1 / 4 : ℝ) ∈ {x : ℝ | ∀ y ∈ Y, x - y ∈ X} \ X.pontryaginDiff Y ∧
      (-3 / 4 : ℝ) ∈ X.pontryaginDiff Y \ {x : ℝ | ∀ y ∈ Y, x - y ∈ X} ∧
      X.pontryaginDiff Y ≠ {x : ℝ | ∀ y ∈ Y, x - y ∈ X} := by
  dsimp only
  have hdiff : (Icc (-1 : ℝ) (1 / 2)).pontryaginDiff (Icc (0 : ℝ) (1 / 2)) = Icc (-1) 0 := by
    rw [pontryaginDiff_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hneg : -(Icc (0 : ℝ) (1 / 2)) = Icc (-1 / 2) 0 := by
    rw [neg_Icc]
    norm_num
  have hsub : {x : ℝ | ∀ y ∈ Icc (0 : ℝ) (1 / 2), x - y ∈ Icc (-1 : ℝ) (1 / 2)} =
      Icc (-1 / 2) (1 / 2) := by
    rw [← pontryaginDiff_neg_eq, hneg,
      pontryaginDiff_Icc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
    norm_num
  refine ⟨hdiff, hsub, ?_, ?_, ?_⟩
  · rw [hdiff, hsub, mem_sdiff, mem_Icc, mem_Icc]; norm_num
  · rw [hdiff, hsub, mem_sdiff, mem_Icc, mem_Icc]; norm_num
  · intro heq
    have hmem : (1 / 4 : ℝ) ∈ (Icc (-1 : ℝ) (1 / 2)).pontryaginDiff (Icc (0 : ℝ) (1 / 2)) := by
      rw [heq, hsub, mem_Icc]; norm_num
    rw [hdiff, mem_Icc] at hmem
    linarith

/-- **Sharpness of `Y.Nonempty` in `PaperLib.Set.isBounded_pontryaginDiff`**: for bounded
`X = [-1, 1] ⊆ ℝ` and `Y = ∅`, `X.pontryaginDiff ∅ = univ` is not bounded. -/
theorem not_isBounded_pontryaginDiff_empty_real :
    Bornology.IsBounded (Icc (-1 : ℝ) 1) ∧
      ¬ Bornology.IsBounded ((Icc (-1 : ℝ) 1).pontryaginDiff (∅ : Set ℝ)) := by
  refine ⟨Metric.isBounded_Icc (-1 : ℝ) 1, ?_⟩
  rw [_root_.Set.pontryaginDiff_empty_right]
  exact NormedSpace.unbounded_univ ℝ ℝ

/-- **Sharpness of `Y.Nonempty` in `Set.isCompact_pontryaginDiff`**: for compact `X = [-1, 1] ⊆ ℝ`
and `Y = ∅`, `X.pontryaginDiff ∅ = univ` is not compact. -/
theorem not_isCompact_pontryaginDiff_empty_real :
    IsCompact (Icc (-1 : ℝ) 1) ∧
      ¬ IsCompact ((Icc (-1 : ℝ) 1).pontryaginDiff (∅ : Set ℝ)) := by
  refine ⟨isCompact_Icc, fun hcomp ↦ ?_⟩
  exact not_isBounded_pontryaginDiff_empty_real.2 hcomp.isBounded

/-- **2D asymmetric separation witness on `Fin 2 → ℝ`**: when the disturbance box
`𝕎 = [0, 1/2] × [-1/4, 1/4]` is asymmetric in its first coordinate, `𝕏.pontryaginDiff 𝕎`
differs strictly from `{x | ∀ w ∈ 𝕎, x - w ∈ 𝕏}`, separated by `![1/4, 0]`. -/
theorem pontryaginDiff_ne_sub_setOf_asymmetric_fin_two :
    let 𝕏 : Set (Fin 2 → ℝ) := pi univ ![Icc (-1) (1 / 2), Icc (-1) 1]
    let 𝕎 : Set (Fin 2 → ℝ) := pi univ ![Icc 0 (1 / 2), Icc (-1 / 4) (1 / 4)]
    ![(1 / 4 : ℝ), 0] ∈ {x : Fin 2 → ℝ | ∀ w ∈ 𝕎, x - w ∈ 𝕏} \ 𝕏.pontryaginDiff 𝕎 ∧
      𝕏.pontryaginDiff 𝕎 ≠ {x : Fin 2 → ℝ | ∀ w ∈ 𝕎, x - w ∈ 𝕏} := by
  dsimp only
  have hmem_sub : ![(1 / 4 : ℝ), 0] ∈
      {x : Fin 2 → ℝ | ∀ w ∈ pi univ ![Icc (0 : ℝ) (1 / 2), Icc (-1 / 4) (1 / 4)],
        x - w ∈ pi univ ![Icc (-1 : ℝ) (1 / 2), Icc (-1) 1]} := by
    intro w hw
    rw [mem_univ_pi, Fin.forall_fin_two] at hw ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, mem_Icc] at hw ⊢
    exact ⟨⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩,
      ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩⟩
  have hnot_pdiff : ![(1 / 4 : ℝ), 0] ∉
      (pi univ ![Icc (-1 : ℝ) (1 / 2), Icc (-1) 1]).pontryaginDiff
        (pi univ ![Icc (0 : ℝ) (1 / 2), Icc (-1 / 4) (1 / 4)]) := by
    rw [_root_.Set.mem_pontryaginDiff_iff]
    intro h
    have hw : ![(1 / 2 : ℝ), 0] ∈ pi univ ![Icc (0 : ℝ) (1 / 2), Icc (-1 / 4) (1 / 4)] := by
      rw [mem_univ_pi, Fin.forall_fin_two]
      norm_num
    have hbad := h ![(1 / 2 : ℝ), 0] hw
    rw [mem_univ_pi, Fin.forall_fin_two] at hbad
    simp only [Matrix.cons_val_zero, Pi.add_apply, mem_Icc] at hbad
    linarith [hbad.1.2]
  refine ⟨⟨hmem_sub, hnot_pdiff⟩, fun heq ↦ hnot_pdiff ?_⟩
  rwa [heq]

/-- **Genuine 2D strict inclusion `(X.pontryaginDiff Y) + Y ⊂ X` with nonempty tightening**:
on `Fin 2 → ℝ`, for the simplex `X = {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2}` and unit square
`Y = [0, 1]²`, `X.pontryaginDiff Y = {0}` is nonempty, yet `(X.pontryaginDiff Y) + Y = [0, 1]²`
is a strict subset of `X` (missing `![3/2, 0] ∈ X`). -/
theorem pontryaginDiff_add_ssubset_fin_two :
    let X : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2}
    let Y : Set (Fin 2 → ℝ) := pi univ (fun _ ↦ Icc 0 1)
    X.pontryaginDiff Y = {0} ∧ (X.pontryaginDiff Y + Y) ⊂ X := by
  dsimp only
  have hpdiff : ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2}).pontryaginDiff
      (pi univ (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1)) = {0} := by
    ext x
    simp only [_root_.Set.mem_pontryaginDiff_iff, mem_univ_pi, mem_Icc, mem_ofPred,
      mem_singleton_iff]
    constructor
    · intro hx
      have h0 := hx 0 (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
      have h1 := hx (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      simp only [Pi.add_apply, Pi.zero_apply, add_zero] at h0 h1
      ext i
      fin_cases i <;> simp <;> linarith
    · rintro rfl y hy
      have hy0 := hy 0
      have hy1 := hy 1
      simp only [zero_add]
      exact ⟨hy0.1, hy1.1, by linarith⟩
  refine ⟨hpdiff, ssubset_iff_subset_ne.mpr
    ⟨_root_.Set.pontryaginDiff_add_subset _ _, fun heq ↦ ?_⟩⟩
  have hpt_X : ![(3 / 2 : ℝ), 0] ∈ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2} := by
    simp only [mem_ofPred, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [← heq, hpdiff, singleton_add] at hpt_X
  rcases hpt_X with ⟨y, hy, hy_eq⟩
  dsimp only at hy_eq
  rw [zero_add] at hy_eq
  rw [hy_eq, mem_univ_pi, Fin.forall_fin_two] at hy
  simp only [Matrix.cons_val_zero, mem_Icc] at hy
  linarith [hy.1.2]

end ClosedFormsAndWitnesses

end Set

end PaperLib
