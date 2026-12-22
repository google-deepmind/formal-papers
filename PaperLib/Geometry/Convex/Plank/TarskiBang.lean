module

public import PaperLib.Geometry.Convex.Plank.Basic
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Minimal Width, Bang's Matrix Lemma, Tarski's Plank Theorem, and Bang–Alexander Conjectures

Reusable convex-plank geometry over `ConvexBody E`, `Convex.Plank E`, and
`PaperLib.Geometry.Convex.SupportFunction`:

- **Minimal width and relative plank width** (`ConvexBody.minimalWidth`,
  `Convex.Plank.relativeWidth`): infimal directional width over the dual unit sphere,
  closed-ball lower bounds, inner-product support formula, and exact evaluation on closed balls.
- **Bang's matrix and vector sign lemmas**: `Matrix.exists_signs_abs_sub_ge` for real symmetric
  matrices with unit diagonal and nonnegative weights $w_i \ge 0$, together with the inner-product
  vector corollary `InnerProductSpace.exists_signs_abs_inner_sub_ge`.
- **Bang's homothety contraction lemma and Tarski's plank theorem**:
  `ConvexBody.homothety_subset_inter_vadd_neg_vadd`, the iterated finite-family sign-sum
  inclusion `ConvexBody.exists_add_sum_signs_smul_mem`, and Tarski's plank theorem
  `ConvexBody.minimalWidth_le_totalWidth_of_closedCovers` for general convex bodies.
- **Bang's affine plank conjecture and Alexander's hyperplane-slicing conjecture**:
  `Convex.BangPlankConjectureAt`, `Convex.BangPlankConjecture`,
  `Convex.AlexanderPlankConjectureAt`, `Convex.AlexanderPlankConjecture`, together with
  unconditional $d = 0, 1$ and $n = 1$ base cases.
- **Non-vacuity and sharpness witnesses**: explicit computations and sharpness witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ConvexBody.minimalWidth`, `ConvexBody.minimalWidth_def`, `ConvexBody.minimalWidth_nonneg`,
  `ConvexBody.minimalWidth_le_width`, `ConvexBody.two_mul_le_minimalWidth_of_closedBall_subset`,
  `ConvexBody.minimalWidth_pos_of_closedBall_subset`,
  `ConvexBody.minimalWidth_eq_sInf_innerSupportFun`, `ConvexBody.minimalWidth_closedBall`.
- `Convex.Plank.relativeWidth`, `Convex.Plank.relativeWidth_def`,
  `Convex.Plank.relativeWidth_nonneg`, `Convex.Plank.relativeWidth_eq_div_innerSupportFun`.
- `Matrix.exists_signs_abs_sub_ge`, `InnerProductSpace.exists_signs_abs_inner_sub_ge`.
- `ConvexBody.homothety_subset_inter_vadd_neg_vadd`,
  `ConvexBody.exists_add_sum_signs_smul_mem`,
  `ConvexBody.minimalWidth_le_totalWidth_of_closedCovers`.
- `Convex.BangPlankConjectureAt`, `Convex.BangPlankConjecture`,
  `Convex.bangPlankConjectureAt_zero`, `Convex.bangPlankConjectureAt_one`,
  `Convex.one_le_relativeWidth_of_closedCovers_singleton`,
  `Convex.AlexanderPlankConjectureAt`, `Convex.AlexanderPlankConjecture`,
  `Convex.alexanderPlankConjectureAt_zero`, `Convex.exists_vadd_smul_subset_one_sub_one`.
- `Convex.minimalWidth_unitBall_euclideanFinTwo`,
  `Convex.relativeWidth_unitHorizPlank2_unitBall`,
  `Convex.tarski_sharpness_unitHorizPlank2`,
  `Convex.not_closedCovers_scaleWidth_unitHorizPlank2_of_lt_one`.

## References

* Oscar Ortega-Moreno, *The complex plank problem, revisited*, arXiv:2111.03961 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Minimal width and relative plank width -/

namespace ConvexBody

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The minimal width $w(C) = \inf \{w_C(f) : \|f\| = 1\}$ of a convex body `C` in a real normed
space `E`. (Equals `0` when `E` is subsingleton since the dual unit sphere is empty.) -/
noncomputable def minimalWidth (C : ConvexBody E) : ℝ :=
  sInf (C.width '' Metric.sphere (0 : StrongDual ℝ E) 1)

/-- Definitional unfolding of `ConvexBody.minimalWidth`. -/
lemma minimalWidth_def (C : ConvexBody E) :
    C.minimalWidth = sInf (C.width '' Metric.sphere (0 : StrongDual ℝ E) 1) := rfl

/-- Minimal width of any convex body is nonnegative. -/
theorem minimalWidth_nonneg (C : ConvexBody E) : 0 ≤ C.minimalWidth := by
  rw [minimalWidth_def]
  exact Real.sInf_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ C.width_nonneg f

private lemma bddBelow_width_sphere (C : ConvexBody E) :
    BddBelow (C.width '' Metric.sphere (0 : StrongDual ℝ E) 1) :=
  ⟨0, fun _ ⟨f, _, hf⟩ ↦ hf ▸ C.width_nonneg f⟩

/-- Minimal width is bounded above by the directional width along any unit-norm functional. -/
theorem minimalWidth_le_width (C : ConvexBody E) {f : StrongDual ℝ E} (hf : ‖f‖ = 1) :
    C.minimalWidth ≤ C.width f :=
  csInf_le C.bddBelow_width_sphere ⟨f, mem_sphere_zero_iff_norm.mpr hf, rfl⟩

private lemma two_mul_le_width_of_closedBall_subset {C : ConvexBody E} {x₀ : E} {r : ℝ}
    (hr : 0 ≤ r) (hsub : Metric.closedBall x₀ r ⊆ (C : Set E)) {f : StrongDual ℝ E}
    (hf : ‖f‖ = 1) : 2 * r ≤ C.width f := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (2 * r + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hlt : 1 - δ < ‖f‖ := by linarith
  rw [← f.sSup_unitClosedBall_eq_norm] at hlt
  obtain ⟨_, ⟨z, hz, rfl⟩, hy⟩ :=
    exists_lt_of_lt_csSup ((Metric.nonempty_closedBall.mpr zero_le_one).image _) hlt
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hpos : ∃ u : E, ‖u‖ ≤ 1 ∧ 1 - δ < f u := by
    by_cases hfz : 0 ≤ f z
    · exact ⟨z, hz1, by simpa [Real.norm_eq_abs, abs_of_nonneg hfz] using hy⟩
    · exact ⟨-z, by simpa using hz1,
        by simpa [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hfz)] using hy⟩
  rcases hpos with ⟨u, hu1, hfu⟩
  have hplus : x₀ + r • u ∈ (C : Set E) := hsub <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr hu1
  have hminus : x₀ - r • u ∈ (C : Set E) := hsub <| by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr hu1
  have h1 : f x₀ + r * f u ≤ C.supportFun f := by
    simpa [map_add, map_smul, smul_eq_mul] using C.apply_le_supportFun f hplus
  have h2 : -f x₀ + r * f u ≤ C.supportFun (-f) := by
    simpa [map_sub, map_smul, smul_eq_mul, neg_apply] using C.apply_le_supportFun (-f) hminus
  have hwidth : 2 * r * (1 - δ) ≤ C.width f := by rw [width_def]; nlinarith
  have hδ_mul : 2 * r * δ ≤ ε := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- If a convex body in a nontrivial real normed space contains a closed ball of radius `r`, then
its minimal width is at least `2 * r`. -/
theorem two_mul_le_minimalWidth_of_closedBall_subset [Nontrivial E] {C : ConvexBody E}
    {x₀ : E} {r : ℝ} (hsub : Metric.closedBall x₀ r ⊆ (C : Set E)) :
    2 * r ≤ C.minimalWidth := by
  by_cases hr : r ≤ 0
  · linarith [C.minimalWidth_nonneg]
  · have hr_pos : 0 < r := lt_of_not_ge hr
    obtain ⟨x₁, hx₁⟩ := exists_ne (0 : E)
    obtain ⟨f₀, hf₀, _⟩ := exists_dual_vector ℝ x₁ (norm_ne_zero_iff.mpr hx₁)
    have hne : (C.width '' Metric.sphere (0 : StrongDual ℝ E) 1).Nonempty :=
      ⟨C.width f₀, f₀, mem_sphere_zero_iff_norm.mpr hf₀, rfl⟩
    rw [minimalWidth_def]
    refine le_csInf hne fun _ ⟨f, hf, hfeq⟩ ↦ ?_
    exact hfeq ▸ two_mul_le_width_of_closedBall_subset hr_pos.le hsub
      (mem_sphere_zero_iff_norm.mp hf)

/-- A convex body in a nontrivial real normed space containing a positive-radius closed ball has
strictly positive minimal width. -/
theorem minimalWidth_pos_of_closedBall_subset [Nontrivial E] {C : ConvexBody E} {x₀ : E} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall x₀ r ⊆ (C : Set E)) : 0 < C.minimalWidth :=
  lt_of_lt_of_le (by linarith) (two_mul_le_minimalWidth_of_closedBall_subset hsub)

/-- A convex body with nonempty interior in a nontrivial real normed space has strictly positive
minimal width. -/
theorem minimalWidth_pos_of_nonempty_interior [Nontrivial E] {C : ConvexBody E}
    (hC : (interior (C : Set E)).Nonempty) : 0 < C.minimalWidth := by
  rcases hC with ⟨x₀, hx₀⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  rcases hx₀ with ⟨r, hr, hball⟩
  exact minimalWidth_pos_of_closedBall_subset (half_pos hr)
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a complete real inner product space, minimal width equals the infimum of
`C.innerSupportFun u + C.innerSupportFun (-u)` over unit vectors `u ∈ Metric.sphere 0 1`. -/
theorem minimalWidth_eq_sInf_innerSupportFun (C : ConvexBody E) :
    C.minimalWidth =
      sInf ((fun u : E ↦ C.innerSupportFun u + C.innerSupportFun (-u)) ''
        Metric.sphere (0 : E) 1) := by
  rw [minimalWidth_def]; congr 1; ext y; constructor
  · rintro ⟨f, hf, rfl⟩
    let u : E := (InnerProductSpace.toDual ℝ E).symm f
    refine ⟨u, by rw [mem_sphere_zero_iff_norm] at hf ⊢; simpa [u] using hf, ?_⟩
    have hf_eq : InnerProductSpace.toDual ℝ E u = f :=
      (InnerProductSpace.toDual ℝ E).apply_symm_apply f
    dsimp only
    rw [C.width_def, C.innerSupportFun_eq_supportFun_toDual u,
      C.innerSupportFun_eq_supportFun_toDual (-u), map_neg, hf_eq]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨InnerProductSpace.toDual ℝ E u,
      by rw [mem_sphere_zero_iff_norm] at hu ⊢; simpa using hu, ?_⟩
    dsimp only
    rw [C.width_def, C.innerSupportFun_eq_supportFun_toDual u,
      C.innerSupportFun_eq_supportFun_toDual (-u), map_neg]

end Inner

section ClosedBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- The minimal width of a closed ball `closedBall x₀ hr` in a nontrivial finite-dimensional real
normed space equals `2 * r`. -/
@[simp]
theorem minimalWidth_closedBall (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall x₀ _ hr).minimalWidth = 2 * r := by
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : E)
  obtain ⟨f₀, hf₀, _⟩ := exists_dual_vector ℝ x₁ (norm_ne_zero_iff.mpr hx₁)
  have hne : ((closedBall x₀ _ hr).width '' Metric.sphere (0 : StrongDual ℝ E) 1).Nonempty :=
    ⟨(closedBall x₀ _ hr).width f₀, f₀, mem_sphere_zero_iff_norm.mpr hf₀, rfl⟩
  rw [minimalWidth_def]
  refine le_antisymm ?_ (le_csInf hne fun _ ⟨f, hf, hfeq⟩ ↦ ?_)
  · refine csInf_le (closedBall x₀ _ hr).bddBelow_width_sphere
      ⟨f₀, mem_sphere_zero_iff_norm.mpr hf₀, ?_⟩
    rw [width_closedBall, hf₀, mul_one]
  · rw [← hfeq, width_closedBall, mem_sphere_zero_iff_norm.mp hf, mul_one]

end ClosedBall

end ConvexBody

namespace Convex.Plank

section RelativeWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The relative width $w(P) / w(C, u(P))$ of a plank `P` with respect to a convex body `C` in a
complete real inner product space `E`. (Totalized to `0` if `C` has directional width `0` along
`P.unitNormal`.) -/
noncomputable def relativeWidth (C : ConvexBody E) (P : Plank E) : ℝ :=
  P.width / C.width (InnerProductSpace.toDual ℝ E P.unitNormal)

/-- Definitional unfolding of `Convex.Plank.relativeWidth`. -/
lemma relativeWidth_def (C : ConvexBody E) (P : Plank E) :
    relativeWidth C P = P.width / C.width (InnerProductSpace.toDual ℝ E P.unitNormal) := rfl

/-- Relative plank width is nonnegative. -/
lemma relativeWidth_nonneg (C : ConvexBody E) (P : Plank E) : 0 ≤ relativeWidth C P :=
  div_nonneg P.width_nonneg (C.width_nonneg _)

/-- Inner-support-function expression for `Convex.Plank.relativeWidth`. -/
theorem relativeWidth_eq_div_innerSupportFun (C : ConvexBody E) (P : Plank E) :
    relativeWidth C P =
      P.width / (C.innerSupportFun P.unitNormal + C.innerSupportFun (-P.unitNormal)) := by
  rw [relativeWidth_def, ConvexBody.width_def, C.innerSupportFun_eq_supportFun_toDual,
    C.innerSupportFun_eq_supportFun_toDual, map_neg]

@[simp]
lemma relativeWidth_scaleWidth (C : ConvexBody E) (P : Plank E) {r : ℝ} (hr : 0 < r) :
    relativeWidth C (P.scaleWidth r hr) = r * relativeWidth C P := by
  rw [relativeWidth_def, width_scaleWidth, unitNormal_scaleWidth, relativeWidth_def]; ring

end RelativeWidth

end Convex.Plank

/-! ### 2. Bang's matrix and vector sign lemmas -/

section MatrixSigns

/-- Bang's matrix sign lemma: for any symmetric real matrix `H` with unit diagonal (`H i i = 1`)
and any vector `m` and nonnegative weights `w i ≥ 0`, there exists a sign assignment
`ε : ι → Bool` such that every row `i` satisfies
`w i ≤ |∑ j, H i j * (if ε j then 1 else -1) * w j - m i|`. -/
theorem Matrix.exists_signs_abs_sub_ge {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (hdiag : ∀ i, H i i = 1) (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ ε : ι → Bool, ∀ i, w i ≤ |∑ j, H i j * (if ε j then (1 : ℝ) else -1) * w j - m i| := by
  classical
  let s : Bool → ℝ := fun b ↦ if b then 1 else -1
  let y : (ι → Bool) → ι → ℝ := fun ε j ↦ s (ε j) * w j
  let obj : (ι → Bool) → ℝ := fun ε ↦
    (∑ a : ι, ∑ b : ι, H a b * y ε a * y ε b) - 2 * ∑ a : ι, m a * y ε a
  have huniv : (Finset.univ : Finset (ι → Bool)).Nonempty := ⟨fun _ ↦ true, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ obj huniv with ⟨ε, _, hmax⟩
  refine ⟨ε, fun i ↦ ?_⟩
  rcases eq_or_lt_of_le (hw i) with hwi0 | hwi_pos
  · rw [← hwi0]; exact abs_nonneg _
  let ε' : ι → Bool := Function.update ε i (!ε i)
  have hs_not : ∀ b : Bool, s (!b) = -s b := fun b ↦ by cases b <;> simp [s]
  have hs_sq : s (ε i) ^ 2 = 1 := by cases ε i <;> simp [s]
  have hs_abs : |s (ε i)| = 1 := by cases ε i <;> simp [s]
  have hy_i : y ε' i = -y ε i := by simp [y, ε', Function.update_self, hs_not]
  have hy_ne : ∀ {j : ι}, j ≠ i → y ε' j = y ε j := fun {j} hj ↦ by
    simp [y, ε', Function.update_of_ne hj]
  let S : Finset ι := Finset.univ.erase i
  have hquad_i :
      ∑ b : ι, (H i b * y ε i * y ε b - H i b * y ε' i * y ε' b) =
      2 * y ε i * ∑ b ∈ S, H i b * y ε b := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag_term : H i i * y ε i * y ε i - H i i * y ε' i * y ε' i = 0 := by rw [hy_i]; ring
    rw [hdiag_term, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb ↦ by rw [hy_i, hy_ne (Finset.mem_erase.mp hb).1]; ring
  have hquad_ne :
      ∑ a ∈ S, ∑ b : ι, (H a b * y ε a * y ε b - H a b * y ε' a * y ε' b) =
      2 * y ε i * ∑ a ∈ S, H i a * y ε a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    rw [Finset.sum_eq_single i]
    · rw [hy_i, hy_ne hai, hH.apply i a]; ring
    · intro b _ hbi; rw [hy_ne hai, hy_ne hbi]; ring
    · intro hi_not; exact absurd (Finset.mem_univ i) hi_not
  have hquad_diff :
      (∑ a : ι, ∑ b : ι, H a b * y ε a * y ε b) -
        (∑ a : ι, ∑ b : ι, H a b * y ε' a * y ε' b) =
      4 * y ε i * ∑ j ∈ S, H i j * y ε j := by
    have hsub1 : (∑ a : ι, ∑ b : ι, H a b * y ε a * y ε b) -
        (∑ a : ι, ∑ b : ι, H a b * y ε' a * y ε' b) =
        ∑ a : ι, ∑ b : ι, (H a b * y ε a * y ε b - H a b * y ε' a * y ε' b) := by
      simp only [Finset.sum_sub_distrib]
    rw [hsub1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hquad_i, hquad_ne]; ring
  have hlin_diff :
      2 * (∑ a : ι, m a * y ε a) - 2 * (∑ a : ι, m a * y ε' a) = 4 * y ε i * m i := by
    have hsub2 : (∑ a : ι, m a * y ε a) - (∑ a : ι, m a * y ε' a) =
        ∑ a : ι, (m a * y ε a - m a * y ε' a) := by rw [Finset.sum_sub_distrib]
    rw [show 2 * (∑ a : ι, m a * y ε a) - 2 * (∑ a : ι, m a * y ε' a) =
        2 * ((∑ a : ι, m a * y ε a) - (∑ a : ι, m a * y ε' a)) by ring, hsub2,
      Finset.sum_eq_single i]
    · rw [hy_i]; ring
    · intro a _ hai; rw [hy_ne hai]; ring
    · intro hi_not; exact absurd (Finset.mem_univ i) hi_not
  have hobj_diff :
      obj ε - obj ε' = 4 * w i * (s (ε i) * ((∑ j ∈ S, H i j * y ε j) - m i)) := by
    have hcalc : obj ε - obj ε' =
        ((∑ a : ι, ∑ b : ι, H a b * y ε a * y ε b) -
          (∑ a : ι, ∑ b : ι, H a b * y ε' a * y ε' b)) -
        (2 * (∑ a : ι, m a * y ε a) - 2 * (∑ a : ι, m a * y ε' a)) := by dsimp only [obj]; ring
    rw [hcalc, hquad_diff, hlin_diff]; dsimp only [y]; ring
  have hobj_nonneg : 0 ≤ obj ε - obj ε' := sub_nonneg.mpr (hmax ε' (Finset.mem_univ ε'))
  have hsign_nonneg : 0 ≤ s (ε i) * ((∑ j ∈ S, H i j * y ε j) - m i) := by
    have hw4 : 0 < 4 * w i := by positivity
    nlinarith
  have hrow_split : (∑ j : ι, H i j * s (ε j) * w j) - m i =
      s (ε i) * w i + ((∑ j ∈ S, H i j * y ε j) - m i) := by
    have hsum : (∑ j : ι, H i j * s (ε j) * w j) = ∑ j : ι, H i j * y ε j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [y, mul_assoc]
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag i, one_mul]
    dsimp only [y]; ring
  have hge_w : w i ≤ s (ε i) * ((∑ j : ι, H i j * s (ε j) * w j) - m i) := by
    rw [hrow_split]
    have hexpand : s (ε i) * (s (ε i) * w i + ((∑ j ∈ S, H i j * y ε j) - m i)) =
        w i + s (ε i) * ((∑ j ∈ S, H i j * y ε j) - m i) := by linear_combination w i * hs_sq
    linarith
  have habs_eq : |s (ε i) * ((∑ j : ι, H i j * s (ε j) * w j) - m i)| =
      |(∑ j : ι, H i j * s (ε j) * w j) - m i| := by rw [abs_mul, hs_abs, one_mul]
  exact hge_w.trans ((le_abs_self _).trans_eq habs_eq)

/-- Vector form of Bang's matrix sign lemma in a real inner product space: for any finite family
of unit vectors `u i`, shifts `m i`, and nonnegative weights `w i ≥ 0`, some sign choice `ε`
satisfies `w i ≤ |⟪∑ j, ((if ε j then 1 else -1) * w j) • u j, u i⟫ - m i|` for every `i`. -/
theorem InnerProductSpace.exists_signs_abs_inner_sub_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ ε : ι → Bool, ∀ i,
      w i ≤ |⟪∑ j, ((if ε j then (1 : ℝ) else -1) * w j) • u j, u i⟫ - m i| := by
  let H : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪u i, u j⟫
  have hH : H.IsSymm := Matrix.IsSymm.ext fun i j ↦ real_inner_comm (u i) (u j)
  have hdiag : ∀ i, H i i = 1 := fun i ↦ by simp [H, hu i]
  rcases Matrix.exists_signs_abs_sub_ge hH hdiag m w hw with ⟨ε, hε⟩
  refine ⟨ε, fun i ↦ ?_⟩
  have hinner : ⟪∑ j, ((if ε j then (1 : ℝ) else -1) * w j) • u j, u i⟫ =
      ∑ j, H i j * (if ε j then (1 : ℝ) else -1) * w j := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    dsimp only [H]; rw [Matrix.of_apply]; ring
  rw [hinner]
  exact hε i

end MatrixSigns

/-! ### 3. Bang's contraction lemma and Tarski's plank theorem -/

namespace ConvexBody

section ContractionAndTarski

private def homothetyBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (r : ℝ) (C : ConvexBody E) : ConvexBody E where
  carrier := AffineMap.homothety x₀ r '' (C : Set E)
  convex' := C.convex.affine_image (AffineMap.homothety x₀ r)
  isCompact' := C.isCompact.image <| by
    simpa [AffineMap.coe_homothety, vsub_eq_sub, vadd_eq_add] using
      (by fun_prop : Continuous fun p : E ↦ r • (p - x₀) + x₀)
  nonempty' := C.nonempty.image (AffineMap.homothety x₀ r)

private lemma supportFun_homothetyBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r : ℝ} (hr : 0 ≤ r) (C : ConvexBody E) (f : StrongDual ℝ E) :
    (homothetyBody x₀ r C).supportFun f = f ((1 - r) • x₀) + r * C.supportFun f := by
  have himg : f '' (homothetyBody x₀ r C : Set E) =
      (fun x ↦ f ((1 - r) • x₀) + r * f x) '' (C : Set E) := by
    change f '' (AffineMap.homothety x₀ r '' (C : Set E)) = _
    rw [← image_comp]
    refine image_congr fun x _ ↦ ?_
    have hpt : AffineMap.homothety x₀ r x = (1 - r) • x₀ + r • x := by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
    rw [Function.comp_apply, hpt, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [supportFun_def, himg]
  have hb : BddAbove ((fun x ↦ f ((1 - r) • x₀) + r * f x) '' (C : Set E)) :=
    (C.isCompact.image (continuous_const.add (continuous_const.mul f.continuous))).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le (C.nonempty.image _) fun _ ⟨x, hx, hxe⟩ ↦ ?_
    exact hxe ▸ add_le_add_right (mul_le_mul_of_nonneg_left (C.apply_le_supportFun f hx) hr) _
  · obtain ⟨x₁, hx₁⟩ := C.exists_mem_supportFace f
    rw [mem_supportFace] at hx₁
    calc f ((1 - r) • x₀) + r * C.supportFun f = f ((1 - r) • x₀) + r * f x₁ := by rw [hx₁.2]
      _ ≤ sSup ((fun x ↦ f ((1 - r) • x₀) + r * f x) '' (C : Set E)) :=
          le_csSup hb ⟨x₁, hx₁.1, rfl⟩

private lemma width_homothetyBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r : ℝ} (hr : 0 ≤ r) (C : ConvexBody E) (f : StrongDual ℝ E) :
    (homothetyBody x₀ r C).width f = r * C.width f := by
  rw [width_def, supportFun_homothetyBody x₀ hr, supportFun_homothetyBody x₀ hr, neg_apply,
    width_def]
  ring

private lemma minimalWidth_homothetyBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r : ℝ} (hr : 0 ≤ r) (C : ConvexBody E) :
    (homothetyBody x₀ r C).minimalWidth = r * C.minimalWidth := by
  rw [minimalWidth_def, minimalWidth_def]
  have himg : (homothetyBody x₀ r C).width '' Metric.sphere (0 : StrongDual ℝ E) 1 =
      (fun w ↦ r * w) '' (C.width '' Metric.sphere (0 : StrongDual ℝ E) 1) := by
    ext y; simp only [mem_image]; constructor
    · rintro ⟨f, hf, rfl⟩; exact ⟨C.width f, ⟨f, hf, rfl⟩, (width_homothetyBody x₀ hr C f).symm⟩
    · rintro ⟨w, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, width_homothetyBody x₀ hr C f⟩
  rw [himg]
  rcases (C.width '' Metric.sphere (0 : StrongDual ℝ E) 1).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, image_empty, Real.sInf_empty, mul_zero]
  rcases hr.eq_or_lt with rfl | hr_pos
  · obtain ⟨w₀, hw₀⟩ := hne
    have himg0 : (fun w : ℝ ↦ (0 : ℝ) * w) ''
        (C.width '' Metric.sphere (0 : StrongDual ℝ E) 1) = {(0 : ℝ)} := by
      ext z; simp only [mem_image, zero_mul, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨w₀, hw₀, hz.symm⟩⟩
    rw [himg0, csInf_singleton, zero_mul]
  · have hbdd' : BddBelow ((fun w : ℝ ↦ r * w) ''
        (C.width '' Metric.sphere (0 : StrongDual ℝ E) 1)) :=
      ⟨0, fun _ ⟨_, ⟨f, _, hf⟩, hz⟩ ↦ hz ▸ mul_nonneg hr_pos.le (hf ▸ C.width_nonneg f)⟩
    refine le_antisymm ?_ ?_
    · rw [mul_comm, ← div_le_iff₀ hr_pos]
      refine le_csInf hne fun w hw ↦ ?_
      rw [div_le_iff₀ hr_pos, mul_comm]
      exact csInf_le hbdd' ⟨w, hw, rfl⟩
    · refine le_csInf (hne.image _) fun _ ⟨w, hw, hweq⟩ ↦ ?_
      exact hweq ▸ mul_le_mul_of_nonneg_left (csInf_le C.bddBelow_width_sphere hw) hr_pos.le

/-- Bang's homothety contraction lemma (`lem1Bang`): if `C` is a convex body with positive minimal
width `0 < C.minimalWidth` and `2 * ‖v‖ ≤ C.minimalWidth`, then some translate of the homothetic
copy of `C` with ratio `(C.minimalWidth - 2 * ‖v‖) / C.minimalWidth` lies inside
`(v +ᵥ C) ∩ ((-v) +ᵥ C)`. -/
theorem homothety_subset_inter_vadd_neg_vadd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : ConvexBody E} (hC : 0 < C.minimalWidth) {v : E}
    (hv : 2 * ‖v‖ ≤ C.minimalWidth) :
    ∃ x₀ : E,
      (AffineMap.homothety x₀ ((C.minimalWidth - 2 * ‖v‖) / C.minimalWidth) '' (C : Set E)) ⊆
        (v +ᵥ (C : Set E)) ∩ ((-v) +ᵥ (C : Set E)) := by
  by_cases hv0 : v = 0
  · subst hv0; obtain ⟨x₀, _⟩ := C.nonempty
    refine ⟨x₀, ?_⟩
    rw [norm_zero, mul_zero, sub_zero, div_self hC.ne', AffineMap.homothety_one]; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have huv : ‖v‖ • u = v := by simp [u, smul_smul, hv_pos.ne']
  let K : Set (E × ℝ) := ((C : Set E) ×ˢ Icc 0 (Metric.diam (C : Set E))) ∩
      ((fun p : E × ℝ ↦ p.1 + p.2 • u) ⁻¹' (C : Set E))
  have hK_cpt : IsCompact K := (C.isCompact.prod isCompact_Icc).inter_right
    (C.isCompact.isClosed.preimage (continuous_fst.add (continuous_snd.smul continuous_const)))
  let S : Set ℝ := Prod.snd '' K
  obtain ⟨y₀, hy₀⟩ := C.nonempty
  have hS_ne : S.Nonempty :=
    ⟨0, ⟨(y₀, 0), ⟨⟨hy₀, left_mem_Icc.mpr Metric.diam_nonneg⟩, by simpa using hy₀⟩, rfl⟩⟩
  obtain ⟨ℓ, hℓ_mem, hℓ_max⟩ := (hK_cpt.image continuous_snd).exists_isMaxOn hS_ne continuousOn_id
  rcases hℓ_mem with ⟨⟨y, ℓ'⟩, ⟨⟨hyC, hℓ'0, _⟩, hyzC⟩, rfl⟩
  set z : E := y + ℓ' • u
  have hzC : z ∈ (C : Set E) := hyzC
  have hw_le_ℓ : C.minimalWidth ≤ ℓ' := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let C₂ : Set E := ((ℓ' + δ) • u) +ᵥ (C : Set E)
    have hdisj : Disjoint (C : Set E) C₂ := by
      rw [Set.disjoint_left]
      rintro w hwC ⟨y', hy'C, hwy⟩
      dsimp at hwy; rw [add_comm] at hwy
      have hwC' : y' + (ℓ' + δ) • u ∈ (C : Set E) := hwy ▸ hwC
      have hmemK : (y', ℓ' + δ) ∈ K := by
        refine ⟨⟨hy'C, by linarith, ?_⟩, hwC'⟩
        have hdist := Metric.dist_le_diam_of_mem C.isBounded hwC' hy'C
        rwa [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith),
          hu_norm, mul_one] at hdist
      have hle := hℓ_max ⟨(y', ℓ' + δ), hmemK, rfl⟩
      dsimp at hle; linarith
    obtain ⟨f, a, b, hf1, hab, hf2⟩ := geometric_hahn_banach_compact_closed C.convex C.isCompact
      (C.convex.vadd ((ℓ' + δ) • u)) (C.isCompact.vadd ((ℓ' + δ) • u)).isClosed hdisj
    have hf_ne : f ≠ 0 := by
      rintro rfl
      have h1 : (0 : ℝ) < a := by simpa using hf1 y hyC
      have h2 : b < (0 : ℝ) := by simpa using hf2 ((ℓ' + δ) • u + y) ⟨y, hyC, rfl⟩
      linarith
    have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    let g : StrongDual ℝ E := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hfnorm_pos.ne']
    obtain ⟨x₁, hx₁⟩ := C.exists_mem_supportFace g
    obtain ⟨x₂, hx₂⟩ := C.exists_mem_supportFace (-g)
    rw [mem_supportFace] at hx₁ hx₂
    have hfx₂ : b < f ((ℓ' + δ) • u + x₂) := hf2 ((ℓ' + δ) • u + x₂) ⟨x₂, hx₂.1, rfl⟩
    have hdiff_f : f x₁ - f x₂ < (ℓ' + δ) * f u := by
      rw [map_add, map_smul, smul_eq_mul] at hfx₂; linarith [hf1 x₁ hx₁.1]
    have hfu_le : f u ≤ ‖f‖ := (le_abs_self _).trans ((f.le_opNorm u).trans_eq (by rw [hu_norm,
      mul_one]))
    have hdiff_g : g x₁ + (-g) x₂ < ℓ' + δ := by
      have hmul := mul_lt_mul_of_pos_left hdiff_f (inv_pos.mpr hfnorm_pos)
      have hrhs : ‖f‖⁻¹ * ((ℓ' + δ) * f u) ≤ ℓ' + δ := by
        calc ‖f‖⁻¹ * ((ℓ' + δ) * f u) = (ℓ' + δ) * (‖f‖⁻¹ * f u) := by ring
          _ ≤ (ℓ' + δ) * (‖f‖⁻¹ * ‖f‖) := by gcongr
          _ = ℓ' + δ := by rw [inv_mul_cancel₀ hfnorm_pos.ne', mul_one]
      have hlhs : ‖f‖⁻¹ * (f x₁ - f x₂) = g x₁ + (-g) x₂ := by
        simp [g, sub_eq_add_neg]; ring
      linarith
    have hwidth_g : C.width g < ℓ' + δ := by rw [width_def, ← hx₁.2, ← hx₂.2]; exact hdiff_g
    exact (C.minimalWidth_le_width hg_norm).trans_lt hwidth_g |>.le
  have hℓ_pos : 0 < ℓ' := lt_of_lt_of_le hC hw_le_ℓ
  let x₀ : E := (1 / 2 : ℝ) • (y + z)
  have hx₀C : x₀ ∈ (C : Set E) := by
    simpa [x₀, smul_add] using C.convex hyC hzC (by norm_num) (by norm_num) (by norm_num)
  let r : ℝ := (C.minimalWidth - 2 * ‖v‖) / C.minimalWidth
  let r' : ℝ := (ℓ' - 2 * ‖v‖) / ℓ'
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hv) hC.le
  have hr_le_r' : r ≤ r' := by
    dsimp only [r, r']
    rw [sub_div, sub_div, div_self hC.ne', div_self hℓ_pos.ne']
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * ‖v‖) hC hw_le_ℓ]
  have hr'0 : 0 ≤ r' := hr0.trans hr_le_r'
  have hr'1 : r' ≤ 1 := by dsimp only [r']; rw [div_le_one hℓ_pos]; linarith
  have hbig : ∀ x ∈ (C : Set E),
      AffineMap.homothety x₀ r' x ∈ (v +ᵥ (C : Set E)) ∩ ((-v) +ᵥ (C : Set E)) := by
    intro x hxC
    have hx₀_y : x₀ = y + (ℓ' / 2) • u := by dsimp only [x₀, z]; module
    have hx₀_z : x₀ = z - (ℓ' / 2) • u := by dsimp only [x₀, z]; module
    have hc1 : (1 - r') * (ℓ' / 2) - ‖v‖ = 0 := by
      dsimp only [r']; field_simp [hℓ_pos.ne']; ring
    have h1 : AffineMap.homothety x₀ r' x - v = (1 - r') • y + r' • x := by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, hx₀_y, ← huv]
      calc r' • (x - (y + (ℓ' / 2) • u)) + (y + (ℓ' / 2) • u) - ‖v‖ • u
          = (1 - r') • y + r' • x + ((1 - r') * (ℓ' / 2) - ‖v‖) • u := by module
        _ = (1 - r') • y + r' • x := by rw [hc1, zero_smul, add_zero]
    have h2 : AffineMap.homothety x₀ r' x - (-v) = (1 - r') • z + r' • x := by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sub_neg_eq_add, hx₀_z, ← huv]
      calc r' • (x - (z - (ℓ' / 2) • u)) + (z - (ℓ' / 2) • u) + ‖v‖ • u
          = (1 - r') • z + r' • x + (-((1 - r') * (ℓ' / 2) - ‖v‖)) • u := by module
        _ = (1 - r') • z + r' • x := by rw [hc1, neg_zero, zero_smul, add_zero]
    refine ⟨?_, ?_⟩
    · rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, h1]
      exact C.convex hyC hxC (sub_nonneg.mpr hr'1) hr'0 (by ring)
    · rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, h2]
      exact C.convex hzC hxC (sub_nonneg.mpr hr'1) hr'0 (by ring)
  refine ⟨x₀, ?_⟩
  rintro _ ⟨x, hxC, rfl⟩
  change AffineMap.homothety x₀ r x ∈ (v +ᵥ (C : Set E)) ∩ ((-v) +ᵥ (C : Set E))
  rcases hr'0.eq_or_lt with hr'0_eq | hr'_pos
  · have hr_eq : r = 0 := le_antisymm (hr_le_r'.trans_eq hr'0_eq.symm) hr0
    rw [hr_eq, AffineMap.homothety_zero, AffineMap.const_apply]
    simpa [hr'0_eq] using hbig x₀ hx₀C
  · let t : ℝ := r / r'
    let x'' : E := (1 - t) • x₀ + t • x
    have hx''C : x'' ∈ (C : Set E) := C.convex hx₀C hxC
      (sub_nonneg.mpr ((div_le_one hr'_pos).mpr hr_le_r')) (div_nonneg hr0 hr'_pos.le) (by ring)
    have hcomp : AffineMap.homothety x₀ r x = AffineMap.homothety x₀ r' x'' := by
      have hmul : r' * t = r := mul_div_cancel₀ r hr'_pos.ne'
      calc AffineMap.homothety x₀ r x = r • (x - x₀) + x₀ := by
            rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
        _ = r' • (t • (x - x₀)) + x₀ := by rw [← mul_smul, hmul]
        _ = r' • (x'' - x₀) + x₀ := by congr 2; dsimp only [x'']; module
        _ = AffineMap.homothety x₀ r' x'' := by
            rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    rw [hcomp]; exact hbig x'' hx''C

private lemma exists_add_sum_signs_smul_mem_fin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∀ (n : ℕ) (C : ConvexBody E) (v : Fin n → E),
      (∑ i : Fin n, 2 * ‖v i‖ < C.minimalWidth) →
      ∃ x₀ : E, ∀ ε : Fin n → Bool,
        x₀ + ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • v i ∈ (C : Set E)
  | 0, C, _, _ => let ⟨x₀, hx₀⟩ := C.nonempty; ⟨x₀, fun _ ↦ by simpa using hx₀⟩
  | n + 1, C, v, hv => by
      have hv_split : 2 * ‖v 0‖ + ∑ i : Fin n, 2 * ‖v i.succ‖ < C.minimalWidth := by
        simpa [Fin.sum_univ_succ] using hv
      have hrest_nonneg : 0 ≤ ∑ i : Fin n, 2 * ‖v i.succ‖ :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      have hv0_lt : 2 * ‖v 0‖ < C.minimalWidth := by linarith
      have hC_pos : 0 < C.minimalWidth := lt_of_le_of_lt (by positivity) hv0_lt
      let r : ℝ := (C.minimalWidth - 2 * ‖v 0‖) / C.minimalWidth
      have hr_pos : 0 < r := div_pos (sub_pos.mpr hv0_lt) hC_pos
      rcases homothety_subset_inter_vadd_neg_vadd hC_pos hv0_lt.le with ⟨c₀, hc₀⟩
      let C' : ConvexBody E := homothetyBody c₀ r C
      have hC'_width : C'.minimalWidth = C.minimalWidth - 2 * ‖v 0‖ := by
        rw [minimalWidth_homothetyBody c₀ hr_pos.le C]; dsimp only [r]; field_simp [hC_pos.ne']
      rcases exists_add_sum_signs_smul_mem_fin n C' (fun i ↦ v i.succ) (by linarith) with
        ⟨x₀, hx₀⟩
      refine ⟨x₀, fun ε ↦ ?_⟩
      let ε' : Fin n → Bool := fun i ↦ ε i.succ
      have hyC' := hc₀ (hx₀ ε')
      have hsum_eq :
          x₀ + ∑ i : Fin (n + 1), (if ε i then (1 : ℝ) else -1) • v i =
          (x₀ + ∑ i : Fin n, (if ε' i then (1 : ℝ) else -1) • v i.succ) +
            (if ε 0 then (1 : ℝ) else -1) • v 0 := by
        rw [Fin.sum_univ_succ]; simp only [ε']; abel
      rw [hsum_eq]
      cases hε0 : ε 0
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
        rcases hyC'.1 with ⟨z, hz, hzy⟩
        dsimp only at hzy; rw [vadd_eq_add] at hzy
        rwa [show x₀ + ∑ i : Fin n, (if ε' i then (1 : ℝ) else -1) • v i.succ + -v 0 = z by
          rw [← hzy]; abel]
      · simp only [↓reduceIte, one_smul]
        rcases hyC'.2 with ⟨z, hz, hzy⟩
        dsimp only at hzy; rw [vadd_eq_add] at hzy
        rwa [show x₀ + ∑ i : Fin n, (if ε' i then (1 : ℝ) else -1) • v i.succ + v 0 = z by
          rw [← hzy]; abel]

/-- Iterated Bang contraction lemma: if a finite indexed family `v : ι → E` satisfies
`∑ i, 2 * ‖v i‖ < C.minimalWidth`, then some translate of the signed-sum zonotope vertices
`{∑ i, ± v i}` lies inside `C`. -/
theorem exists_add_sum_signs_smul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {C : ConvexBody E} {v : ι → E}
    (hv : ∑ i : ι, 2 * ‖v i‖ < C.minimalWidth) :
    ∃ x₀ : E, ∀ ε : ι → Bool,
      x₀ + ∑ i : ι, (if ε i then (1 : ℝ) else -1) • v i ∈ (C : Set E) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hv_fin : ∑ k : Fin (Fintype.card ι), 2 * ‖v (e.symm k)‖ < C.minimalWidth := by
    simpa [← Fintype.sum_equiv e.symm (fun k ↦ 2 * ‖v (e.symm k)‖) (fun i ↦ 2 * ‖v i‖)
      fun _ ↦ rfl] using hv
  rcases exists_add_sum_signs_smul_mem_fin (Fintype.card ι) C (v ∘ e.symm) hv_fin with
    ⟨x₀, hx₀⟩
  refine ⟨x₀, fun ε ↦ ?_⟩
  have hsum : ∑ i : ι, (if ε i then (1 : ℝ) else -1) • v i =
      ∑ k : Fin (Fintype.card ι), (if ε (e.symm k) then (1 : ℝ) else -1) • (v ∘ e.symm) k :=
    (Fintype.sum_equiv e.symm _ _ fun k ↦ by simp).symm
  rw [hsum]; exact hx₀ (fun k ↦ ε (e.symm k))

/-- **Tarski's Plank Theorem** (Bang, 1951): any finite collection `P` of closed planks covering a
convex body `C` in a real inner product space has total width at least `C.minimalWidth`. -/
theorem minimalWidth_le_totalWidth_of_closedCovers {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ConvexBody E} {P : Finset (Convex.Plank E)}
    (hP : Convex.Plank.ClosedCovers P (C : Set E)) :
    C.minimalWidth ≤ Convex.Plank.totalWidth P := by
  refine Convex.Plank.le_totalWidth_of_closedCovers_of_forall_openCovers ?_ hP
  intro P' hP'
  by_contra hlt; push Not at hlt
  let v : P' → E := fun p ↦ (1 / 2 : ℝ) • p.val.crossNormal
  have hv_sum : ∑ p : P', 2 * ‖v p‖ = Convex.Plank.totalWidth P' := by
    rw [Convex.Plank.totalWidth_def, ← Finset.sum_coe_sort P' (fun p ↦ p.width)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [v, norm_smul, Convex.Plank.width_def]
  rcases exists_add_sum_signs_smul_mem (hv_sum.symm ▸ hlt) with ⟨x₀, hx₀⟩
  rcases Convex.Plank.exists_bangPoint_add_notMem_openSet (fun p : P' ↦ p.val) x₀ with ⟨ε, hε⟩
  have hbang_eq : Convex.Plank.bangPoint (fun p : P' ↦ p.val) ε =
      ∑ p : P', (if ε p then (1 : ℝ) else -1) • v p := by
    rw [Convex.Plank.bangPoint_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [v]; cases ε p <;> simp [smul_smul]
  have hx_mem : x₀ + Convex.Plank.bangPoint (fun p : P' ↦ p.val) ε ∈ (C : Set E) := by
    rw [hbang_eq]; exact hx₀ ε
  rcases (Convex.Plank.openCovers_iff P' (C : Set E)).mp hP' _ hx_mem with ⟨p, hp, hxp⟩
  exact hε ⟨p, hp⟩ hxp

end ContractionAndTarski

end ConvexBody

/-! ### 4. Bang's affine plank conjecture and Alexander's conjecture -/

namespace Convex

section Conjectures

/-- Dimension-`d` instance of Bang's affine plank conjecture (1951): for every convex body `C`
with nonempty interior in `EuclideanSpace ℝ (Fin d)` and every finite closed-plank covering `P` of
`C`, the sum of relative widths `∑ p ∈ P, Plank.relativeWidth C p` is at least `1`. -/
def BangPlankConjectureAt (d : ℕ) : Prop :=
  ∀ (C : ConvexBody (EuclideanSpace ℝ (Fin d))),
    (interior (C : Set (EuclideanSpace ℝ (Fin d)))).Nonempty →
    ∀ P : Finset (Plank (EuclideanSpace ℝ (Fin d))),
      Plank.ClosedCovers P (C : Set (EuclideanSpace ℝ (Fin d))) →
      1 ≤ ∑ p ∈ P, Plank.relativeWidth C p

lemma bangPlankConjectureAt_def (d : ℕ) :
    BangPlankConjectureAt d =
      (∀ (C : ConvexBody (EuclideanSpace ℝ (Fin d))),
        (interior (C : Set (EuclideanSpace ℝ (Fin d)))).Nonempty →
        ∀ P : Finset (Plank (EuclideanSpace ℝ (Fin d))),
          Plank.ClosedCovers P (C : Set (EuclideanSpace ℝ (Fin d))) →
          1 ≤ ∑ p ∈ P, Plank.relativeWidth C p) := rfl

lemma bangPlankConjectureAt_iff (d : ℕ) :
    BangPlankConjectureAt d ↔
      ∀ (C : ConvexBody (EuclideanSpace ℝ (Fin d))),
        (interior (C : Set (EuclideanSpace ℝ (Fin d)))).Nonempty →
        ∀ P : Finset (Plank (EuclideanSpace ℝ (Fin d))),
          Plank.ClosedCovers P (C : Set (EuclideanSpace ℝ (Fin d))) →
          1 ≤ ∑ p ∈ P, Plank.relativeWidth C p := Iff.rfl

/-- Bang's affine plank conjecture (1951): `BangPlankConjectureAt d` holds in every dimension
`d : ℕ`. -/
def BangPlankConjecture : Prop := ∀ d : ℕ, BangPlankConjectureAt d

lemma bangPlankConjecture_def :
    BangPlankConjecture = ∀ d : ℕ, BangPlankConjectureAt d := rfl

lemma bangPlankConjecture_iff :
    BangPlankConjecture ↔ ∀ d : ℕ, BangPlankConjectureAt d := Iff.rfl

/-- Unconditional `d = 0` case of Bang's affine plank conjecture (no planks exist in dimension `0`,
while every convex body is nonempty). -/
theorem bangPlankConjectureAt_zero : BangPlankConjectureAt 0 := by
  intro C _ P hP
  obtain ⟨x, hx⟩ := C.nonempty
  rcases (Plank.closedCovers_iff P (C : Set (EuclideanSpace ℝ (Fin 0)))).mp hP x hx with
    ⟨p, _, _⟩
  exact absurd (Subsingleton.elim p.crossNormal 0) p.crossNormal_ne_zero

private lemma euclideanFinOne_unit_eq (u : EuclideanSpace ℝ (Fin 1)) (hu : ‖u‖ = 1) :
    u = EuclideanSpace.single 0 1 ∨ u = -EuclideanSpace.single 0 1 := by
  have hu_sq : (u 0) ^ 2 = 1 := by
    have hnorm := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Finset.sum_singleton] at hnorm
    simpa using hnorm
  rcases sq_eq_one_iff.mp hu_sq with h1 | h1
  · left; ext i; fin_cases i; simp [h1]
  · right; ext i; fin_cases i; simp [h1]

/-- Unconditional `d = 1` case of Bang's affine plank conjecture (all unit vectors in `ℝ¹` are
`±e₀`, so directional width equals minimal width and Tarski's plank theorem applies). -/
theorem bangPlankConjectureAt_one : BangPlankConjectureAt 1 := by
  intro C hC P hP
  have hw_pos : 0 < C.minimalWidth := C.minimalWidth_pos_of_nonempty_interior hC
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hw_eq : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = 1 →
      C.width (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) u) = C.minimalWidth := by
    intro u hu
    have hconst : C.width (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) u) =
        C.width (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀) := by
      rcases euclideanFinOne_unit_eq u hu with rfl | rfl
      · rfl
      · rw [map_neg, ConvexBody.width_neg]
    rw [hconst, C.minimalWidth_eq_sInf_innerSupportFun]
    have himg : (fun v : EuclideanSpace ℝ (Fin 1) ↦
          C.innerSupportFun v + C.innerSupportFun (-v)) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 =
        {C.width (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀)} := by
      ext y; simp only [mem_image, mem_sphere_zero_iff_norm, mem_singleton_iff]; constructor
      · rintro ⟨v, hv, rfl⟩
        rw [C.width_def, C.innerSupportFun_eq_supportFun_toDual,
          C.innerSupportFun_eq_supportFun_toDual, map_neg]
        rcases euclideanFinOne_unit_eq v hv with rfl | rfl
        · rfl
        · rw [map_neg, neg_neg, add_comm]
      · rintro rfl
        refine ⟨e₀, by simp [e₀, PiLp.norm_single], ?_⟩
        rw [C.width_def, C.innerSupportFun_eq_supportFun_toDual,
          C.innerSupportFun_eq_supportFun_toDual, map_neg]
    rw [himg, csInf_singleton]
  have hsum : ∑ p ∈ P, Plank.relativeWidth C p = Plank.totalWidth P / C.minimalWidth := by
    rw [Plank.totalWidth_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ ↦
      by rw [Plank.relativeWidth_def, hw_eq p.unitNormal p.norm_unitNormal]
  rw [hsum, one_le_div hw_pos]
  exact C.minimalWidth_le_totalWidth_of_closedCovers hP

/-- Single-plank (`n = 1`) case of Bang's affine plank conjecture in any complete real inner
product space: if `{p}` closed-covers a convex body `C` with nonempty interior, then
`1 ≤ Plank.relativeWidth C p`. -/
theorem one_le_relativeWidth_of_closedCovers_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : ConvexBody E}
    (hC : (interior (C : Set E)).Nonempty) {p : Plank E}
    (hp : Plank.ClosedCovers ({p} : Finset (Plank E)) (C : Set E)) :
    1 ≤ Plank.relativeWidth C p := by
  have : Nontrivial E := nontrivial_of_ne p.crossNormal 0 p.crossNormal_ne_zero
  have hw_pos : 0 < C.width (InnerProductSpace.toDual ℝ E p.unitNormal) :=
    lt_of_lt_of_le (C.minimalWidth_pos_of_nonempty_interior hC)
      (C.minimalWidth_le_width (by simp [p.norm_unitNormal]))
  have hC_sub : (C : Set E) ⊆ p.closedSet := by
    intro x hx
    rcases (Plank.closedCovers_iff {p} (C : Set E)).mp hp x hx with ⟨q, hq, hxq⟩
    rw [Finset.mem_singleton] at hq; exact hq ▸ hxq
  have h1 : C.innerSupportFun p.unitNormal ≤ p.shift + p.width / 2 := by
    rw [C.innerSupportFun_le_iff]; intro x hx
    have hmem := (Plank.mem_closedSet_iff p x).mp (hC_sub hx); rw [abs_le] at hmem; linarith
  have h2 : C.innerSupportFun (-p.unitNormal) ≤ -(p.shift - p.width / 2) := by
    rw [C.innerSupportFun_le_iff]; intro x hx
    have hmem := (Plank.mem_closedSet_iff p x).mp (hC_sub hx); rw [abs_le] at hmem
    rw [inner_neg_right]; linarith
  have hle : C.width (InnerProductSpace.toDual ℝ E p.unitNormal) ≤ p.width := by
    rw [ConvexBody.width_def, ← C.innerSupportFun_eq_supportFun_toDual,
      ← map_neg (InnerProductSpace.toDual ℝ E), ← C.innerSupportFun_eq_supportFun_toDual]
    linarith
  rw [Plank.relativeWidth_def, one_le_div hw_pos]; exact hle

/-- Dimension-`d` instance of Alexander's hyperplane-slicing reformulation of Bang's plank
conjecture: for any convex body `C ⊆ ℝ^d`, any `n ≥ 1`, and any `n - 1` hyperplanes
`{x | ⟪x, u i⟫ = t i}` with unit normals `u i`, some translate `x₀ +ᵥ ((1 / n : ℝ) • C)` lies
inside `C` and on a single closed side of each hyperplane. -/
def AlexanderPlankConjectureAt (d : ℕ) : Prop :=
  ∀ (C : ConvexBody (EuclideanSpace ℝ (Fin d))) {n : ℕ}, 1 ≤ n →
    ∀ (u : Fin (n - 1) → EuclideanSpace ℝ (Fin d)), (∀ i, ‖u i‖ = 1) →
    ∀ (t : Fin (n - 1) → ℝ),
    ∃ x₀ : EuclideanSpace ℝ (Fin d),
      (x₀ +ᵥ ((1 / (n : ℝ)) • (C : Set (EuclideanSpace ℝ (Fin d))))) ⊆ (C : Set _) ∧
      ∀ i : Fin (n - 1),
        (∀ x ∈ x₀ +ᵥ ((1 / (n : ℝ)) • (C : Set (EuclideanSpace ℝ (Fin d)))),
          ⟪x, u i⟫ ≤ t i) ∨
        (∀ x ∈ x₀ +ᵥ ((1 / (n : ℝ)) • (C : Set (EuclideanSpace ℝ (Fin d)))),
          t i ≤ ⟪x, u i⟫)

lemma alexanderPlankConjectureAt_def (d : ℕ) :
    AlexanderPlankConjectureAt d =
      (∀ (C : ConvexBody (EuclideanSpace ℝ (Fin d))) {n : ℕ}, 1 ≤ n →
        ∀ (u : Fin (n - 1) → EuclideanSpace ℝ (Fin d)), (∀ i, ‖u i‖ = 1) →
        ∀ (t : Fin (n - 1) → ℝ),
        ∃ x₀ : EuclideanSpace ℝ (Fin d),
          (x₀ +ᵥ ((1 / (n : ℝ)) • (C : Set (EuclideanSpace ℝ (Fin d))))) ⊆ (C : Set _) ∧
          ∀ i : Fin (n - 1),
            (∀ x ∈ x₀ +ᵥ ((1 / (n : ℝ)) • (C : Set (EuclideanSpace ℝ (Fin d)))),
              ⟪x, u i⟫ ≤ t i) ∨
            (∀ x ∈ x₀ +ᵥ ((1 / (n : ℝ)) • (C : Set (EuclideanSpace ℝ (Fin d)))),
              t i ≤ ⟪x, u i⟫)) := rfl

lemma alexanderPlankConjectureAt_iff (d : ℕ) :
    AlexanderPlankConjectureAt d ↔
      ∀ (C : ConvexBody (EuclideanSpace ℝ (Fin d))) {n : ℕ}, 1 ≤ n →
        ∀ (u : Fin (n - 1) → EuclideanSpace ℝ (Fin d)), (∀ i, ‖u i‖ = 1) →
        ∀ (t : Fin (n - 1) → ℝ),
        ∃ x₀ : EuclideanSpace ℝ (Fin d),
          (x₀ +ᵥ ((1 / (n : ℝ)) • (C : Set (EuclideanSpace ℝ (Fin d))))) ⊆ (C : Set _) ∧
          ∀ i : Fin (n - 1),
            (∀ x ∈ x₀ +ᵥ ((1 / (n : ℝ)) • (C : Set (EuclideanSpace ℝ (Fin d)))),
              ⟪x, u i⟫ ≤ t i) ∨
            (∀ x ∈ x₀ +ᵥ ((1 / (n : ℝ)) • (C : Set (EuclideanSpace ℝ (Fin d)))),
              t i ≤ ⟪x, u i⟫) := Iff.rfl

/-- Alexander's hyperplane-slicing conjecture: `AlexanderPlankConjectureAt d` holds in every
dimension `d : ℕ`. -/
def AlexanderPlankConjecture : Prop := ∀ d : ℕ, AlexanderPlankConjectureAt d

lemma alexanderPlankConjecture_def :
    AlexanderPlankConjecture = ∀ d : ℕ, AlexanderPlankConjectureAt d := rfl

lemma alexanderPlankConjecture_iff :
    AlexanderPlankConjecture ↔ ∀ d : ℕ, AlexanderPlankConjectureAt d := Iff.rfl

/-- Unconditional `d = 0` case of Alexander's hyperplane-slicing conjecture. -/
theorem alexanderPlankConjectureAt_zero : AlexanderPlankConjectureAt 0 := by
  intro C _ _ u _ t
  obtain ⟨y, hy⟩ := C.nonempty
  refine ⟨0, fun x _ ↦ Subsingleton.elim x y ▸ hy, fun i ↦ ?_⟩
  rcases le_total (0 : ℝ) (t i) with ht | ht
  · left; intro x _; simpa [Subsingleton.elim x 0] using ht
  · right; intro x _; simpa [Subsingleton.elim x 0] using ht

/-- Unconditional `n = 1` (`0` hyperplanes) base case of Alexander's conjecture in any real inner
product space `E`. -/
theorem exists_vadd_smul_subset_one_sub_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : ConvexBody E) (u : Fin (1 - 1) → E)
    (t : Fin (1 - 1) → ℝ) :
    ∃ x₀ : E,
      (x₀ +ᵥ ((1 / (1 : ℝ)) • (C : Set E))) ⊆ (C : Set E) ∧
      ∀ i : Fin (1 - 1),
        (∀ x ∈ x₀ +ᵥ ((1 / (1 : ℝ)) • (C : Set E)), ⟪x, u i⟫ ≤ t i) ∨
        (∀ x ∈ x₀ +ᵥ ((1 / (1 : ℝ)) • (C : Set E)), t i ≤ ⟪x, u i⟫) :=
  ⟨0, fun _ hx ↦ by simpa using hx, fun i ↦ Fin.elim0 i⟩

end Conjectures

/-! ### 5. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity witness: the closed unit disk in `EuclideanSpace ℝ (Fin 2)` has minimal width
`2`. -/
theorem minimalWidth_unitBall_euclideanFinTwo :
    (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).minimalWidth = 2 := by
  rw [ConvexBody.minimalWidth_closedBall]; norm_num

/-- Non-vacuity witness: the horizontal unit-width plank `unitHorizPlank2` has relative width
`1 / 2` with respect to the closed unit disk in `EuclideanSpace ℝ (Fin 2)`. -/
theorem relativeWidth_unitHorizPlank2_unitBall :
    Plank.relativeWidth (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one)
      Plank.unitHorizPlank2 = 1 / 2 := by
  rw [Plank.relativeWidth_def, Plank.width_unitHorizPlank2, ConvexBody.width_closedBall]
  simp

/-- Sharpness witness for Tarski's plank theorem in `EuclideanSpace ℝ (Fin 2)`: the closed disk of
radius `1 / 2` centered at `(1 / 2, 0)` has minimal width `1`, is closed-covered by
`{unitHorizPlank2}`, and attains exact equality `totalWidth {unitHorizPlank2} = minimalWidth`. -/
theorem tarski_sharpness_unitHorizPlank2 :
    let C := ConvexBody.closedBall (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ))
      _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    C.minimalWidth = 1 ∧
      Plank.ClosedCovers {Plank.unitHorizPlank2} (C : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Plank.totalWidth {Plank.unitHorizPlank2} = C.minimalWidth := by
  dsimp only
  have hmw :
      (ConvexBody.closedBall (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ))
        _ (by norm_num : (0 : ℝ) ≤ 1 / 2)).minimalWidth = 1 := by
    rw [ConvexBody.minimalWidth_closedBall]; norm_num
  refine ⟨hmw, ?_, by simp⟩
  simpa [ConvexBody.coe_closedBall] using Plank.closedCovers_singleton_unitHorizPlank2_closedBall

/-- Negative sharpness witness: scaling `unitHorizPlank2` by any `0 < w < 1` fails to closed-cover
the closed disk of radius `1 / 2` centered at `(1 / 2, 0)`. -/
theorem not_closedCovers_scaleWidth_unitHorizPlank2_of_lt_one {w : ℝ} (hw0 : 0 < w)
    (hw1 : w < 1) :
    ¬ Plank.ClosedCovers {Plank.unitHorizPlank2.scaleWidth w hw0}
      (ConvexBody.closedBall (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ))
        _ (by norm_num : (0 : ℝ) ≤ 1 / 2) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcov
  have hle := ConvexBody.minimalWidth_le_totalWidth_of_closedCovers hcov
  rw [ConvexBody.minimalWidth_closedBall] at hle
  simp only [Plank.totalWidth_singleton, Plank.width_scaleWidth, Plank.width_unitHorizPlank2,
    mul_one] at hle
  linarith

end Witnesses

end Convex
