/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BregmanIteration

/-!
# Convex McShane–Whitney Extension and Quadratic Pushback Lemma

Two foundational tools for nonsmooth convex optimization:

1. **Convex McShane–Whitney / infimal-convolution extension** on an arbitrary real normed space `E`:
   for nonempty `Y ⊆ E`, `0 ≤ L`, and `f : E → ℝ` that is `L`-Lipschitz on `Y`, the infimal
   convolution `x ↦ inf_{w ∈ Y} (f w + L * ‖x - w‖)` agrees with `f` on `Y`, is globally
   `L`-Lipschitz on `E`, is the largest globally `L`-Lipschitz minorant of `f` on `Y`, and is
   globally convex on `E` whenever `Y` is convex and `f` is convex on `Y`. On a real inner product
   space `H`, every global Hilbert subgradient (`Optimization.hilbertSubdiff`) of a globally
   `L`-Lipschitz function—hence of the extension—has norm at most `L`; conversely, a uniform
   subgradient norm bound `L` on `Y` implies `L`-Lipschitz continuity on `Y`.
2. **Quadratic Pushback Lemma** on an arbitrary real inner product space `H`: for convex `r` on a
   convex set `Y` and `0 < ζ`, any minimizer `y ∈ Y` of `x ↦ r x + ζ * ‖x - xTilde‖ ^ 2` satisfies
   `r y + ζ * ‖y - xTilde‖ ^ 2 ≤ r z + ζ * ‖z - xTilde‖ ^ 2 - ζ * ‖z - y‖ ^ 2` for all `z ∈ Y`, and
   is therefore unique.

## Main declarations

- **Convex McShane–Whitney extension**: `convexMcShaneExtension`, `convexMcShaneExtension_def`,
  `convexMcShaneExtension_empty`, `convexMcShaneExtension_singleton`,
  `convexMcShaneExtension_zero_lip`, `bddBelow_convexMcShaneRange`, `convexMcShaneExtension_le`,
  `le_convexMcShaneExtension`, `convexMcShaneExtension_eq_of_mem`,
  `le_convexMcShaneExtension_of_lipschitz`, `abs_convexMcShaneExtension_sub_le`,
  `lipschitzWith_convexMcShaneExtension`, `convexOn_convexMcShaneExtension`.
- **Hilbert subgradient bounds**: `norm_le_of_mem_hilbertSubdiff_of_lipschitz`,
  `norm_le_of_mem_hilbertSubdiff_convexMcShaneExtension`,
  `abs_sub_le_of_forall_exists_mem_hilbertSubdiff`,
  `mem_hilbertSubdiff_convexMcShaneExtension_iff_of_mem`.
- **Quadratic pushback lemma**: `quadratic_pushback_le`, `eq_of_isMinOn_add_mul_norm_sq`.

## References

* Kamiar Asgari, Michael J. Neely, *Nonsmooth Projection-Free Optimization with Functional
  Constraints*, arXiv:2311.11180 (2023) (source licensed under CC BY 4.0).
-/

open Set
open scoped NNReal InnerProductSpace

namespace NonsmoothOptimization

/-! ### Convex McShane–Whitney / Infimal-Convolution Extension -/

section ConvexMcShane

variable {E : Type*} [NormedAddCommGroup E]

/-- The convex McShane–Whitney (infimal-convolution) extension of `f : E → ℝ` from `Y : Set E`
with slope parameter `L : ℝ`, defined by `x ↦ inf_{w ∈ Y} (f w + L * ‖x - w‖)`. -/
@[expose]
public noncomputable def convexMcShaneExtension (Y : Set E) (L : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  sInf ((fun w ↦ f w + L * ‖x - w‖) '' Y)

/-- Definitional unfolding of `convexMcShaneExtension`. -/
public theorem convexMcShaneExtension_def (Y : Set E) (L : ℝ) (f : E → ℝ) (x : E) :
    convexMcShaneExtension Y L f x = sInf ((fun w ↦ f w + L * ‖x - w‖) '' Y) := rfl

@[simp, grind =]
public theorem convexMcShaneExtension_empty (L : ℝ) (f : E → ℝ) (x : E) :
    convexMcShaneExtension (∅ : Set E) L f x = 0 := by simp [convexMcShaneExtension_def]

@[simp, grind =]
public theorem convexMcShaneExtension_singleton (w : E) (L : ℝ) (f : E → ℝ) (x : E) :
    convexMcShaneExtension ({w} : Set E) L f x = f w + L * ‖x - w‖ := by
  simp [convexMcShaneExtension_def]

@[simp, grind =]
public theorem convexMcShaneExtension_zero_lip (Y : Set E) (f : E → ℝ) (x : E) :
    convexMcShaneExtension Y 0 f x = sInf (f '' Y) := by simp [convexMcShaneExtension_def]

private lemma sub_mul_norm_le_add_mul_norm {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {w u : E} (hw : w ∈ Y) (hu : u ∈ Y) (x : E) :
    f w - L * ‖x - w‖ ≤ f u + L * ‖x - u‖ := by
  have h1 : f w - f u ≤ L * ‖w - u‖ := (le_abs_self _).trans (hlip w hw u hu)
  have h2 : ‖w - u‖ ≤ ‖x - w‖ + ‖x - u‖ := by
    calc ‖w - u‖ = ‖(x - u) - (x - w)‖ := by congr 1; abel
      _ ≤ ‖x - u‖ + ‖x - w‖ := norm_sub_le _ _
      _ = ‖x - w‖ + ‖x - u‖ := add_comm _ _
  nlinarith

/-- If `Y` is nonempty, `0 ≤ L`, and `f` is `L`-Lipschitz on `Y`, then the infimal-convolution
image `{f w + L * ‖x - w‖ | w ∈ Y}` is bounded below at every point `x : E`. -/
theorem bddBelow_convexMcShaneRange {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) (x : E) :
    BddBelow ((fun w ↦ f w + L * ‖x - w‖) '' Y) := by
  obtain ⟨w₀, hw₀⟩ := hYne
  exact ⟨f w₀ - L * ‖x - w₀‖, by
    rintro _ ⟨u, hu, rfl⟩; exact sub_mul_norm_le_add_mul_norm hL hlip hw₀ hu x⟩

/-- Upper bound for `convexMcShaneExtension` at any anchor `w ∈ Y`. -/
theorem convexMcShaneExtension_le {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {w : E} (hw : w ∈ Y) (x : E) :
    convexMcShaneExtension Y L f x ≤ f w + L * ‖x - w‖ :=
  csInf_le (bddBelow_convexMcShaneRange ⟨w, hw⟩ hL hlip x) ⟨w, hw, rfl⟩

/-- Lower bound for `convexMcShaneExtension` from any anchor `w ∈ Y`. -/
theorem le_convexMcShaneExtension {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {w : E} (hw : w ∈ Y) (x : E) :
    f w - L * ‖x - w‖ ≤ convexMcShaneExtension Y L f x :=
  le_csInf (Set.Nonempty.image _ ⟨w, hw⟩) fun _ ⟨_, hu, h⟩ ↦
    h ▸ sub_mul_norm_le_add_mul_norm hL hlip hw hu x

/-- `convexMcShaneExtension Y L f` agrees with `f` at every point `x ∈ Y` whenever `0 ≤ L` and `f`
is `L`-Lipschitz on `Y`. -/
theorem convexMcShaneExtension_eq_of_mem {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {x : E} (hx : x ∈ Y) :
    convexMcShaneExtension Y L f x = f x :=
  le_antisymm (by simpa using convexMcShaneExtension_le hL hlip hx x)
    (by simpa using le_convexMcShaneExtension hL hlip hx x)

/-- Maximality of `convexMcShaneExtension`: every globally `L`-Lipschitz function `g` bounded above
by `f` on a nonempty set `Y` lies pointwise below `convexMcShaneExtension Y L f`. -/
theorem le_convexMcShaneExtension_of_lipschitz {Y : Set E} {L : ℝ} {f g : E → ℝ}
    (hYne : Y.Nonempty) (hg_lip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖)
    (hg_le : ∀ w ∈ Y, g w ≤ f w) (x : E) :
    g x ≤ convexMcShaneExtension Y L f x :=
  le_csInf (hYne.image _) fun _ ⟨w, hw, h⟩ ↦ by
    rw [← h]; linarith [(le_abs_self _).trans (hg_lip x w), hg_le w hw]

private lemma convexMcShaneExtension_sub_le {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) (x y : E) :
    convexMcShaneExtension Y L f x - convexMcShaneExtension Y L f y ≤ L * ‖x - y‖ := by
  have hle : convexMcShaneExtension Y L f x - L * ‖x - y‖ ≤ convexMcShaneExtension Y L f y := by
    rw [convexMcShaneExtension_def Y L f y]
    refine le_csInf (hYne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 := convexMcShaneExtension_le hL hlip hw x
    have h2 : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - w)
    nlinarith
  linarith

/-- Global `L`-Lipschitz inequality for `convexMcShaneExtension Y L f` on `E`. -/
theorem abs_convexMcShaneExtension_sub_le {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) (x y : E) :
    |convexMcShaneExtension Y L f x - convexMcShaneExtension Y L f y| ≤ L * ‖x - y‖ := by
  refine abs_le.mpr ⟨?_, convexMcShaneExtension_sub_le hYne hL hlip x y⟩
  have hsym := convexMcShaneExtension_sub_le hYne hL hlip y x
  rw [norm_sub_rev] at hsym; linarith

/-- Global `LipschitzWith` regularity of `convexMcShaneExtension Y L f` with constant `⟨L, hL⟩`. -/
theorem lipschitzWith_convexMcShaneExtension {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) :
    LipschitzWith ⟨L, hL⟩ (convexMcShaneExtension Y L f) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact abs_convexMcShaneExtension_sub_le hYne hL hlip x y

/-- Global convexity of the McShane–Whitney extension on `E`: if `Y` is convex and nonempty, `f` is
convex and `L`-Lipschitz on `Y`, and `0 ≤ L`, then `convexMcShaneExtension Y L f` is convex on
`Set.univ`. -/
theorem convexOn_convexMcShaneExtension [NormedSpace ℝ E] {Y : Set E} {L : ℝ} {f : E → ℝ}
    (hY : Convex ℝ Y) (hYne : Y.Nonempty) (hf : ConvexOn ℝ Y f)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) (hL : 0 ≤ L) :
    ConvexOn ℝ Set.univ (convexMcShaneExtension Y L f) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases ha0 : a = 0
  · simp [ha0, show b = 1 by linarith]
  by_cases hb0 : b = 0
  · simp [show a = 1 by linarith, hb0]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hpair : ∀ w₁ ∈ Y, ∀ w₂ ∈ Y, convexMcShaneExtension Y L f (a • x₁ + b • x₂) ≤
      a * (f w₁ + L * ‖x₁ - w₁‖) + b * (f w₂ + L * ‖x₂ - w₂‖) := by
    intro w₁ hw₁ w₂ hw₂
    have hle := convexMcShaneExtension_le hL hlip (hY hw₁ hw₂ ha hb hab) (a • x₁ + b • x₂)
    have hf_conv : f (a • w₁ + b • w₂) ≤ a * f w₁ + b * f w₂ := by
      simpa only [smul_eq_mul] using hf.2 hw₁ hw₂ ha hb hab
    have hnorm : ‖(a • x₁ + b • x₂) - (a • w₁ + b • w₂)‖ ≤ a * ‖x₁ - w₁‖ + b * ‖x₂ - w₂‖ := by
      calc ‖(a • x₁ + b • x₂) - (a • w₁ + b • w₂)‖
          = ‖a • (x₁ - w₁) + b • (x₂ - w₂)‖ := by congr 1; module
        _ ≤ ‖a • (x₁ - w₁)‖ + ‖b • (x₂ - w₂)‖ := norm_add_le _ _
        _ = a * ‖x₁ - w₁‖ + b * ‖x₂ - w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith
  have hfinal : (convexMcShaneExtension Y L f (a • x₁ + b • x₂) -
      b * convexMcShaneExtension Y L f x₂) / a ≤ convexMcShaneExtension Y L f x₁ := by
    rw [convexMcShaneExtension_def Y L f x₁]
    refine le_csInf (hYne.image _) ?_
    rintro _ ⟨w₁, hw₁, rfl⟩
    dsimp only
    have hstep2 : (convexMcShaneExtension Y L f (a • x₁ + b • x₂) -
        a * (f w₁ + L * ‖x₁ - w₁‖)) / b ≤ convexMcShaneExtension Y L f x₂ := by
      rw [convexMcShaneExtension_def Y L f x₂]
      refine le_csInf (hYne.image _) ?_
      rintro _ ⟨w₂, hw₂, rfl⟩
      dsimp only; rw [div_le_iff₀ hb_pos]; linarith [hpair w₁ hw₁ w₂ hw₂]
    rw [div_le_iff₀ hb_pos] at hstep2
    rw [div_le_iff₀ ha_pos]; linarith
  rw [div_le_iff₀ ha_pos] at hfinal; linarith

end ConvexMcShane

/-! ### Hilbert Subgradient Norm Bounds -/

section HilbertSubdiffBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every Hilbert subgradient of a globally `L`-Lipschitz function has norm at most `L`. -/
theorem norm_le_of_mem_hilbertSubdiff_of_lipschitz {g : H → ℝ} {L : ℝ}
    (hlip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    {x s : H} (hs : s ∈ Optimization.hilbertSubdiff g x) :
    ‖s‖ ≤ L := by
  have hsub := (Optimization.mem_hilbertSubdiff_iff.mp hs) (x + s)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
  have hlip' := (le_abs_self _).trans (hlip (x + s) x)
  rw [add_sub_cancel_left] at hlip'
  have hsq : ‖s‖ * ‖s‖ ≤ L * ‖s‖ := by nlinarith [sq ‖s‖]
  by_cases h0 : ‖s‖ = 0
  · linarith
  · exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg s) (Ne.symm h0))

/-- Every Hilbert subgradient of `convexMcShaneExtension Y L f` has norm at most `L`. -/
theorem norm_le_of_mem_hilbertSubdiff_convexMcShaneExtension {Y : Set H} {L : ℝ} {f : H → ℝ}
    (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {x s : H} (hs : s ∈ Optimization.hilbertSubdiff (convexMcShaneExtension Y L f) x) :
    ‖s‖ ≤ L :=
  norm_le_of_mem_hilbertSubdiff_of_lipschitz
    (abs_convexMcShaneExtension_sub_le hYne hL hlip) hL hs

/-- If `f` admits a Hilbert subgradient of norm at most `L` at every point of `Y`, then `f` is
`L`-Lipschitz on `Y`. -/
theorem abs_sub_le_of_forall_exists_mem_hilbertSubdiff {Y : Set H} {L : ℝ} {f : H → ℝ}
    (hsub : ∀ x ∈ Y, ∃ s ∈ Optimization.hilbertSubdiff f x, ‖s‖ ≤ L)
    {x y : H} (hx : x ∈ Y) (hy : y ∈ Y) :
    |f x - f y| ≤ L * ‖x - y‖ := by
  have hone : ∀ {u v : H}, u ∈ Y → f u - f v ≤ L * ‖u - v‖ := fun {u v} hu ↦ by
    obtain ⟨s, hs_mem, hs_norm⟩ := hsub u hu
    have hle := (Optimization.mem_hilbertSubdiff_iff.mp hs_mem) v
    have hcs := real_inner_le_norm s (u - v)
    have hneg : ⟪s, v - u⟫_ℝ = -⟪s, u - v⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hmul := mul_le_mul_of_nonneg_right hs_norm (norm_nonneg (u - v))
    linarith
  refine abs_le.mpr ⟨?_, hone hx⟩
  have h2 := hone (v := x) hy; rw [norm_sub_rev] at h2; linarith

/-- At any point `x ∈ Y`, a vector `s` is a global Hilbert subgradient of
`convexMcShaneExtension Y L f` if and only if `s` satisfies the subgradient inequality for `f` on
`Y` and `‖s‖ ≤ L`. -/
theorem mem_hilbertSubdiff_convexMcShaneExtension_iff_of_mem {Y : Set H} {L : ℝ} {f : H → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {x s : H} (hx : x ∈ Y) :
    s ∈ Optimization.hilbertSubdiff (convexMcShaneExtension Y L f) x ↔
      (∀ w ∈ Y, f x + ⟪s, w - x⟫_ℝ ≤ f w) ∧ ‖s‖ ≤ L := by
  constructor
  · intro hs
    refine ⟨fun w hw ↦ ?_,
      norm_le_of_mem_hilbertSubdiff_convexMcShaneExtension ⟨x, hx⟩ hL hlip hs⟩
    have hle := (Optimization.mem_hilbertSubdiff_iff.mp hs) w
    rwa [convexMcShaneExtension_eq_of_mem hL hlip hx,
      convexMcShaneExtension_eq_of_mem hL hlip hw] at hle
  · rintro ⟨hsub, hnorm⟩
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro z
    rw [convexMcShaneExtension_eq_of_mem hL hlip hx, convexMcShaneExtension_def]
    refine le_csInf (Set.Nonempty.image _ ⟨x, hx⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hsplit : ⟪s, z - x⟫_ℝ = ⟪s, w - x⟫_ℝ + ⟪s, z - w⟫_ℝ := by
      rw [← inner_add_right, show (w - x) + (z - w) = z - x by abel]
    have hcs : ⟪s, z - w⟫_ℝ ≤ ‖s‖ * ‖z - w‖ := real_inner_le_norm s (z - w)
    have hmul : ‖s‖ * ‖z - w‖ ≤ L * ‖z - w‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    linarith [hsub w hw]

end HilbertSubdiffBounds

/-! ### Quadratic Pushback Lemma -/

section QuadraticPushback

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_convex_combo_sq (u v : H) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(1 - t) • u + t • v‖ ^ 2 =
      (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖v - u‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
    Real.norm_of_nonneg ht0, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right,
    norm_sub_sq_real, real_inner_comm v u]
  ring

/-- **Quadratic Pushback Lemma**: if `r` is convex on a convex subset `Y` of a real inner product
space `H`, `0 < ζ`, and `y ∈ Y` minimizes `x ↦ r x + ζ * ‖x - xTilde‖ ^ 2` over `Y`, then for
every `z ∈ Y`,
`r y + ζ * ‖y - xTilde‖ ^ 2 ≤ r z + ζ * ‖z - xTilde‖ ^ 2 - ζ * ‖z - y‖ ^ 2`. -/
theorem quadratic_pushback_le {Y : Set H} {r : H → ℝ} {ζ : ℝ} {xTilde y : H}
    (hY : Convex ℝ Y) (hr : ConvexOn ℝ Y r) (hζ : 0 < ζ)
    (hy : y ∈ Y) (hmin : IsMinOn (fun x ↦ r x + ζ * ‖x - xTilde‖ ^ 2) Y y)
    {z : H} (hz : z ∈ Y) :
    r y + ζ * ‖y - xTilde‖ ^ 2 ≤ r z + ζ * ‖z - xTilde‖ ^ 2 - ζ * ‖z - y‖ ^ 2 := by
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (r y + ζ * ‖y - xTilde‖ ^ 2) - (r z + ζ * ‖z - xTilde‖ ^ 2 - ζ * ‖z - y‖ ^ 2) ≤
        t * (ζ * ‖z - y‖ ^ 2) := by
    intro t ht0 ht1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hle : r y + ζ * ‖y - xTilde‖ ^ 2 ≤
        r ((1 - t) • y + t • z) + ζ * ‖(1 - t) • y + t • z - xTilde‖ ^ 2 :=
      hmin (hY hy hz h1t ht0.le (sub_add_cancel 1 t))
    have hr_conv : r ((1 - t) • y + t • z) ≤ (1 - t) * r y + t * r z := by
      simpa only [smul_eq_mul] using hr.2 hy hz h1t ht0.le (sub_add_cancel 1 t)
    have hsq : ‖(1 - t) • y + t • z - xTilde‖ ^ 2 =
        (1 - t) * ‖y - xTilde‖ ^ 2 + t * ‖z - xTilde‖ ^ 2 - t * (1 - t) * ‖z - y‖ ^ 2 := by
      rw [show (1 - t) • y + t • z - xTilde = (1 - t) • (y - xTilde) + t • (z - xTilde) by module,
        norm_convex_combo_sq (y - xTilde) (z - xTilde) ht0.le ht1,
        show (z - xTilde) - (y - xTilde) = z - y by abel]
    have hmul : t * ((r y + ζ * ‖y - xTilde‖ ^ 2) -
        (r z + ζ * ‖z - xTilde‖ ^ 2 - ζ * ‖z - y‖ ^ 2)) ≤ t * (t * (ζ * ‖z - y‖ ^ 2)) := by
      rw [hsq] at hle; nlinarith
    exact le_of_mul_le_mul_left hmul ht0
  set D : ℝ := (r y + ζ * ‖y - xTilde‖ ^ 2) - (r z + ζ * ‖z - xTilde‖ ^ 2 - ζ * ‖z - y‖ ^ 2)
  set C : ℝ := ζ * ‖z - y‖ ^ 2
  have hC : 0 ≤ C := mul_nonneg hζ.le (sq_nonneg _)
  by_contra hlt
  have hD : 0 < D := by linarith
  have hC1 : 0 < C + 1 := by linarith
  set t : ℝ := min 1 (D / (2 * (C + 1)))
  have hbound := hstep t (lt_min zero_lt_one (div_pos hD (by positivity))) (min_le_left _ _)
  have htC : t * C ≤ (D / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC
  have h1 : (D / (2 * (C + 1))) * C < (D / (2 * (C + 1))) * (C + 1) :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos hD (by positivity))
  have h2 : (D / (2 * (C + 1))) * (C + 1) = D / 2 := by field_simp
  linarith

/-- Uniqueness of the proximal minimizer: if `r` is convex on a convex subset `Y` of a real inner
product space `H` and `0 < ζ`, then `x ↦ r x + ζ * ‖x - xTilde‖ ^ 2` has at most one minimizer on
`Y`. -/
theorem eq_of_isMinOn_add_mul_norm_sq {Y : Set H} {r : H → ℝ} {ζ : ℝ} {xTilde y₁ y₂ : H}
    (hY : Convex ℝ Y) (hr : ConvexOn ℝ Y r) (hζ : 0 < ζ) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (hmin₁ : IsMinOn (fun x ↦ r x + ζ * ‖x - xTilde‖ ^ 2) Y y₁)
    (hmin₂ : IsMinOn (fun x ↦ r x + ζ * ‖x - xTilde‖ ^ 2) Y y₂) :
    y₁ = y₂ := by
  have h1 := quadratic_pushback_le hY hr hζ hy₁ hmin₁ hy₂
  have h2 : r y₂ + ζ * ‖y₂ - xTilde‖ ^ 2 ≤ r y₁ + ζ * ‖y₁ - xTilde‖ ^ 2 := hmin₂ hy₁
  have hnorm : ‖y₂ - y₁‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y₂ - y₁‖])
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

end QuadraticPushback

/-! ### Concrete Positive and Negative Benchmark Witnesses -/

section BenchmarkWitnesses

private lemma max_exp_neg_exp_eq (x : ℝ) : max (Real.exp (-x)) (Real.exp x) = Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_nonpos hx, max_eq_left (Real.exp_le_exp.mpr (by linarith))]

private lemma lip_max_exp_on_Icc :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |max (Real.exp (-x)) (Real.exp x) - max (Real.exp (-y)) (Real.exp y)| ≤
        Real.exp 1 * ‖x - y‖ := by
  have hone : ∀ {a b : ℝ}, a ≤ b → b ≤ 1 → Real.exp b - Real.exp a ≤ Real.exp 1 * (b - a) := by
    intro a b hab hb1
    have hmul : Real.exp b * (a - b + 1) ≤ Real.exp b * Real.exp (a - b) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_pos b).le
    rw [← Real.exp_add, show b + (a - b) = a by ring] at hmul
    have hb_exp : Real.exp b ≤ Real.exp 1 := Real.exp_le_exp.mpr hb1
    nlinarith [sub_nonneg.mpr hab]
  intro x hx y hy
  rw [max_exp_neg_exp_eq, max_exp_neg_exp_eq, Real.norm_eq_abs]
  have h1 : abs (Real.exp |x| - Real.exp |y|) ≤ Real.exp 1 * abs (|x| - |y|) := by
    rcases le_total |x| |y| with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)),
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
      exact hone hxy (abs_le.mpr ⟨hy.1, hy.2⟩)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hone hyx (abs_le.mpr ⟨hx.1, hx.2⟩)
  exact h1.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (Real.exp_pos 1).le)

private lemma convexOn_max_exp_on_Icc :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun t ↦ max (Real.exp (-t)) (Real.exp t)) := by
  refine ⟨convex_Icc (-1 : ℝ) 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpos := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab
  have hneg := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at hpos hneg
  rw [show -(a * x + b * y) = a * (-x) + b * (-y) by ring]
  exact max_le
    (hneg.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
    (hpos.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))

/-- Positive closed-form witness on `ℝ`: the convex McShane–Whitney extension of
`t ↦ max (exp (-t)) (exp t)` from `[-1, 1]` with slope `exp 1` equals `exp 1 * x` for `x > 1`,
`-(exp 1 * x)` for `x < -1`, and `max (exp (-x)) (exp x)` on `[-1, 1]`. -/
theorem convexMcShaneExtension_max_exp_eq (x : ℝ) :
    convexMcShaneExtension (Set.Icc (-1 : ℝ) 1) (Real.exp 1)
      (fun t ↦ max (Real.exp (-t)) (Real.exp t)) x =
      if 1 < x then Real.exp 1 * x
      else if x < -1 then -(Real.exp 1 * x)
      else max (Real.exp (-x)) (Real.exp x) := by
  have hL : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hYne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  have h1mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hf1 : max (Real.exp (-(1 : ℝ))) (Real.exp 1) = Real.exp 1 := by
    rw [max_exp_neg_exp_eq, abs_one]
  have hfm1 : max (Real.exp (-(-1 : ℝ))) (Real.exp (-1)) = Real.exp 1 := by
    rw [max_exp_neg_exp_eq, abs_neg, abs_one]
  split_ifs with hx1 hxm1
  · apply le_antisymm
    · have hle := convexMcShaneExtension_le hL lip_max_exp_on_Icc h1mem x
      rw [hf1, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx1)] at hle; linarith
    · rw [convexMcShaneExtension_def]
      refine le_csInf (hYne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      dsimp only
      have h := (le_abs_self _).trans (lip_max_exp_on_Icc 1 h1mem w hw)
      rw [hf1, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw.2)] at h
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [hw.2] : 0 < x - w)]; linarith
  · apply le_antisymm
    · have hle := convexMcShaneExtension_le hL lip_max_exp_on_Icc hm1mem x
      rw [hfm1, Real.norm_eq_abs, abs_of_neg (by linarith : x - (-1) < 0)] at hle; linarith
    · rw [convexMcShaneExtension_def]
      refine le_csInf (hYne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      dsimp only
      have h := (le_abs_self _).trans (lip_max_exp_on_Icc (-1) hm1mem w hw)
      rw [hfm1, Real.norm_eq_abs, abs_of_nonpos (by linarith [hw.1] : -1 - w ≤ 0)] at h
      rw [Real.norm_eq_abs, abs_of_neg (by linarith [hw.1] : x - w < 0)]; linarith
  · exact convexMcShaneExtension_eq_of_mem hL lip_max_exp_on_Icc ⟨by linarith, by linarith⟩

/-- The positive benchmark witness `convexMcShaneExtension [-1, 1] (exp 1) (max (exp (-·)) exp)`
is globally convex on `ℝ`. -/
theorem convexOn_convexMcShaneExtension_max_exp :
    ConvexOn ℝ Set.univ (convexMcShaneExtension (Set.Icc (-1 : ℝ) 1) (Real.exp 1)
      (fun t ↦ max (Real.exp (-t)) (Real.exp t))) :=
  convexOn_convexMcShaneExtension (convex_Icc (-1 : ℝ) 1) ⟨0, by norm_num, by norm_num⟩
    convexOn_max_exp_on_Icc lip_max_exp_on_Icc (Real.exp_pos 1).le

/-- The positive benchmark witness `convexMcShaneExtension [-1, 1] (exp 1) (max (exp (-·)) exp)`
is globally `exp 1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_convexMcShaneExtension_max_exp :
    LipschitzWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩
      (convexMcShaneExtension (Set.Icc (-1 : ℝ) 1) (Real.exp 1)
        (fun t ↦ max (Real.exp (-t)) (Real.exp t))) :=
  lipschitzWith_convexMcShaneExtension (Y := Set.Icc (-1 : ℝ) 1) ⟨0, by norm_num, by norm_num⟩
    (Real.exp_pos 1).le lip_max_exp_on_Icc

/-- Pointwise evaluation of the nonconvex-domain sharpness witness on `Y = {-1, 1} ⊆ ℝ` with
`f = 0` and `L = 1`: it vanishes at `-1` and `1` and equals `1` at `0`. -/
theorem convexMcShaneExtension_pair_zero_apply :
    convexMcShaneExtension ({-1, 1} : Set ℝ) 1 (fun _ ↦ 0) (-1) = 0 ∧
    convexMcShaneExtension ({-1, 1} : Set ℝ) 1 (fun _ ↦ 0) 1 = 0 ∧
    convexMcShaneExtension ({-1, 1} : Set ℝ) 1 (fun _ ↦ 0) 0 = 1 := by
  have hlip : ∀ x ∈ ({-1, 1} : Set ℝ), ∀ y ∈ ({-1, 1} : Set ℝ),
      |(0 : ℝ) - 0| ≤ 1 * ‖x - y‖ := fun _ _ _ _ ↦ by simp
  refine ⟨convexMcShaneExtension_eq_of_mem zero_le_one hlip (Or.inl rfl),
    convexMcShaneExtension_eq_of_mem zero_le_one hlip (Or.inr rfl), ?_⟩
  rw [convexMcShaneExtension_def]
  have himg : ((fun w : ℝ ↦ (0 : ℝ) + 1 * ‖(0 : ℝ) - w‖) '' ({-1, 1} : Set ℝ)) = {1} := by
    ext t
    simp only [mem_image, mem_insert_iff, mem_singleton_iff, zero_add, one_mul, zero_sub,
      norm_neg, Real.norm_eq_abs]
    exact ⟨by rintro ⟨w, rfl | rfl, rfl⟩ <;> norm_num, fun ht ↦ ⟨1, Or.inr rfl, by norm_num [ht]⟩⟩
  rw [himg, csInf_singleton]

/-- Sharpness of convexity of `Y`: without `Convex ℝ Y`, `convexMcShaneExtension Y L f` can fail to
be convex even for `f = 0` and `L = 1` (witnessed by `Y = {-1, 1} ⊆ ℝ`). -/
theorem not_convexOn_convexMcShaneExtension_pair :
    ¬ ConvexOn ℝ Set.univ (convexMcShaneExtension ({-1, 1} : Set ℝ) 1 (fun _ ↦ 0)) := by
  intro hconv
  obtain ⟨hm1, h1, h0⟩ := convexMcShaneExtension_pair_zero_apply
  have hmid := hconv.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * (-1) + (1 / 2) * 1 = 0 by ring, h0, hm1, h1] at hmid; linarith

/-- Concrete witness for `quadratic_pushback_le` on `ℝ`: `y = 1` minimizes
`x ↦ |x| + (1 / 2) * ‖x - 2‖ ^ 2` globally and satisfies the quadratic pushback inequality against
every `z : ℝ`. -/
theorem quadratic_pushback_abs_witness (z : ℝ) :
    (3 : ℝ) / 2 ≤ |z| + (1 / 2) * ‖z - 2‖ ^ 2 - (1 / 2) * ‖z - 1‖ ^ 2 := by
  have hr : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
  have hmin : IsMinOn (fun x : ℝ ↦ |x| + (1 / 2 : ℝ) * ‖x - 2‖ ^ 2) Set.univ (1 : ℝ) := by
    rw [isMinOn_iff]; intro x _
    simp only [Real.norm_eq_abs, sq_abs]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_one]; nlinarith [sq_nonneg (x - 1)]
    · rw [abs_of_nonpos hx, abs_one]; nlinarith [sq_nonneg (x - 3)]
  have hpb := quadratic_pushback_le convex_univ hr (by norm_num : (0 : ℝ) < 1 / 2)
    (mem_univ (1 : ℝ)) hmin (mem_univ z)
  have hval : |(1 : ℝ)| + (1 / 2 : ℝ) * ‖(1 : ℝ) - 2‖ ^ 2 = 3 / 2 := by norm_num
  linarith

/-- Sharpness of `0 < ζ` in `eq_of_isMinOn_add_mul_norm_sq`: at `ζ = 0`, the zero function on `ℝ`
admits distinct minimizers `0 ≠ 1`. -/
theorem exists_ne_isMinOn_add_zero_mul_norm_sq :
    ∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧
      IsMinOn (fun x : ℝ ↦ (0 : ℝ) + 0 * ‖x - 0‖ ^ 2) Set.univ y₁ ∧
      IsMinOn (fun x : ℝ ↦ (0 : ℝ) + 0 * ‖x - 0‖ ^ 2) Set.univ y₂ :=
  ⟨0, 1, by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

end BenchmarkWitnesses

end NonsmoothOptimization
