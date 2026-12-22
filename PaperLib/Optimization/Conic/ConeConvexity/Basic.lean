module

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Quasiconvex

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cone-Generalized Convexity and Active Polar Cones

Foundational theory of scalar strict quasiconvexity and pseudoconvexity, cone-quasiconvex and
cone-pseudoconvex differentiable mappings, directional-derivative signs for quasiconvex functions,
active polar cones at feasible points, strict negative functionals on salient cones, and
closedness of conic linear images under trivial kernel intersection:

1. **Scalar strict quasiconvexity and pseudoconvexity**:
   `PaperLib.Optimization.StrictlyQuasiconvexAt`, `PaperLib.Optimization.StrictlyQuasiconvexOn`,
   `PaperLib.Optimization.PseudoconvexOn`, open-segment and convex-combination equivalences,
   implications from strict convexity, strict monotonicity, strict antitonicity, and
   pseudoconvexity to quasiconvexity, and directional-derivative nonpositivity
   `PaperLib.Optimization.fderiv_apply_nonpos_of_quasiconvexOn_of_lt` and
   `PaperLib.Optimization.fderiv_apply_nonpos_of_strictlyQuasiconvexAt_of_lt`.
2. **Cone-quasiconvex and cone-pseudoconvex mappings**:
   `PaperLib.Optimization.ConeQuasiconvexOn` and `PaperLib.Optimization.ConePseudoconvexOn`,
   hierarchy `PaperLib.Optimization.ConePseudoconvexOn.coneQuasiconvexOn`, equivalence
   `PaperLib.Optimization.conePseudoconvexOn_nonnegOrthant_unit_iff` with scalar pseudoconvexity
   over `ProperCone.nonnegOrthant Unit`, and $L^2$ product cone preservation
   (`ProperCone.prodLp`).
3. **Active polar cones, pointed separation, and conic image closedness**:
   `PaperLib.ProperCone.activePolar`, `PaperLib.ProperCone.zero_notMem_interior_innerDual_iff`,
   `PaperLib.ProperCone.ne_zero_of_mem_interior_innerDual`,
   `PaperLib.ProperCone.exists_neg_inner_of_isSalient`,
   `PaperLib.ProperCone.isClosed_image_of_ker_inter_eq_bot`, and
   `PaperLib.ProperCone.imageOfKerEqBot`.
4. **Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 2)`**:
   concrete witnesses separating `StrictlyQuasiconvexOn` from `ConvexOn` and from non-quasiconvex
   functions, separating `ConePseudoconvexOn` from `ConeQuasiconvexOn` and from non-cone-quasiconvex
   maps, and illustrating `PaperLib.ProperCone.activePolar`,
   `PaperLib.ProperCone.exists_neg_inner_of_isSalient`, and `PaperLib.ProperCone.imageOfKerEqBot`.

## Main definitions

- `PaperLib.Optimization.StrictlyQuasiconvexAt`, `PaperLib.Optimization.StrictlyQuasiconvexOn`,
  `PaperLib.Optimization.PseudoconvexOn`.
- `PaperLib.Optimization.ConeQuasiconvexOn`, `PaperLib.Optimization.ConePseudoconvexOn`.
- `PaperLib.ProperCone.activePolar`, `PaperLib.ProperCone.imageOfKerEqBot`.

## Main results

- `PaperLib.Optimization.strictlyQuasiconvexAt_def`,
  `PaperLib.Optimization.strictlyQuasiconvexAt_iff`,
  `PaperLib.Optimization.strictlyQuasiconvexAt_iff_openSegment`,
  `PaperLib.Optimization.strictlyQuasiconvexOn_iff`,
  `PaperLib.Optimization.StrictlyQuasiconvexOn.quasiconvexOn`,
  `PaperLib.Optimization.StrictConvexOn.strictlyQuasiconvexOn`,
  `PaperLib.Optimization.StrictMonoOn.strictlyQuasiconvexOn`.
- `PaperLib.Optimization.pseudoconvexOn_iff`, `PaperLib.Optimization.PseudoconvexOn.quasiconvexOn`,
  `PaperLib.Optimization.fderiv_apply_nonpos_of_quasiconvexOn_of_lt`,
  `PaperLib.Optimization.fderiv_apply_nonpos_of_strictlyQuasiconvexAt_of_lt`.
- `PaperLib.Optimization.coneQuasiconvexOn_iff`,
  `PaperLib.Optimization.conePseudoconvexOn_iff`,
  `PaperLib.Optimization.ConePseudoconvexOn.coneQuasiconvexOn`,
  `PaperLib.Optimization.conePseudoconvexOn_nonnegOrthant_unit_iff`.
- `PaperLib.ProperCone.activePolar_def`, `PaperLib.ProperCone.mem_activePolar_iff`,
  `PaperLib.ProperCone.zero_notMem_interior_innerDual_iff`,
  `PaperLib.ProperCone.ne_zero_of_mem_interior_innerDual`,
  `PaperLib.ProperCone.exists_neg_inner_of_isSalient`,
  `PaperLib.ProperCone.isClosed_image_of_ker_inter_eq_bot`,
  `PaperLib.ProperCone.imageOfKerEqBot_def`, `PaperLib.ProperCone.mem_imageOfKerEqBot_iff`.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
- J. Jahn, *Vector Optimization*, Springer, 2011, DOI `10.1007/978-3-642-17005-8`.
- N. Hadjisavvas, S. Komlósi, and S. Schaible (eds.), *Handbook of Generalized Convexity and
  Generalized Monotonicity*, Springer, 2005, DOI `10.1007/b101428`.
- A. Cambini and L. Martein, *Generalized Convexity and Optimization*, Springer, 2009,
  DOI `10.1007/978-3-540-70876-6`.
- D. T. Luc, *Theory of Vector Optimization*, Springer, 1989, DOI `10.1007/978-3-642-50280-4`.
* Vu Trung Hieu, *Dimension in Polynomial Variational Inequalities*, arXiv:2001.09435 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Convex InnerProductSpace Pointwise

/-! ### Scalar strict quasiconvexity and pseudoconvexity -/

namespace PaperLib.Optimization

section ScalarQuasiconvex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A scalar function `f : E → ℝ` is *strictly quasiconvex at `x` on `X`* if for every `y ∈ X`
with `y ≠ x` and every `t ∈ (0, 1)`, `f (x + t • (y - x)) < max (f x) (f y)`. -/
@[expose] def StrictlyQuasiconvexAt (X : Set E) (f : E → ℝ) (x : E) : Prop :=
  ∀ ⦃y : E⦄, y ∈ X → y ≠ x → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo (0 : ℝ) 1 →
    f (x + t • (y - x)) < max (f x) (f y)

/-- Definitional equality for `PaperLib.Optimization.StrictlyQuasiconvexAt`. -/
lemma strictlyQuasiconvexAt_def (X : Set E) (f : E → ℝ) (x : E) :
    StrictlyQuasiconvexAt X f x =
      ∀ ⦃y : E⦄, y ∈ X → y ≠ x → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo (0 : ℝ) 1 →
        f (x + t • (y - x)) < max (f x) (f y) := rfl

/-- Characterization of `PaperLib.Optimization.StrictlyQuasiconvexAt` using open inequality bounds
`0 < t` and `t < 1`. -/
@[grind =] lemma strictlyQuasiconvexAt_iff {X : Set E} {f : E → ℝ} {x : E} :
    StrictlyQuasiconvexAt X f x ↔
      ∀ ⦃y : E⦄, y ∈ X → y ≠ x → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        f (x + t • (y - x)) < max (f x) (f y) := by
  refine ⟨fun h y hy hne t ht0 ht1 ↦ ?_, fun h y hy hne t ht ↦ ?_⟩
  · exact h hy hne ⟨ht0, ht1⟩
  · exact h hy hne ht.1 ht.2

/-- Open-segment characterization of `PaperLib.Optimization.StrictlyQuasiconvexAt`: `f` is strictly
quasiconvex at `x` on `X` if and only if `f z < max (f x) (f y)` for every `y ∈ X` with `y ≠ x`
and every `z ∈ openSegment ℝ x y`. -/
theorem strictlyQuasiconvexAt_iff_openSegment {X : Set E} {f : E → ℝ} {x : E} :
    StrictlyQuasiconvexAt X f x ↔
      ∀ ⦃y : E⦄, y ∈ X → y ≠ x → ∀ ⦃z : E⦄, z ∈ openSegment ℝ x y → f z < max (f x) (f y) := by
  simp only [StrictlyQuasiconvexAt, openSegment_eq_image', Set.mem_image]
  refine ⟨fun h y hy hne z ⟨t, ht, hz⟩ ↦ ?_, fun h y hy hne t ht ↦ ?_⟩
  · exact hz ▸ h hy hne ht
  · exact h hy hne ⟨t, ht, rfl⟩

/-- Positive convex-combination characterization of
`PaperLib.Optimization.StrictlyQuasiconvexAt`. -/
theorem strictlyQuasiconvexAt_iff_add_smul {X : Set E} {f : E → ℝ} {x : E} :
    StrictlyQuasiconvexAt X f x ↔
      ∀ ⦃y : E⦄, y ∈ X → y ≠ x → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
        f (a • x + b • y) < max (f x) (f y) := by
  rw [strictlyQuasiconvexAt_iff]
  refine ⟨fun h y hy hne a b ha hb hab ↦ ?_, fun h y hy hne t ht0 ht1 ↦ ?_⟩
  · have heq : a • x + b • y = x + b • (y - x) := by
      rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    exact h hy hne hb (by linarith)
  · have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    exact h hy hne (sub_pos.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Pointwise strict quasiconvexity is antitone under restriction of the domain `X`. -/
theorem StrictlyQuasiconvexAt.mono {X Y : Set E} {f : E → ℝ} {x : E} (hYX : Y ⊆ X)
    (hx : StrictlyQuasiconvexAt X f x) : StrictlyQuasiconvexAt Y f x :=
  fun _ hy hne _ ht ↦ hx (hYX hy) hne ht

/-- A scalar function `f : E → ℝ` is *strictly quasiconvex on `X`* if `X` is convex and `f` is
strictly quasiconvex at every point `x ∈ X` on `X`. -/
@[expose] def StrictlyQuasiconvexOn (X : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ X ∧ ∀ ⦃x : E⦄, x ∈ X → StrictlyQuasiconvexAt X f x

/-- Definitional equality for `PaperLib.Optimization.StrictlyQuasiconvexOn`. -/
lemma strictlyQuasiconvexOn_def (X : Set E) (f : E → ℝ) :
    StrictlyQuasiconvexOn X f = (Convex ℝ X ∧ ∀ ⦃x : E⦄, x ∈ X → StrictlyQuasiconvexAt X f x) :=
  rfl

/-- Characterization of `PaperLib.Optimization.StrictlyQuasiconvexOn` via
`StrictlyQuasiconvexAt`. -/
lemma strictlyQuasiconvexOn_iff_forall_at {X : Set E} {f : E → ℝ} :
    StrictlyQuasiconvexOn X f ↔ Convex ℝ X ∧ ∀ ⦃x : E⦄, x ∈ X → StrictlyQuasiconvexAt X f x :=
  .rfl

/-- Characterization of `PaperLib.Optimization.StrictlyQuasiconvexOn` using open inequality bounds
`0 < t` and `t < 1`. -/
@[grind =] lemma strictlyQuasiconvexOn_iff {X : Set E} {f : E → ℝ} :
    StrictlyQuasiconvexOn X f ↔
      Convex ℝ X ∧ ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X → y ≠ x →
        ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → f (x + t • (y - x)) < max (f x) (f y) := by
  simp only [StrictlyQuasiconvexOn, strictlyQuasiconvexAt_iff]

/-- A strictly quasiconvex function on `X` has a convex domain `X`. -/
theorem StrictlyQuasiconvexOn.convex {X : Set E} {f : E → ℝ} (hf : StrictlyQuasiconvexOn X f) :
    Convex ℝ X := hf.1

/-- A strictly quasiconvex function on `X` is strictly quasiconvex at every `x ∈ X`. -/
theorem StrictlyQuasiconvexOn.strictlyQuasiconvexAt {X : Set E} {f : E → ℝ}
    (hf : StrictlyQuasiconvexOn X f) {x : E} (hx : x ∈ X) : StrictlyQuasiconvexAt X f x :=
  hf.2 hx

/-- Restriction of a strictly quasiconvex function to a convex subset `Y ⊆ X`. -/
theorem StrictlyQuasiconvexOn.mono {X Y : Set E} {f : E → ℝ} (hYX : Y ⊆ X) (hY : Convex ℝ Y)
    (hf : StrictlyQuasiconvexOn X f) : StrictlyQuasiconvexOn Y f :=
  ⟨hY, fun _ hx ↦ (hf.2 (hYX hx)).mono hYX⟩

/-- Every strictly quasiconvex function on `X` is quasiconvex on `X`. -/
theorem StrictlyQuasiconvexOn.quasiconvexOn {X : Set E} {f : E → ℝ}
    (hf : StrictlyQuasiconvexOn X f) : QuasiconvexOn ℝ X f := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · rw [← add_smul, hab, one_smul, max_self]
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · rw [add_zero] at hab; subst hab; simp
      · exact ((strictlyQuasiconvexAt_iff_add_smul.mp (hf.2 hx)) hy hyx ha' hb' hab).le

end ScalarQuasiconvex

section StrictConvexAndMono
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every strictly convex function on `X` is strictly quasiconvex on `X`. -/
theorem StrictConvexOn.strictlyQuasiconvexOn {X : Set E} {f : E → ℝ}
    (hf : StrictConvexOn ℝ X f) : StrictlyQuasiconvexOn X f := by
  refine ⟨hf.1, fun x hx ↦ strictlyQuasiconvexAt_iff_add_smul.mpr fun y hy hyx a b ha hb hab ↦ ?_⟩
  have hlt := hf.2 hx hy hyx.symm ha hb hab
  simp only [smul_eq_mul] at hlt
  have hle : a * f x + b * f y ≤ max (f x) (f y) := by
    calc a * f x + b * f y
        ≤ a * max (f x) (f y) + b * max (f x) (f y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
      _ = max (f x) (f y) := by rw [← add_mul, hab, one_mul]
  exact hlt.trans_le hle

/-- Every strictly monotone real function on a convex subset `X ⊆ ℝ` is strictly quasiconvex on
`X`. -/
theorem StrictMonoOn.strictlyQuasiconvexOn {X : Set ℝ} {f : ℝ → ℝ}
    (hX : Convex ℝ X) (hf : StrictMonoOn f X) : StrictlyQuasiconvexOn X f := by
  refine ⟨hX, fun x hx ↦ strictlyQuasiconvexAt_iff_add_smul.mpr fun y hy hyx a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ X := hX hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hmem ⊢
  rcases lt_or_gt_of_ne hyx with hlt | hlt
  · have hpt : a * x + b * y < x := by
      rw [show a = 1 - b by linarith]
      nlinarith [mul_pos hb (sub_pos.mpr hlt)]
    exact (hf hmem hx hpt).trans_le (le_max_left _ _)
  · have hpt : a * x + b * y < y := by
      rw [show b = 1 - a by linarith]
      nlinarith [mul_pos ha (sub_pos.mpr hlt)]
    exact (hf hmem hy hpt).trans_le (le_max_right _ _)

/-- Every strictly antitone real function on a convex subset `X ⊆ ℝ` is strictly quasiconvex on
`X`. -/
theorem StrictAntiOn.strictlyQuasiconvexOn {X : Set ℝ} {f : ℝ → ℝ}
    (hX : Convex ℝ X) (hf : StrictAntiOn f X) : StrictlyQuasiconvexOn X f := by
  refine ⟨hX, fun x hx ↦ strictlyQuasiconvexAt_iff_add_smul.mpr fun y hy hyx a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ X := hX hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hmem ⊢
  rcases lt_or_gt_of_ne hyx with hlt | hlt
  · have hpt : y < a * x + b * y := by
      rw [show b = 1 - a by linarith]
      nlinarith [mul_pos ha (sub_pos.mpr hlt)]
    exact (hf hy hmem hpt).trans_le (le_max_right _ _)
  · have hpt : x < a * x + b * y := by
      rw [show a = 1 - b by linarith]
      nlinarith [mul_pos hb (sub_pos.mpr hlt)]
    exact (hf hx hmem hpt).trans_le (le_max_left _ _)

end StrictConvexAndMono

section Pseudoconvex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A scalar function `f : E → ℝ` is *pseudoconvex on `X`* if `f` is Fréchet differentiable on `X`
and `f y < f x` implies `fderiv ℝ f x (y - x) < 0` for all `x, y ∈ X`. -/
@[expose] def PseudoconvexOn (X : Set E) (f : E → ℝ) : Prop :=
  DifferentiableOn ℝ f X ∧
    ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X → f y < f x → fderiv ℝ f x (y - x) < 0

/-- Definitional equality for `PaperLib.Optimization.PseudoconvexOn`. -/
lemma pseudoconvexOn_def (X : Set E) (f : E → ℝ) :
    PseudoconvexOn X f =
      (DifferentiableOn ℝ f X ∧
        ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X → f y < f x → fderiv ℝ f x (y - x) < 0) := rfl

/-- Characterization of `PaperLib.Optimization.PseudoconvexOn`. -/
@[grind =] lemma pseudoconvexOn_iff {X : Set E} {f : E → ℝ} :
    PseudoconvexOn X f ↔
      DifferentiableOn ℝ f X ∧
        ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X → f y < f x → fderiv ℝ f x (y - x) < 0 := .rfl

/-- A pseudoconvex function on `X` is Fréchet differentiable on `X`. -/
theorem PseudoconvexOn.differentiableOn {X : Set E} {f : E → ℝ} (hf : PseudoconvexOn X f) :
    DifferentiableOn ℝ f X := hf.1

/-- Directional-derivative decrease of a pseudoconvex function at any strictly lower point. -/
theorem PseudoconvexOn.fderiv_apply_neg_of_lt {X : Set E} {f : E → ℝ} (hf : PseudoconvexOn X f)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) (hfyx : f y < f x) : fderiv ℝ f x (y - x) < 0 :=
  hf.2 hx hy hfyx

/-- Every pseudoconvex function on a convex set `X` is quasiconvex on `X`. -/
theorem PseudoconvexOn.quasiconvexOn {X : Set E} {f : E → ℝ} (hX : Convex ℝ X)
    (hf : PseudoconvexOn X f) : QuasiconvexOn ℝ X f := by
  by_contra hq
  rw [quasiconvexOn_iff_le_max] at hq
  push Not at hq
  rcases hq hX with ⟨x, hx, y, hy, a, b, ha, hb, hab, hmax⟩
  let g : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ X := fun t ht ↦
    hX hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hcont : ContinuousOn (f ∘ g) (Set.Icc (0 : ℝ) 1) :=
    hf.1.continuousOn.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
      hg_mem
  obtain ⟨t₀, ht₀, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hcont
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hgb : g b = a • x + b • y := by dsimp [g]; rw [show a = 1 - b by linarith]
  have hfx_lt : f x < f (g t₀) := by
    have hle : (f ∘ g) b ≤ (f ∘ g) t₀ := ht₀_max hb_mem
    simp only [Function.comp_apply, hgb] at hle
    linarith [le_max_left (f x) (f y)]
  have hfy_lt : f y < f (g t₀) := by
    have hle : (f ∘ g) b ≤ (f ∘ g) t₀ := ht₀_max hb_mem
    simp only [Function.comp_apply, hgb] at hle
    linarith [le_max_right (f x) (f y)]
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (by rintro rfl; simp [g] at hfx_lt)
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀.2 (by rintro rfl; simp [g] at hfy_lt)
  have hz₀ : g t₀ ∈ X := hg_mem t₀ ht₀
  have hdx : fderiv ℝ f (g t₀) (x - g t₀) < 0 := hf.2 hz₀ hx hfx_lt
  have hdy : fderiv ℝ f (g t₀) (y - g t₀) < 0 := hf.2 hz₀ hy hfy_lt
  have hzero : (1 - t₀) • (x - g t₀) + t₀ • (y - g t₀) = 0 := by
    dsimp [g]
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul, sub_self]
  have hcomb : (1 - t₀) * fderiv ℝ f (g t₀) (x - g t₀) + t₀ * fderiv ℝ f (g t₀) (y - g t₀) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hzero, map_zero]
  nlinarith [sub_pos.mpr ht₀_lt]

private lemma fderiv_apply_nonpos_of_eventually_le {f : E → ℝ} {x w : E}
    (hfx : DifferentiableAt ℝ f x)
    (hle : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo (0 : ℝ) 1 → f (x + t • (w - x)) ≤ f x) :
    fderiv ℝ f x (w - x) ≤ 0 := by
  have hφ : HasDerivAt (fun t : ℝ ↦ x + t • (w - x)) (w - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - x)).const_add x
  have hfx' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (w - x)) := by
    simpa using hfx.hasFDerivAt
  have htend := (hfx'.comp_hasDerivAt 0 hφ).tendsto_slope_zero_right
  refine le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
  rw [smul_eq_mul]
  have hsub : (f ∘ fun s : ℝ ↦ x + s • (w - x)) (0 + t) -
      (f ∘ fun s : ℝ ↦ x + s • (w - x)) 0 ≤ 0 := by
    simpa [zero_add] using hle ht
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) hsub

/-- If `f : E → ℝ` is quasiconvex on `X`, Fréchet differentiable at `x ∈ X`, and `w ∈ X`
satisfies `f w < f x`, then `fderiv ℝ f x (w - x) ≤ 0`. -/
theorem fderiv_apply_nonpos_of_quasiconvexOn_of_lt {X : Set E} {f : E → ℝ} {x w : E}
    (hf : QuasiconvexOn ℝ X f) (hfx : DifferentiableAt ℝ f x)
    (hx : x ∈ X) (hw : w ∈ X) (hwf : f w < f x) :
    fderiv ℝ f x (w - x) ≤ 0 := by
  refine fderiv_apply_nonpos_of_eventually_le hfx fun t ht ↦ ?_
  have heq : x + t • (w - x) = (1 - t) • x + t • w := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [heq]
  have hle := (quasiconvexOn_iff_le_max.mp hf).2 hx hw (sub_nonneg.mpr ht.2.le) ht.1.le
    (sub_add_cancel 1 t)
  rwa [max_eq_left hwf.le] at hle

/-- If `X : Set E` is open, `f : E → ℝ` is quasiconvex and Fréchet differentiable on `X`, and
`x, w ∈ X` satisfy `f w < f x`, then `fderiv ℝ f x (w - x) ≤ 0`. -/
theorem fderiv_apply_nonpos_of_quasiconvexOn_of_differentiableOn {X : Set E} {f : E → ℝ}
    {x w : E} (hX : IsOpen X) (hf : QuasiconvexOn ℝ X f) (hf_diff : DifferentiableOn ℝ f X)
    (hx : x ∈ X) (hw : w ∈ X) (hwf : f w < f x) :
    fderiv ℝ f x (w - x) ≤ 0 :=
  fderiv_apply_nonpos_of_quasiconvexOn_of_lt hf (hf_diff.differentiableAt (hX.mem_nhds hx))
    hx hw hwf

/-- If `f : E → ℝ` is strictly quasiconvex at `x` on `X`, Fréchet differentiable at `x`, and
`w ∈ X` satisfies `f w < f x`, then `fderiv ℝ f x (w - x) ≤ 0`. -/
theorem fderiv_apply_nonpos_of_strictlyQuasiconvexAt_of_lt {X : Set E} {f : E → ℝ} {x w : E}
    (hf : StrictlyQuasiconvexAt X f x) (hfx : DifferentiableAt ℝ f x)
    (hw : w ∈ X) (hwf : f w < f x) :
    fderiv ℝ f x (w - x) ≤ 0 := by
  refine fderiv_apply_nonpos_of_eventually_le hfx fun t ht ↦ ?_
  have hne : w ≠ x := fun h ↦ hwf.ne (congrArg f h)
  have hlt := hf hw hne ht
  rw [max_eq_left hwf.le] at hlt
  exact hlt.le

end Pseudoconvex

/-! ### Cone-quasiconvex and cone-pseudoconvex mappings -/

section SingletonSub
variable {F : Type*} [AddCommGroup F]

private lemma mem_singleton_sub_iff {x y : F} {S : Set F} :
    y ∈ ({x} : Set F) - S ↔ x - y ∈ S := by
  simp only [Set.mem_sub, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun h ↦ ⟨x - y, h, sub_sub_cancel x y⟩⟩

end SingletonSub

section ConeConvex
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A mapping `f : E → F` is *`C`-quasiconvex on `X`* if `f` is Fréchet differentiable on `X` and
for all `x, y ∈ X`, `f y ∈ f x - interior C` implies `fderiv ℝ f x (y - x) ∈ -C`. -/
@[expose] def ConeQuasiconvexOn (X : Set E) (C : Set F) (f : E → F) : Prop :=
  DifferentiableOn ℝ f X ∧
    ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X →
      f y ∈ ({f x} : Set F) - interior C → fderiv ℝ f x (y - x) ∈ -C

/-- Definitional equality for `PaperLib.Optimization.ConeQuasiconvexOn`. -/
lemma coneQuasiconvexOn_def (X : Set E) (C : Set F) (f : E → F) :
    ConeQuasiconvexOn X C f =
      (DifferentiableOn ℝ f X ∧
        ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X →
          f y ∈ ({f x} : Set F) - interior C → fderiv ℝ f x (y - x) ∈ -C) := rfl

/-- Characterization of `PaperLib.Optimization.ConeQuasiconvexOn`. -/
@[grind =] lemma coneQuasiconvexOn_iff {X : Set E} {C : Set F} {f : E → F} :
    ConeQuasiconvexOn X C f ↔
      DifferentiableOn ℝ f X ∧
        ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X →
          f x - f y ∈ interior C → -(fderiv ℝ f x (y - x)) ∈ C := by
  simp only [ConeQuasiconvexOn, mem_singleton_sub_iff, Set.mem_neg]

/-- A `C`-quasiconvex mapping on `X` is Fréchet differentiable on `X`. -/
theorem ConeQuasiconvexOn.differentiableOn {X : Set E} {C : Set F} {f : E → F}
    (hf : ConeQuasiconvexOn X C f) : DifferentiableOn ℝ f X := hf.1

/-- A mapping `f : E → F` is *`C`-pseudoconvex on `X`* if `f` is Fréchet differentiable on `X` and
for all `x, y ∈ X`, `f y ∈ f x - interior C` implies `fderiv ℝ f x (y - x) ∈ -interior C`. -/
@[expose] def ConePseudoconvexOn (X : Set E) (C : Set F) (f : E → F) : Prop :=
  DifferentiableOn ℝ f X ∧
    ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X →
      f y ∈ ({f x} : Set F) - interior C → fderiv ℝ f x (y - x) ∈ -interior C

/-- Definitional equality for `PaperLib.Optimization.ConePseudoconvexOn`. -/
lemma conePseudoconvexOn_def (X : Set E) (C : Set F) (f : E → F) :
    ConePseudoconvexOn X C f =
      (DifferentiableOn ℝ f X ∧
        ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X →
          f y ∈ ({f x} : Set F) - interior C → fderiv ℝ f x (y - x) ∈ -interior C) := rfl

/-- Characterization of `PaperLib.Optimization.ConePseudoconvexOn`. -/
@[grind =] lemma conePseudoconvexOn_iff {X : Set E} {C : Set F} {f : E → F} :
    ConePseudoconvexOn X C f ↔
      DifferentiableOn ℝ f X ∧
        ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X →
          f x - f y ∈ interior C → -(fderiv ℝ f x (y - x)) ∈ interior C := by
  simp only [ConePseudoconvexOn, mem_singleton_sub_iff, Set.mem_neg]

/-- A `C`-pseudoconvex mapping on `X` is Fréchet differentiable on `X`. -/
theorem ConePseudoconvexOn.differentiableOn {X : Set E} {C : Set F} {f : E → F}
    (hf : ConePseudoconvexOn X C f) : DifferentiableOn ℝ f X := hf.1

/-- Every `C`-pseudoconvex mapping on `X` is `C`-quasiconvex on `X`. -/
theorem ConePseudoconvexOn.coneQuasiconvexOn {X : Set E} {C : Set F} {f : E → F}
    (hf : ConePseudoconvexOn X C f) : ConeQuasiconvexOn X C f :=
  coneQuasiconvexOn_iff.mpr
    ⟨hf.1, fun _ hx _ hy hyx ↦ interior_subset ((conePseudoconvexOn_iff.mp hf).2 hx hy hyx)⟩

private def realUnitEquiv : ℝ ≃L[ℝ] EuclideanSpace ℝ Unit where
  toFun r := WithLp.toLp 2 (fun _ : Unit ↦ r)
  invFun y := y.ofLp ()
  left_inv _ := rfl
  right_inv y := by ext i; rcases i with ⟨⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Unit ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  continuous_invFun := PiLp.continuous_apply 2 _ ()

private lemma realUnitEquiv_apply (r : ℝ) (i : Unit) :
    (realUnitEquiv r).ofLp i = r := rfl

private lemma differentiableOn_comp_realUnitEquiv {X : Set E} {f : E → ℝ} :
    DifferentiableOn ℝ (realUnitEquiv ∘ f) X ↔ DifferentiableOn ℝ f X :=
  ⟨fun h ↦ by
    simpa [Function.comp_def] using realUnitEquiv.symm.differentiable.comp_differentiableOn h,
    fun h ↦ realUnitEquiv.differentiable.comp_differentiableOn h⟩

private lemma fderiv_comp_realUnitEquiv {f : E → ℝ} {x : E} :
    fderiv ℝ (realUnitEquiv ∘ f) x = realUnitEquiv.toContinuousLinearMap.comp (fderiv ℝ f x) := by
  by_cases hfx : DifferentiableAt ℝ f x
  · exact (realUnitEquiv.hasFDerivAt.comp x hfx.hasFDerivAt).fderiv
  · have hcomp : ¬ DifferentiableAt ℝ (realUnitEquiv ∘ f) x := fun h ↦
      hfx (by simpa [Function.comp_def] using realUnitEquiv.symm.differentiableAt.comp x h)
    rw [fderiv_zero_of_not_differentiableAt hfx, fderiv_zero_of_not_differentiableAt hcomp,
      ContinuousLinearMap.comp_zero]

/-- For the single-coordinate nonnegative orthant `ProperCone.nonnegOrthant Unit`, cone
pseudoconvexity of `x ↦ WithLp.toLp 2 (fun _ : Unit ↦ f x)` on `X` is equivalent to scalar
pseudoconvexity of `f` on `X`. -/
theorem conePseudoconvexOn_nonnegOrthant_unit_iff {X : Set E} {f : E → ℝ} :
    ConePseudoconvexOn X (ProperCone.nonnegOrthant Unit : Set (EuclideanSpace ℝ Unit))
      (fun x ↦ WithLp.toLp 2 (fun _ : Unit ↦ f x)) ↔ PseudoconvexOn X f := by
  change ConePseudoconvexOn X (ProperCone.nonnegOrthant Unit : Set (EuclideanSpace ℝ Unit))
    (realUnitEquiv ∘ f) ↔ PseudoconvexOn X f
  rw [conePseudoconvexOn_iff, pseudoconvexOn_iff, differentiableOn_comp_realUnitEquiv]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [ProperCone.mem_interior_nonnegOrthant_iff, ProperCone.mem_interior_nonnegOrthant_iff]
  have h1 : (∀ i : Unit, 0 < ((realUnitEquiv ∘ f) x - (realUnitEquiv ∘ f) y).ofLp i) ↔
      f y < f x := by
    simp only [Function.comp_apply, ← map_sub, realUnitEquiv_apply, sub_pos]
    exact ⟨fun h ↦ h (), fun h _ ↦ h⟩
  have h2 : (∀ i : Unit, 0 < (-(fderiv ℝ (realUnitEquiv ∘ f) x (y - x))).ofLp i) ↔
      fderiv ℝ f x (y - x) < 0 := by
    rw [fderiv_comp_realUnitEquiv, ContinuousLinearMap.comp_apply]
    change (∀ i : Unit, 0 < (-(realUnitEquiv (fderiv ℝ f x (y - x)))).ofLp i) ↔ _
    rw [← map_neg]
    simp only [realUnitEquiv_apply, neg_pos]
    exact ⟨fun h ↦ h (), fun h _ ↦ h⟩
  rw [h1, h2]

/-- Coordinate evaluation equivalence between `ProperCone.nonnegOrthant Unit`-pseudoconvexity of
`g : E → EuclideanSpace ℝ Unit` and scalar pseudoconvexity of `fun x ↦ g x ()`. -/
theorem conePseudoconvexOn_nonnegOrthant_unit_eval_iff {X : Set E}
    {g : E → EuclideanSpace ℝ Unit} :
    ConePseudoconvexOn X (ProperCone.nonnegOrthant Unit : Set (EuclideanSpace ℝ Unit)) g ↔
      PseudoconvexOn X (fun x ↦ g x ()) := by
  have hg : (fun x ↦ WithLp.toLp 2 (fun _ : Unit ↦ g x ())) = g := by
    ext x i; rcases i with ⟨⟩; rfl
  simpa only [hg] using conePseudoconvexOn_nonnegOrthant_unit_iff (X := X) (f := fun x ↦ g x ())

end ConeConvex

section ConeConvexProdLp
variable {E F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

private lemma fderiv_prodLp_apply {f₁ : E → F₁} {f₂ : E → F₂} {x v : E}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    fderiv ℝ (fun z ↦ WithLp.toLp 2 (f₁ z, f₂ z)) x v =
      WithLp.toLp 2 (fderiv ℝ f₁ x v, fderiv ℝ f₂ x v) := by
  let L : F₁ × F₂ →L[ℝ] WithLp 2 (F₁ × F₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm.toContinuousLinearMap
  have hpair : HasFDerivAt (fun z ↦ (f₁ z, f₂ z))
      ((fderiv ℝ f₁ x).prod (fderiv ℝ f₂ x)) x :=
    hf₁.hasFDerivAt.prodMk hf₂.hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ WithLp.toLp 2 (f₁ z, f₂ z))
      (L.comp ((fderiv ℝ f₁ x).prod (fderiv ℝ f₂ x))) x :=
    L.hasFDerivAt.comp x hpair
  rw [hcomp.fderiv]
  rfl

/-- Product-cone preservation for `PaperLib.Optimization.ConeQuasiconvexOn` under
`ProperCone.prodLp` on an open domain `X`. -/
theorem ConeQuasiconvexOn.prodLp {X : Set E} (hX : IsOpen X)
    {C₁ : ProperCone ℝ F₁} {C₂ : ProperCone ℝ F₂} {f₁ : E → F₁} {f₂ : E → F₂}
    (hf₁ : ConeQuasiconvexOn X (C₁ : Set F₁) f₁) (hf₂ : ConeQuasiconvexOn X (C₂ : Set F₂) f₂) :
    ConeQuasiconvexOn X (C₁.prodLp C₂ : Set (WithLp 2 (F₁ × F₂)))
      (fun x ↦ WithLp.toLp 2 (f₁ x, f₂ x)) := by
  rw [coneQuasiconvexOn_iff]
  let L : F₁ × F₂ →L[ℝ] WithLp 2 (F₁ × F₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm.toContinuousLinearMap
  refine ⟨L.differentiable.comp_differentiableOn (hf₁.1.prodMk hf₂.1), fun x hx y hy hyx ↦ ?_⟩
  rw [ProperCone.mem_interior_prodLp_iff] at hyx
  have hd1 := (coneQuasiconvexOn_iff.mp hf₁).2 hx hy hyx.1
  have hd2 := (coneQuasiconvexOn_iff.mp hf₂).2 hx hy hyx.2
  rw [fderiv_prodLp_apply (hf₁.1.differentiableAt (hX.mem_nhds hx))
    (hf₂.1.differentiableAt (hX.mem_nhds hx))]
  exact ⟨hd1, hd2⟩

/-- Product-cone preservation for `PaperLib.Optimization.ConePseudoconvexOn` under
`ProperCone.prodLp` on an open domain `X`. -/
theorem ConePseudoconvexOn.prodLp {X : Set E} (hX : IsOpen X)
    {C₁ : ProperCone ℝ F₁} {C₂ : ProperCone ℝ F₂} {f₁ : E → F₁} {f₂ : E → F₂}
    (hf₁ : ConePseudoconvexOn X (C₁ : Set F₁) f₁)
    (hf₂ : ConePseudoconvexOn X (C₂ : Set F₂) f₂) :
    ConePseudoconvexOn X (C₁.prodLp C₂ : Set (WithLp 2 (F₁ × F₂)))
      (fun x ↦ WithLp.toLp 2 (f₁ x, f₂ x)) := by
  rw [conePseudoconvexOn_iff]
  let L : F₁ × F₂ →L[ℝ] WithLp 2 (F₁ × F₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm.toContinuousLinearMap
  refine ⟨L.differentiable.comp_differentiableOn (hf₁.1.prodMk hf₂.1), fun x hx y hy hyx ↦ ?_⟩
  rw [ProperCone.mem_interior_prodLp_iff] at hyx
  have hd1 := (conePseudoconvexOn_iff.mp hf₁).2 hx hy hyx.1
  have hd2 := (conePseudoconvexOn_iff.mp hf₂).2 hx hy hyx.2
  rw [fderiv_prodLp_apply (hf₁.1.differentiableAt (hX.mem_nhds hx))
    (hf₂.1.differentiableAt (hX.mem_nhds hx)),
    ProperCone.mem_interior_prodLp_iff]
  exact ⟨hd1, hd2⟩

end ConeConvexProdLp

end PaperLib.Optimization

/-! ### Active polar cones, pointed separation, and conic image closedness -/

namespace PaperLib.ProperCone

section ActivePolar
variable {E G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The *active polar cone* of `g : E → G` at `x : E` with respect to a proper cone `K ⊆ G`:
`{μ ∈ ProperCone.innerDual (K : Set G) | ⟪μ, g x⟫_ℝ = 0}`. -/
@[expose] def activePolar (K : _root_.ProperCone ℝ G) (g : E → G) (x : E) :
    _root_.ProperCone ℝ G where
  carrier := {μ : G | μ ∈ _root_.ProperCone.innerDual (K : Set G) ∧ ⟪μ, g x⟫_ℝ = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact ⟨(_root_.ProperCone.innerDual (K : Set G)).add_mem ha.1 hb.1,
      by rw [inner_add_left, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨(_root_.ProperCone.innerDual (K : Set G)).zero_mem, inner_zero_left (g x)⟩
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    exact ⟨(_root_.ProperCone.innerDual (K : Set G)).smul_mem ha.1 c.val_nonneg,
      by rw [← Nonneg.coe_smul, inner_smul_left, RCLike.conj_to_real, ha.2, mul_zero]⟩
  isClosed' :=
    (_root_.ProperCone.innerDual (K : Set G)).isClosed.inter
      (isClosed_singleton.preimage (continuous_id.inner continuous_const))

/-- Definitional carrier equality for `PaperLib.ProperCone.activePolar`. -/
lemma activePolar_def (K : _root_.ProperCone ℝ G) (g : E → G) (x : E) :
    (activePolar K g x : Set G) =
      {μ : G | μ ∈ _root_.ProperCone.innerDual (K : Set G) ∧ ⟪μ, g x⟫_ℝ = 0} := rfl

/-- Membership in `PaperLib.ProperCone.activePolar K g x` means
`μ ∈ ProperCone.innerDual (K : Set G)` and `⟪μ, g x⟫_ℝ = 0`. -/
@[simp, grind =] lemma mem_activePolar_iff {K : _root_.ProperCone ℝ G} {g : E → G} {x : E} {μ : G} :
    μ ∈ activePolar K g x ↔
      μ ∈ _root_.ProperCone.innerDual (K : Set G) ∧ ⟪μ, g x⟫_ℝ = 0 := .rfl

/-- The active polar cone `PaperLib.ProperCone.activePolar K g x` is contained in
`ProperCone.innerDual (K : Set G)`. -/
theorem activePolar_le_innerDual (K : _root_.ProperCone ℝ G) (g : E → G) (x : E) :
    activePolar K g x ≤ _root_.ProperCone.innerDual (K : Set G) :=
  fun _ h ↦ h.1

/-- When `g x = 0`, `PaperLib.ProperCone.activePolar K g x` coincides with
`ProperCone.innerDual (K : Set G)`. -/
theorem activePolar_eq_innerDual_of_apply_eq_zero {K : _root_.ProperCone ℝ G} {g : E → G}
    {x : E} (hx : g x = 0) :
    activePolar K g x = _root_.ProperCone.innerDual (K : Set G) := by
  ext μ
  simp [hx]

/-- Bipolar identity for active polar cones: the double inner dual of `activePolar K g x` equals
`activePolar K g x`. -/
theorem activePolar_bipolar (K : _root_.ProperCone ℝ G) (g : E → G) (x : E) :
    _root_.ProperCone.innerDual (_root_.ProperCone.innerDual (activePolar K g x : Set G)) =
      activePolar K g x :=
  _root_.ProperCone.innerDual_innerDual (activePolar K g x)

end ActivePolar

section ActivePolarProdLp
variable {E G₁ G₂ : Type*}
  [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [CompleteSpace G₁]
  [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂] [CompleteSpace G₂]

/-- Product decomposition of `PaperLib.ProperCone.activePolar` under `ProperCone.prodLp` when
each constraint component satisfies `g₁ x ∈ -(K₁ : Set G₁)` and `g₂ x ∈ -(K₂ : Set G₂)`. -/
theorem activePolar_prodLp {K₁ : _root_.ProperCone ℝ G₁} {K₂ : _root_.ProperCone ℝ G₂}
    {g₁ : E → G₁} {g₂ : E → G₂} {x : E}
    (hg₁ : g₁ x ∈ -(K₁ : Set G₁)) (hg₂ : g₂ x ∈ -(K₂ : Set G₂)) :
    activePolar (K₁.prodLp K₂) (fun z ↦ WithLp.toLp 2 (g₁ z, g₂ z)) x =
      (activePolar K₁ g₁ x).prodLp (activePolar K₂ g₂ x) := by
  ext μ
  simp only [mem_activePolar_iff, _root_.ProperCone.innerDual_prodLp,
    _root_.ProperCone.mem_prodLp_iff]
  rw [WithLp.prod_inner_apply]
  change (μ.ofLp.1 ∈ _root_.ProperCone.innerDual (K₁ : Set G₁) ∧
      μ.ofLp.2 ∈ _root_.ProperCone.innerDual (K₂ : Set G₂)) ∧
      ⟪μ.ofLp.1, g₁ x⟫_ℝ + ⟪μ.ofLp.2, g₂ x⟫_ℝ = 0 ↔
    (μ.ofLp.1 ∈ _root_.ProperCone.innerDual (K₁ : Set G₁) ∧ ⟪μ.ofLp.1, g₁ x⟫_ℝ = 0) ∧
      (μ.ofLp.2 ∈ _root_.ProperCone.innerDual (K₂ : Set G₂) ∧ ⟪μ.ofLp.2, g₂ x⟫_ℝ = 0)
  have hle1 : ∀ μ₁ ∈ _root_.ProperCone.innerDual (K₁ : Set G₁), ⟪μ₁, g₁ x⟫_ℝ ≤ 0 :=
    fun μ₁ hμ₁ ↦ by
      have hnn := _root_.ProperCone.mem_innerDual.mp hμ₁ (Set.mem_neg.mp hg₁)
      rwa [inner_neg_left, real_inner_comm, neg_nonneg] at hnn
  have hle2 : ∀ μ₂ ∈ _root_.ProperCone.innerDual (K₂ : Set G₂), ⟪μ₂, g₂ x⟫_ℝ ≤ 0 :=
    fun μ₂ hμ₂ ↦ by
      have hnn := _root_.ProperCone.mem_innerDual.mp hμ₂ (Set.mem_neg.mp hg₂)
      rwa [inner_neg_left, real_inner_comm, neg_nonneg] at hnn
  refine ⟨fun ⟨⟨h1, h2⟩, hsum⟩ ↦ ?_, fun ⟨⟨h1, hz1⟩, ⟨h2, hz2⟩⟩ ↦
    ⟨⟨h1, h2⟩, by rw [hz1, hz2, add_zero]⟩⟩
  have h₁ : ⟪μ.ofLp.1, g₁ x⟫_ℝ ≤ 0 := hle1 μ.ofLp.1 h1
  have h₂ : ⟪μ.ofLp.2, g₂ x⟫_ℝ ≤ 0 := hle2 μ.ofLp.2 h2
  exact ⟨⟨h1, by linarith [hsum]⟩, ⟨h2, by linarith [hsum]⟩⟩

end ActivePolarProdLp

section ZeroInteriorAndSalient
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- In a complete real inner product space `F`, `0 ∉ interior (ProperCone.innerDual (C : Set F))`
if and only if `C ≠ ⊥`. -/
theorem zero_notMem_interior_innerDual_iff (C : _root_.ProperCone ℝ F) :
    (0 : F) ∉ interior (_root_.ProperCone.innerDual (C : Set F) : Set F) ↔ C ≠ ⊥ := by
  rw [not_iff_not]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    ext x
    simp only [ClosedSubmodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ C.zero_mem⟩
    by_contra hx0
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : F := -(r / (2 * ‖x‖)) • x
    have hy_ball : y ∈ Metric.ball (0 : F) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_neg,
        Real.norm_of_nonneg (by positivity)]
      have hmul : r / (2 * ‖x‖) * ‖x‖ = r / 2 := by field_simp [hnorm.ne']
      linarith
    have hy_dual : y ∈ _root_.ProperCone.innerDual (C : Set F) := hball hy_ball
    have hnonneg : 0 ≤ ⟪x, y⟫_ℝ := _root_.ProperCone.mem_innerDual.mp hy_dual hx
    have hneg : ⟪x, y⟫_ℝ = -(r / (2 * ‖x‖)) * ‖x‖ ^ 2 := by
      dsimp [y]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hlt : -(r / (2 * ‖x‖) * ‖x‖ ^ 2) < 0 :=
      neg_lt_zero.mpr (mul_pos (div_pos hr (mul_pos two_pos hnorm)) (sq_pos_of_pos hnorm))
    linarith
  · rintro rfl
    have huniv :
        (_root_.ProperCone.innerDual ((⊥ : _root_.ProperCone ℝ F) : Set F) : Set F) = Set.univ := by
      ext y
      simp only [_root_.ProperCone.mem_innerDual, SetLike.mem_coe, ClosedSubmodule.mem_bot,
        Set.mem_univ, iff_true]
      rintro x rfl
      simp
    rw [huniv, interior_univ]
    exact Set.mem_univ 0

/-- If `C ≠ ⊥`, then every vector in `interior (ProperCone.innerDual (C : Set F))` is
nonzero. -/
theorem ne_zero_of_mem_interior_innerDual {C : _root_.ProperCone ℝ F} (hC : C ≠ ⊥) {lam : F}
    (hlam : lam ∈ interior (_root_.ProperCone.innerDual (C : Set F) : Set F)) : lam ≠ 0 := by
  rintro rfl
  exact (zero_notMem_interior_innerDual_iff C).mpr hC hlam

end ZeroInteriorAndSalient

section SalientNegInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every salient proper cone `P` in a nontrivial finite-dimensional real inner product space `E`
admits a nonzero vector `η : E` with `⟪η, p⟫_ℝ < 0` for every nonzero `p ∈ P`. -/
theorem exists_neg_inner_of_isSalient [Nontrivial E]
    {P : _root_.ProperCone ℝ E} (hP : P.IsSalient) :
    ∃ η : E, η ≠ 0 ∧ ∀ p ∈ P, p ≠ 0 → ⟪η, p⟫_ℝ < 0 := by
  by_cases hPbot : P = ⊥
  · obtain ⟨η, hη⟩ := exists_ne (0 : E)
    refine ⟨η, hη, fun p hp hp0 ↦ ?_⟩
    rw [hPbot, ClosedSubmodule.mem_bot] at hp
    exact False.elim (hp0 hp)
  · obtain ⟨w, hw⟩ := (_root_.ProperCone.isSolid_innerDual_iff_isSalient).mpr hP
    have hw0 : w ≠ 0 := ne_zero_of_mem_interior_innerDual hPbot hw
    refine ⟨-w, neg_ne_zero.mpr hw0, fun p hp hp0 ↦ ?_⟩
    have hp_dual :
        p ∈ _root_.ProperCone.innerDual (_root_.ProperCone.innerDual (P : Set E) : Set E) := by
      rwa [P.innerDual_innerDual]
    have hpos : 0 < ⟪w, p⟫_ℝ :=
      _root_.ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hw hp_dual hp0
    rw [inner_neg_left]
    linarith

end SalientNegInner

section ConicImageClosed
variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `F` is finite-dimensional and `Q : ProperCone ℝ F` meets `ker T` trivially
(`∀ z ∈ Q, T z = 0 → z = 0`), then the linear image `T '' (Q : Set F)` is closed in `E`. -/
theorem isClosed_image_of_ker_inter_eq_bot (Q : _root_.ProperCone ℝ F) (T : F →L[ℝ] E)
    (hker : ∀ z ∈ Q, T z = 0 → z = 0) : IsClosed (T '' (Q : Set F)) := by
  let S : Set F := Metric.sphere (0 : F) 1 ∩ (Q : Set F)
  rcases S.eq_empty_or_nonempty with hS | hS
  · have himg : T '' (Q : Set F) = {0} := by
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨?_, fun hy ↦ ⟨0, Q.zero_mem, hy ▸ map_zero T⟩⟩
      rintro ⟨z, hz, rfl⟩
      by_cases hz0 : z = 0
      · rw [hz0, map_zero]
      · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hunit : ‖z‖⁻¹ • z ∈ S := by
          refine ⟨?_, Q.smul_mem hz (inv_nonneg.mpr hnorm.le)⟩
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
            inv_mul_cancel₀ hnorm.ne']
        rw [hS] at hunit
        exact False.elim hunit
    rw [himg]
    exact isClosed_singleton
  · have hcomp : IsCompact S := (isCompact_sphere (0 : F) 1).inter_right Q.isClosed
    obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hS T.continuous.norm.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by have h1 := hu₀.1; simp [h0] at h1
    have hTu₀_ne : T u₀ ≠ 0 := fun hT0 ↦ hu₀_ne (hker u₀ hu₀.2 hT0)
    set δ : ℝ := ‖T u₀‖
    have hδ : 0 < δ := norm_pos_iff.mpr hTu₀_ne
    have hbound : ∀ z ∈ Q, δ * ‖z‖ ≤ ‖T z‖ := by
      intro z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hunit : ‖z‖⁻¹ • z ∈ S := by
          refine ⟨?_, Q.smul_mem hz (inv_nonneg.mpr hn.le)⟩
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
            inv_mul_cancel₀ hn.ne']
        have hle : δ ≤ ‖T (‖z‖⁻¹ • z)‖ := hmin hunit
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
          le_inv_mul_iff₀' hn] at hle
        exact hle
    rw [← closure_subset_iff_isClosed]
    intro y hy
    let R : ℝ := δ⁻¹ * (‖y‖ + 1)
    let K₀ : Set F := (Q : Set F) ∩ Metric.closedBall 0 R
    have hK₀_closed : IsClosed (T '' K₀) :=
      ((isCompact_closedBall (0 : F) R).inter_left Q.isClosed |>.image T.continuous).isClosed
    suffices hyK₀ : y ∈ closure (T '' K₀) from
      Set.image_mono Set.inter_subset_left (hK₀_closed.closure_eq ▸ hyK₀)
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨w, ⟨hwV, hwy⟩, z, hzQ, rfl⟩ := mem_closure_iff_nhds.mp hy
      (V ∩ Metric.ball y 1) (Filter.inter_mem hV (Metric.ball_mem_nhds y zero_lt_one))
    refine ⟨T z, hwV, z, ⟨hzQ, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hwy
    have hTz_norm : ‖T z‖ ≤ ‖y‖ + 1 := by linarith [norm_sub_norm_le (T z) y]
    refine (le_inv_mul_iff₀' hδ).mpr ?_
    rw [mul_comm]
    exact (hbound z hzQ).trans hTz_norm

/-- The linear image `T '' (Q : Set F)` packaged as a `ProperCone ℝ E` when `F` is
finite-dimensional and `ker T ∩ Q = {0}`. -/
@[expose] def imageOfKerEqBot (Q : _root_.ProperCone ℝ F) (T : F →L[ℝ] E)
    (hker : ∀ z ∈ Q, T z = 0 → z = 0) : _root_.ProperCone ℝ E where
  carrier := T '' (Q : Set F)
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, Q.add_mem hx hy, map_add T x y⟩
  zero_mem' := ⟨0, Q.zero_mem, map_zero T⟩
  smul_mem' c _ := by
    rintro ⟨x, hx, rfl⟩
    exact ⟨c.val • x, Q.smul_mem hx c.val_nonneg, map_smul T c.val x⟩
  isClosed' := isClosed_image_of_ker_inter_eq_bot Q T hker

/-- Definitional carrier equality for `PaperLib.ProperCone.imageOfKerEqBot`. -/
lemma imageOfKerEqBot_def (Q : _root_.ProperCone ℝ F) (T : F →L[ℝ] E)
    (hker : ∀ z ∈ Q, T z = 0 → z = 0) :
    (imageOfKerEqBot Q T hker : Set E) = T '' (Q : Set F) := rfl

/-- Membership in `PaperLib.ProperCone.imageOfKerEqBot Q T hker` means lying in
`T '' (Q : Set F)`. -/
@[grind =] lemma mem_imageOfKerEqBot_iff {Q : _root_.ProperCone ℝ F} {T : F →L[ℝ] E}
    {hker : ∀ z ∈ Q, T z = 0 → z = 0} {y : E} :
    y ∈ imageOfKerEqBot Q T hker ↔ ∃ z ∈ Q, T z = y := Iff.rfl

/-- If `Q` is salient and `ker T ∩ Q = {0}`, then `PaperLib.ProperCone.imageOfKerEqBot Q T hker`
is salient. -/
theorem IsSalient.imageOfKerEqBot {Q : _root_.ProperCone ℝ F} (hQ : Q.IsSalient) (T : F →L[ℝ] E)
    (hker : ∀ z ∈ Q, T z = 0 → z = 0) : (imageOfKerEqBot Q T hker).IsSalient := by
  rintro _ ⟨z₁, hz₁, rfl⟩ hneg
  obtain ⟨z₂, hz₂, hz₂_eq⟩ := mem_imageOfKerEqBot_iff.mp hneg
  have hsum : T (z₁ + z₂) = 0 := by rw [map_add, hz₂_eq, add_neg_cancel]
  have hz_eq : z₂ = -z₁ := eq_neg_of_add_eq_zero_right (hker _ (Q.add_mem hz₁ hz₂) hsum)
  rw [hQ hz₁ (hz_eq ▸ hz₂), map_zero]

end ConicImageClosed

end PaperLib.ProperCone

/-! ### Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 2)` -/

namespace PaperLib.Optimization

section PlanarWitnesses

private lemma norm_add_smul_lt_max_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hyx : y ≠ x) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖x + t • (y - x)‖ < max ‖x‖ ‖y‖ := by
  have heq : x + t • (y - x) = (1 - t) • x + t • y := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [heq]
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
  rcases eq_or_ne ‖x‖ ‖y‖ with hnorm | hnorm
  · have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm))
    have hinner : ⟪x, y⟫_ℝ < ‖x‖ * ‖y‖ := by
      rw [norm_sub_sq_real, ← hnorm] at hdiff_pos
      rw [← hnorm]
      linarith
    have hsq : ‖(1 - t) • x + t • y‖ ^ 2 < (max ‖x‖ ‖y‖) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ht1_pos.le,
        Real.norm_of_nonneg ht0.le, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        ← hnorm, max_self]
      have hmul_lt : 2 * ((1 - t) * (t * ⟪x, y⟫_ℝ)) < 2 * ((1 - t) * (t * (‖x‖ * ‖y‖))) := by
        nlinarith [mul_pos ht1_pos ht0]
      rw [← hnorm] at hmul_lt
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))).mp hsq
  · have htri : ‖(1 - t) • x + t • y‖ ≤ (1 - t) * ‖x‖ + t * ‖y‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1_pos.le, Real.norm_of_nonneg ht0.le]
    have hstrict : (1 - t) * ‖x‖ + t * ‖y‖ < max ‖x‖ ‖y‖ := by
      rcases lt_or_gt_of_ne hnorm with hlt | hgt
      · rw [max_eq_right hlt.le]
        have hm := mul_lt_mul_of_pos_left hlt ht1_pos
        linarith
      · rw [max_eq_left hgt.le]
        have hm := mul_lt_mul_of_pos_left hgt ht0
        linarith
    exact htri.trans_lt hstrict

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `x ↦ Real.log (1 + ‖x‖ ^ 2)` is strictly
quasiconvex on `Set.univ` (and hence quasiconvex), yet not convex on `Set.univ`. -/
theorem strictlyQuasiconvexOn_log_one_add_norm_sq :
    StrictlyQuasiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ Real.log (1 + ‖x‖ ^ 2)) ∧
      ¬ ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ Real.log (1 + ‖x‖ ^ 2)) := by
  refine ⟨⟨convex_univ, fun x _ y _ hyx t ht ↦ ?_⟩, fun hconv ↦ ?_⟩
  · have hnorm_lt : ‖x + t • (y - x)‖ < max ‖x‖ ‖y‖ :=
      norm_add_smul_lt_max_of_ne hyx ht.1 ht.2
    have hsq_lt : ‖x + t • (y - x)‖ ^ 2 < max (‖x‖ ^ 2) (‖y‖ ^ 2) := by
      rcases le_total ‖x‖ ‖y‖ with hxy | hyx'
      · have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg x]
        rw [max_eq_right hxy] at hnorm_lt
        rw [max_eq_right hsq]
        exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_lt
      · have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg y]
        rw [max_eq_left hyx'] at hnorm_lt
        rw [max_eq_left hsq]
        exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_lt
    have hadd_lt : 1 + ‖x + t • (y - x)‖ ^ 2 < max (1 + ‖x‖ ^ 2) (1 + ‖y‖ ^ 2) := by
      rw [← add_max]; linarith
    rcases le_total (1 + ‖x‖ ^ 2) (1 + ‖y‖ ^ 2) with hxy | hyx'
    · rw [max_eq_right hxy] at hadd_lt
      have hlog := Real.strictMonoOn_log (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) hadd_lt
      exact hlog.trans_le (le_max_right _ _)
    · rw [max_eq_left hyx'] at hadd_lt
      have hlog := Real.strictMonoOn_log (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) hadd_lt
      exact hlog.trans_le (le_max_left _ _)
  · have hineq := hconv.2 (Set.mem_univ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
      (Set.mem_univ (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ) • (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[2, 0] := by
      ext i; fin_cases i <;> norm_num
    have hn1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    have hn2 : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (4 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    have hn3 : ‖(!₂[3, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (9 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    change Real.log (1 + ‖(1 / 2 : ℝ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ) • (!₂[3, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≤
      (1 / 2 : ℝ) • Real.log (1 + ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2) +
        (1 / 2 : ℝ) • Real.log (1 + ‖(!₂[3, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2) at hineq
    rw [hmid, hn1, hn2, hn3] at hineq
    simp only [smul_eq_mul] at hineq
    have hexp : Real.exp ((2 : ℕ) * Real.log 5) ≤ Real.exp (Real.log 2 + Real.log 10) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
    norm_num at hexp

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `x ↦ -‖x‖ ^ 2` is not quasiconvex (and
hence neither strictly quasiconvex nor pseudoconvex) on `Set.univ`. -/
theorem not_quasiconvexOn_neg_norm_sq :
    ¬ QuasiconvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun x ↦ -‖x‖ ^ 2) := by
  rw [quasiconvexOn_iff_le_max]
  rintro ⟨_, hle⟩
  have h := hle (Set.mem_univ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
    (Set.mem_univ (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
      (1 / 2 : ℝ) • (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> norm_num
  rw [hmid, norm_zero] at h
  have hn1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hn2 : ‖(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  rw [hn1, hn2] at h
  norm_num at h

private lemma hasFDerivAt_coordProj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) x :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_coordPowAdd (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i ^ 3 + z.ofLp i)
      ((3 * x.ofLp i ^ 2 + 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) x := by
  have hp := hasFDerivAt_coordProj i x
  convert (hp.pow 3).add hp using 1
  ext v
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `x ↦ !₂[x 0 ^ 3 + x 0, x 1 ^ 3 + x 1]` is
`ProperCone.nonnegOrthant (Fin 2)`-pseudoconvex (and hence cone-quasiconvex) on `Set.univ`. -/
theorem conePseudoconvexOn_cubicAdd_nonnegOrthant :
    ConePseudoconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (_root_.ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ !₂[x 0 ^ 3 + x 0, x 1 ^ 3 + x 1]) := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x i ↦ x.ofLp i ^ 3 + x.ofLp i
  let dg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    fun x ↦ ContinuousLinearMap.pi fun i ↦
      (3 * x.ofLp i ^ 2 + 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i
  have hdg : ∀ x, HasFDerivAt (fun z ↦ L (g z)) (L.comp (dg x)) x := fun x ↦
    L.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_coordPowAdd i x)
  have hf_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0 ^ 3 + x 0, x 1 ^ 3 + x 1]) =
      fun x ↦ L (g x) := by
    ext x i; fin_cases i <;> rfl
  rw [hf_eq, conePseudoconvexOn_iff]
  refine ⟨fun x _ ↦ (hdg x).differentiableAt.differentiableWithinAt, fun x _ y _ hyx ↦ ?_⟩
  rw [_root_.ProperCone.mem_interior_nonnegOrthant_iff] at hyx ⊢
  rw [(hdg x).fderiv]
  intro i
  have hi := hyx i
  have hcoord : y.ofLp i - x.ofLp i < 0 := by
    by_contra hge; push Not at hge
    have hdiff_id : (y.ofLp i ^ 3 + y.ofLp i) - (x.ofLp i ^ 3 + x.ofLp i) =
        (y.ofLp i - x.ofLp i) *
          ((y.ofLp i + x.ofLp i / 2) ^ 2 + 3 / 4 * x.ofLp i ^ 2 + 1) := by ring
    have hfactor : 0 ≤ (y.ofLp i + x.ofLp i / 2) ^ 2 + 3 / 4 * x.ofLp i ^ 2 + 1 := by positivity
    have hge_diff : 0 ≤ (y.ofLp i ^ 3 + y.ofLp i) - (x.ofLp i ^ 3 + x.ofLp i) := by
      rw [hdiff_id]
      exact mul_nonneg hge hfactor
    have hval : (L (g x) - L (g y)).ofLp i =
        (x.ofLp i ^ 3 + x.ofLp i) - (y.ofLp i ^ 3 + y.ofLp i) := rfl
    linarith [hi, hge_diff, hval]
  have hpos : 0 < 3 * x.ofLp i ^ 2 + 1 := by positivity
  have hder : (-(L.comp (dg x)) (y - x)).ofLp i =
      (3 * x.ofLp i ^ 2 + 1) * -(y.ofLp i - x.ofLp i) := by
    change -((3 * x.ofLp i ^ 2 + 1) * (y.ofLp i - x.ofLp i)) = _
    ring
  rw [hder]
  exact mul_pos hpos (neg_pos.mpr hcoord)

private lemma hasFDerivAt_coordCube (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i ^ 3)
      ((3 * x.ofLp i ^ 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) x := by
  simpa using (hasFDerivAt_coordProj i x).pow 3

/-- Separating witness on `EuclideanSpace ℝ (Fin 2)`: `x ↦ !₂[x 0 ^ 3, x 1 ^ 3]` is
`ProperCone.nonnegOrthant (Fin 2)`-quasiconvex on `Set.univ` yet fails to be
`ProperCone.nonnegOrthant (Fin 2)`-pseudoconvex on `Set.univ`. -/
theorem coneQuasiconvexOn_cubic_and_not_conePseudoconvexOn_nonnegOrthant :
    ConeQuasiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (_root_.ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ !₂[x 0 ^ 3, x 1 ^ 3]) ∧
      ¬ ConePseudoconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (_root_.ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ !₂[x 0 ^ 3, x 1 ^ 3]) := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x i ↦ x.ofLp i ^ 3
  let dg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    fun x ↦ ContinuousLinearMap.pi fun i ↦
      (3 * x.ofLp i ^ 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i
  have hdg : ∀ x, HasFDerivAt (fun z ↦ L (g z)) (L.comp (dg x)) x := fun x ↦
    L.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_coordCube i x)
  have hf_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0 ^ 3, x 1 ^ 3]) = fun x ↦ L (g x) := by
    ext x i; fin_cases i <;> rfl
  rw [hf_eq]
  refine ⟨?_, ?_⟩
  · rw [coneQuasiconvexOn_iff]
    refine ⟨fun x _ ↦ (hdg x).differentiableAt.differentiableWithinAt, fun x _ y _ hyx ↦ ?_⟩
    rw [_root_.ProperCone.mem_interior_nonnegOrthant_iff] at hyx
    rw [SetLike.mem_coe, _root_.ProperCone.mem_nonnegOrthant_iff, (hdg x).fderiv]
    intro i
    have hi := hyx i
    have hcoord : y.ofLp i - x.ofLp i ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hdiff_id : y.ofLp i ^ 3 - x.ofLp i ^ 3 =
          (y.ofLp i - x.ofLp i) * ((y.ofLp i + x.ofLp i / 2) ^ 2 + 3 / 4 * x.ofLp i ^ 2) := by
        ring
      have hfactor : 0 ≤ (y.ofLp i + x.ofLp i / 2) ^ 2 + 3 / 4 * x.ofLp i ^ 2 := by positivity
      have hge_diff : 0 ≤ y.ofLp i ^ 3 - x.ofLp i ^ 3 := by
        rw [hdiff_id]
        exact mul_nonneg hgt.le hfactor
      have hval : (L (g x) - L (g y)).ofLp i = x.ofLp i ^ 3 - y.ofLp i ^ 3 := rfl
      linarith [hi, hge_diff, hval]
    have hder : (-(L.comp (dg x)) (y - x)).ofLp i =
        (3 * x.ofLp i ^ 2) * -(y.ofLp i - x.ofLp i) := by
      change -((3 * x.ofLp i ^ 2) * (y.ofLp i - x.ofLp i)) = _
      ring
    rw [hder]
    exact mul_nonneg (by positivity) (neg_nonneg.mpr hcoord)
  · rw [conePseudoconvexOn_iff]
    rintro ⟨_, hps⟩
    have hyx : L (g 0) - L (g !₂[-1, -1]) ∈
        interior (_root_.ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [_root_.ProperCone.mem_interior_nonnegOrthant_iff]
      intro i; fin_cases i <;> norm_num [L, g]
    have hderiv := hps (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (Set.mem_univ (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2))) hyx
    rw [(hdg 0).fderiv, _root_.ProperCone.mem_interior_nonnegOrthant_iff] at hderiv
    have h0 := hderiv 0
    simp [L, dg] at h0

private lemma hasFDerivAt_negCoordSq (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(z.ofLp i ^ 2))
      ((-2 * x.ofLp i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) x := by
  convert ((hasFDerivAt_coordProj i x).pow 2).neg using 1
  ext v
  simp only [neg_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `x ↦ !₂[-(x 0 ^ 2), x 1]` fails to be
`ProperCone.nonnegOrthant (Fin 2)`-quasiconvex on `Set.univ`. -/
theorem not_coneQuasiconvexOn_negSq_nonnegOrthant :
    ¬ ConeQuasiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (_root_.ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ !₂[-(x 0 ^ 2), x 1]) := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x i ↦
    if i = 0 then -(x.ofLp 0 ^ 2) else x.ofLp 1
  let dg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    fun x ↦ ContinuousLinearMap.pi fun i ↦
      if i = 0 then (-2 * x.ofLp 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
      else PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hdg : ∀ x, HasFDerivAt (fun z ↦ L (g z)) (L.comp (dg x)) x := by
    intro x
    refine L.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact hasFDerivAt_negCoordSq 0 x
    · exact hasFDerivAt_coordProj 1 x
  have hf_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[-(x 0 ^ 2), x 1]) = fun x ↦ L (g x) := by
    ext x i; fin_cases i <;> rfl
  rw [hf_eq, coneQuasiconvexOn_iff]
  rintro ⟨_, hqc⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
  let y₀ : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  have hyx : L (g x₀) - L (g y₀) ∈
      interior (_root_.ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [_root_.ProperCone.mem_interior_nonnegOrthant_iff]
    intro i; fin_cases i <;> norm_num [L, g, x₀, y₀]
  have hderiv := hqc (Set.mem_univ x₀) (Set.mem_univ y₀) hyx
  rw [(hdg x₀).fderiv, SetLike.mem_coe, _root_.ProperCone.mem_nonnegOrthant_iff] at hderiv
  have h0 := hderiv 0
  change 0 ≤ -((-2 * x₀.ofLp 0) * (y₀.ofLp 0 - x₀.ofLp 0)) at h0
  norm_num [x₀, y₀] at h0

/-- Concrete active-polar cone witness on `EuclideanSpace ℝ (Fin 2)`: for
`K = nonnegOrthant (Fin 2)` and `g x = !₂[x 0, x 1 + 1]` at `x = 0`,
`PaperLib.ProperCone.activePolar K g 0` equals `ProperCone.planarRay`. -/
theorem activePolar_nonnegOrthant_fin_two :
    PaperLib.ProperCone.activePolar (_root_.ProperCone.nonnegOrthant (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0, x 1 + 1]) 0 = _root_.ProperCone.planarRay := by
  ext μ
  rw [PaperLib.ProperCone.mem_activePolar_iff,
    (_root_.ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
    _root_.ProperCone.mem_nonnegOrthant_iff, _root_.ProperCone.mem_planarRay_iff,
    Fin.forall_fin_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, zero_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real, zero_mul, one_mul]
  exact ⟨fun ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.ge⟩, h1⟩⟩

private theorem imageOfKerEqBot_diagRay_witness :
    ∃ (T : EuclideanSpace ℝ Unit →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hker : ∀ z ∈ _root_.ProperCone.nonnegOrthant Unit, T z = 0 → z = 0),
      (PaperLib.ProperCone.imageOfKerEqBot
        (_root_.ProperCone.nonnegOrthant Unit) T hker).IsSalient ∧
      ∀ p ∈ PaperLib.ProperCone.imageOfKerEqBot (_root_.ProperCone.nonnegOrthant Unit) T hker,
        p ≠ 0 → ⟪(!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)), p⟫_ℝ < 0 := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let T : EuclideanSpace ℝ Unit →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    L.comp (ContinuousLinearMap.pi fun _ : Fin 2 ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Unit ↦ ℝ) ())
  have hker : ∀ z ∈ _root_.ProperCone.nonnegOrthant Unit, T z = 0 → z = 0 := by
    intro z _ hz
    ext i; rcases i with ⟨⟩
    exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hz
  refine ⟨T, hker,
    PaperLib.ProperCone.IsSalient.imageOfKerEqBot
      (_root_.ProperCone.isRegular_nonnegOrthant Unit).isSalient T hker, ?_⟩
  rintro p ⟨z, hz, rfl⟩ hp0
  have hz0 : z ≠ 0 := fun h ↦ hp0 (by rw [h, map_zero])
  have hz_pos : 0 < z.ofLp () := by
    refine lt_of_le_of_ne (hz ()) (fun h ↦ hz0 ?_)
    ext i; rcases i with ⟨⟩; exact h.symm
  have h0 : (T z).ofLp 0 = z.ofLp () := rfl
  have h1 : (T z).ofLp 1 = z.ofLp () := rfl
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one,
    h0, h1]
  linarith

end PlanarWitnesses

end PaperLib.Optimization
