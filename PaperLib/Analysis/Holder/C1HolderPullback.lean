module

public import PaperLib.Analysis.Analytic.StarShapedIntegral
public import PaperLib.Analysis.Holder.ClosureC1Holder
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.Holder

/-!
# Smooth Constructors and Real Analyticity of Dilation Pullbacks in `C^{1,α}`

This module provides Lipschitz, `C^2`, and convex `C^2` constructors into
`HolderPotential.ClosureC1Holder α U F`, together with the dilation pullback
`ε ↦ (t ↦ h (ε • t))` and a proof of its real analyticity in the dilation parameter `ε` under
standard Lean axioms.

## Main declarations

* `HolderPotential.ClosureC1Holder.lipschitzOnWith_of_dist_lt_of_bound`,
  `HolderPotential.ClosureC1Holder.ofLipschitzFDeriv`,
  `HolderPotential.ClosureC1Holder.norm_ofLipschitzFDeriv_le`: Lipschitz jet constructor with
  linear norm bound.
* `HolderPotential.ClosureC1Holder.ofContDiffOnTwo`,
  `HolderPotential.ClosureC1Holder.ofContDiffOnTwoConvex`: constructors from `C^2` functions on
  neighborhoods of `closure U` and explicit linear norm bounds on convex neighborhoods.
* `HolderPotential.dilationPullback`, `HolderPotential.dilationPullback_apply`,
  `HolderPotential.gradHolder_dilationPullback_apply`: dilation pullback `t ↦ h (ε • t)` into
  `ClosureC1Holder α V F`.
* `HolderPotential.analyticAt_dilationPullback`,
  `HolderPotential.analyticOnNhd_dilationPullback`: real analyticity of `dilationPullback` in `ε`
  whenever `ε • closure V ⊆ Ωo` and `h` is real analytic on open `Ωo`.

## Source correspondence

* T. Valent, *Boundary Value Problems of Finite Elasticity*, Springer-Verlag, New York, 1988,
  Theorem 5.2 (specialized here to affine dilations in real-analytic targets).

## References

* Riccardo Molinarolo, *Existence of solutions for a singularly perturbed nonlinear
  non-autonomous transmission problem*, arXiv:2211.12533 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace HolderPotential

open Filter Metric Set Topology
open scoped NNReal ENNReal ContDiff

private lemma convex_lipschitzOnWith_of_nnnorm_fderiv_le {E₁ F₁ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {s : Set E₁} (hs : Convex ℝ s) {f : E₁ → F₁} {K : ℝ≥0}
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ s, ‖fderiv ℝ f x‖₊ ≤ K) :
    LipschitzOnWith K f s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le hd
      (fun z hz ↦ NNReal.coe_le_coe.mpr (hb z hz)) hs hy hx

namespace ClosureC1Holder

section Constructors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local boundedness and small-distance Lipschitz control imply global `LipschitzOnWith`. -/
theorem lipschitzOnWith_of_dist_lt_of_bound {X Y : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup Y] {s : Set X} {f : X → Y}
    {L B δ : ℝ≥0} (hδ : 0 < δ)
    (hloc : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ L * dist x y)
    (hB : ∀ x ∈ s, ‖f x‖ ≤ B) :
    LipschitzOnWith (max L (2 * B / δ)) f s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  by_cases hxy : dist x y < δ
  · calc
      dist (f x) (f y) ≤ (L : ℝ) * dist x y := hloc x hx y hy hxy
      _ ≤ ((max L (2 * B / δ) : ℝ≥0) : ℝ) * dist x y := by
            gcongr; exact le_max_left _ _
  · have hδ_le : (δ : ℝ) ≤ dist x y := le_of_not_gt hxy
    have hδpos : (0 : ℝ) < (δ : ℝ) := hδ
    have hdist : dist (f x) (f y) ≤ 2 * (B : ℝ) := by
      calc
        dist (f x) (f y) = ‖f x - f y‖ := dist_eq_norm _ _
        _ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hB x hx) (hB y hy)
        _ = 2 * (B : ℝ) := by ring
    calc
      dist (f x) (f y) ≤ 2 * (B : ℝ) := hdist
      _ = (2 * (B : ℝ) / (δ : ℝ)) * (δ : ℝ) := by field_simp [hδpos.ne']
      _ ≤ (2 * (B : ℝ) / (δ : ℝ)) * dist x y := by gcongr
      _ ≤ ((max L (2 * B / δ) : ℝ≥0) : ℝ) * dist x y := by
            gcongr
            exact_mod_cast le_max_right L (2 * B / δ)

private theorem holderWith_of_lipschitz_norm_le {X Y : Type*} [MetricSpace X]
    [SeminormedAddCommGroup Y] {α L M : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    {g : X → Y} (hg_norm : ∀ x, ‖g x‖ ≤ M) (hg_lip : LipschitzWith L g) :
    HolderWith (L + 2 * M) α g :=
  holderOnWith_univ.mp (LipschitzOnWith.holderOnWith_of_norm_le
    (hg_lip.lipschitzOnWith (s := Set.univ)) (fun x _ ↦ hg_norm x) (by exact_mod_cast hα))

private def holderSpaceOfLipschitz {X : Type*} [MetricSpace X] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α L M : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (g : X → Y) (hg_norm : ∀ x, ‖g x‖ ≤ M) (hg_lip : LipschitzWith L g) :
    TauCeti.HolderSpace α X Y :=
  let bcf : BoundedContinuousFunction X Y :=
    BoundedContinuousFunction.mkOfBound ⟨g, hg_lip.continuous⟩ (2 * M) fun x y ↦ by
      rw [dist_eq_norm]
      exact (norm_sub_le (g x) (g y)).trans (by linarith [hg_norm x, hg_norm y])
  have hmem : MemHolder α (bcf : X → Y) := by
    change MemHolder α g
    exact (holderWith_of_lipschitz_norm_le hα hg_norm hg_lip).memHolder
  TauCeti.HolderSpace.ofBoundedContinuousFunction bcf hmem

private theorem holderSpaceOfLipschitz_apply {X : Type*} [MetricSpace X] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α L M : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (g : X → Y) (hg_norm : ∀ x, ‖g x‖ ≤ M) (hg_lip : LipschitzWith L g) (x : X) :
    holderSpaceOfLipschitz (α := α) hα g hg_norm hg_lip x = g x := by
  dsimp only [holderSpaceOfLipschitz]
  rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

private theorem norm_holderSpaceOfLipschitz_le {X : Type*} [MetricSpace X] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α L M : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (g : X → Y) (hg_norm : ∀ x, ‖g x‖ ≤ M) (hg_lip : LipschitzWith L g) :
    ‖holderSpaceOfLipschitz (α := α) hα g hg_norm hg_lip‖ ≤ 3 * (M : ℝ) + L := by
  have hval : ∀ x, ‖holderSpaceOfLipschitz (α := α) hα g hg_norm hg_lip x‖ ≤ (M : ℝ) := fun x ↦ by
    rw [holderSpaceOfLipschitz_apply]; exact hg_norm x
  have hhold0 := holderWith_of_lipschitz_norm_le hα hg_norm hg_lip
  have hhold : HolderWith (L + 2 * M) α (holderSpaceOfLipschitz (α := α) hα g hg_norm hg_lip) := by
    intro x y
    simp only [holderSpaceOfLipschitz_apply]
    exact hhold0 x y
  have hle := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (M := (M : ℝ))
    M.coe_nonneg hval hhold
  linarith [show ((L + 2 * M : ℝ≥0) : ℝ) = (L : ℝ) + 2 * (M : ℝ) by push_cast; rfl]

/-- Construct an element of `ClosureC1Holder α U F` from explicit uniform and Lipschitz bounds
on `closure U` together with interior Fréchet differentiability. When `closure (interior U) ≠
closure U`, returns `0` so the linear norm bound remains valid without extra domain hypotheses. -/
def ofLipschitzFDeriv {α : ℝ≥0} {U : Set E} (hα : (α : ℝ) ≤ 1)
    {M₀ M₁ L₀ L₁ : ℝ≥0} (f : E → F)
    (hf₀ : ∀ x ∈ closure U, ‖f x‖ ≤ M₀)
    (hf₁ : ∀ x ∈ closure U, ‖fderiv ℝ f x‖ ≤ M₁)
    (hLip₀ : LipschitzOnWith L₀ f (closure U))
    (hLip₁ : LipschitzOnWith L₁ (fderiv ℝ f) (closure U))
    (hdiff : ∀ x ∈ interior U, HasFDerivAt f (fderiv ℝ f x) x) :
    ClosureC1Holder α U F := by
  classical
  exact if hcl : closure (interior U) = closure U then
    let valH : TauCeti.HolderSpace α (closure U) F :=
      holderSpaceOfLipschitz hα (fun z : closure U ↦ f z.val)
        (fun z ↦ hf₀ z.val z.property) (lipschitzOnWith_iff_restrict.mp hLip₀)
    let gradH : TauCeti.HolderSpace α (closure U) (E →L[ℝ] F) :=
      holderSpaceOfLipschitz hα (fun z : closure U ↦ fderiv ℝ f z.val)
        (fun z ↦ hf₁ z.val z.property) (lipschitzOnWith_iff_restrict.mp hLip₁)
    ClosureC1Holder.mkOfHolder f valH gradH
      (fun z ↦ holderSpaceOfLipschitz_apply hα _ _ _ z)
      (fun x hx ↦ by
        have hgx : gradH ⟨x, subset_closure (interior_subset hx)⟩ = fderiv ℝ f x :=
          holderSpaceOfLipschitz_apply hα _ _ _ _
        rw [hgx]
        exact hdiff x hx)
      (fun z hz ↦ (hz (by rw [hcl]; exact z.property)).elim)
  else 0

theorem norm_ofLipschitzFDeriv_le {α : ℝ≥0} {U : Set E} (hα : (α : ℝ) ≤ 1)
    {M₀ M₁ L₀ L₁ : ℝ≥0} (f : E → F)
    (hf₀ : ∀ x ∈ closure U, ‖f x‖ ≤ M₀)
    (hf₁ : ∀ x ∈ closure U, ‖fderiv ℝ f x‖ ≤ M₁)
    (hLip₀ : LipschitzOnWith L₀ f (closure U))
    (hLip₁ : LipschitzOnWith L₁ (fderiv ℝ f) (closure U))
    (hdiff : ∀ x ∈ interior U, HasFDerivAt f (fderiv ℝ f x) x) :
    ‖ofLipschitzFDeriv (α := α) hα f hf₀ hf₁ hLip₀ hLip₁ hdiff‖ ≤
      3 * ((M₀ : ℝ) + M₁ + L₀ + L₁) := by
  by_cases hcl : closure (interior U) = closure U
  · rw [ofLipschitzFDeriv, dite_eq_left_of_eq_true (eq_true hcl), ClosureC1Holder.norm_def,
      ClosureC1Holder.valHolder_mkOfHolder, ClosureC1Holder.gradHolder_mkOfHolder]
    have h0 : ‖holderSpaceOfLipschitz hα (fun z : closure U ↦ f z.val)
          (fun z ↦ hf₀ z.val z.property) (lipschitzOnWith_iff_restrict.mp hLip₀)‖ ≤
        3 * ((M₀ : ℝ) + M₁ + L₀ + L₁) :=
      (norm_holderSpaceOfLipschitz_le hα _ _ _).trans
        (by linarith [M₁.coe_nonneg, L₀.coe_nonneg, L₁.coe_nonneg])
    have h1 : ‖holderSpaceOfLipschitz hα (fun z : closure U ↦ fderiv ℝ f z.val)
          (fun z ↦ hf₁ z.val z.property) (lipschitzOnWith_iff_restrict.mp hLip₁)‖ ≤
        3 * ((M₀ : ℝ) + M₁ + L₀ + L₁) :=
      (norm_holderSpaceOfLipschitz_le hα _ _ _).trans
        (by linarith [M₀.coe_nonneg, L₀.coe_nonneg, L₁.coe_nonneg])
    exact max_le h0 h1
  · rw [ofLipschitzFDeriv, dite_eq_right_iff.mpr fun h ↦ absurd h hcl, norm_zero]
    positivity

theorem ofLipschitzFDeriv_apply_of_closure_interior {α : ℝ≥0} {U : Set E}
    (hcl : closure (interior U) = closure U) (hα : (α : ℝ) ≤ 1)
    {M₀ M₁ L₀ L₁ : ℝ≥0} (f : E → F)
    (hf₀ : ∀ x ∈ closure U, ‖f x‖ ≤ M₀)
    (hf₁ : ∀ x ∈ closure U, ‖fderiv ℝ f x‖ ≤ M₁)
    (hLip₀ : LipschitzOnWith L₀ f (closure U))
    (hLip₁ : LipschitzOnWith L₁ (fderiv ℝ f) (closure U))
    (hdiff : ∀ x ∈ interior U, HasFDerivAt f (fderiv ℝ f x) x)
    (z : closure U) :
    ofLipschitzFDeriv (α := α) hα f hf₀ hf₁ hLip₀ hLip₁ hdiff z = f z.val := by
  rw [ofLipschitzFDeriv, dite_eq_left_of_eq_true (eq_true hcl), ← ClosureC1Holder.valHolder_apply,
    ClosureC1Holder.valHolder_mkOfHolder]
  exact holderSpaceOfLipschitz_apply hα (fun w : closure U ↦ f w.val)
    (fun w ↦ hf₀ w.val w.property) (lipschitzOnWith_iff_restrict.mp hLip₀) z

@[simp] theorem ofLipschitzFDeriv_apply {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : (α : ℝ) ≤ 1) {M₀ M₁ L₀ L₁ : ℝ≥0} (f : E → F)
    (hf₀ : ∀ x ∈ closure U, ‖f x‖ ≤ M₀)
    (hf₁ : ∀ x ∈ closure U, ‖fderiv ℝ f x‖ ≤ M₁)
    (hLip₀ : LipschitzOnWith L₀ f (closure U))
    (hLip₁ : LipschitzOnWith L₁ (fderiv ℝ f) (closure U))
    (hdiff : ∀ x ∈ interior U, HasFDerivAt f (fderiv ℝ f x) x)
    (z : closure U) :
    ofLipschitzFDeriv (α := α) hα f hf₀ hf₁ hLip₀ hLip₁ hdiff z = f z.val :=
  ofLipschitzFDeriv_apply_of_closure_interior (by simp [hU.interior_eq]) hα f hf₀ hf₁ hLip₀ hLip₁
    hdiff z

theorem gradHolder_ofLipschitzFDeriv_apply_of_closure_interior {α : ℝ≥0} {U : Set E}
    (hcl : closure (interior U) = closure U) (hα : (α : ℝ) ≤ 1)
    {M₀ M₁ L₀ L₁ : ℝ≥0} (f : E → F)
    (hf₀ : ∀ x ∈ closure U, ‖f x‖ ≤ M₀)
    (hf₁ : ∀ x ∈ closure U, ‖fderiv ℝ f x‖ ≤ M₁)
    (hLip₀ : LipschitzOnWith L₀ f (closure U))
    (hLip₁ : LipschitzOnWith L₁ (fderiv ℝ f) (closure U))
    (hdiff : ∀ x ∈ interior U, HasFDerivAt f (fderiv ℝ f x) x)
    (z : closure U) :
    (ofLipschitzFDeriv (α := α) hα f hf₀ hf₁ hLip₀ hLip₁ hdiff).gradHolder z =
      fderiv ℝ f z.val := by
  rw [ofLipschitzFDeriv, dite_eq_left_of_eq_true (eq_true hcl),
    ClosureC1Holder.gradHolder_mkOfHolder]
  exact holderSpaceOfLipschitz_apply hα (fun w : closure U ↦ fderiv ℝ f w.val)
    (fun w ↦ hf₁ w.val w.property) (lipschitzOnWith_iff_restrict.mp hLip₁) z

@[simp] theorem gradHolder_ofLipschitzFDeriv_apply {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : (α : ℝ) ≤ 1) {M₀ M₁ L₀ L₁ : ℝ≥0} (f : E → F)
    (hf₀ : ∀ x ∈ closure U, ‖f x‖ ≤ M₀)
    (hf₁ : ∀ x ∈ closure U, ‖fderiv ℝ f x‖ ≤ M₁)
    (hLip₀ : LipschitzOnWith L₀ f (closure U))
    (hLip₁ : LipschitzOnWith L₁ (fderiv ℝ f) (closure U))
    (hdiff : ∀ x ∈ interior U, HasFDerivAt f (fderiv ℝ f x) x)
    (z : closure U) :
    (ofLipschitzFDeriv (α := α) hα f hf₀ hf₁ hLip₀ hLip₁ hdiff).gradHolder z =
      fderiv ℝ f z.val :=
  gradHolder_ofLipschitzFDeriv_apply_of_closure_interior (by simp [hU.interior_eq]) hα f hf₀ hf₁
    hLip₀ hLip₁ hdiff z

private theorem contDiffOnTwo_bounds_of_isCompact [ProperSpace E]
    {U W : Set E} (hU_bdd : Bornology.IsBounded U) (hW_open : IsOpen W)
    (hUW : closure U ⊆ W) {f : E → F} (hf : ContDiffOn ℝ 2 f W) :
    ∃ (M₀ M₁ L₀ L₁ : ℝ≥0),
      (∀ x ∈ closure U, ‖f x‖ ≤ M₀) ∧
      (∀ x ∈ closure U, ‖fderiv ℝ f x‖ ≤ M₁) ∧
      LipschitzOnWith L₀ f (closure U) ∧
      LipschitzOnWith L₁ (fderiv ℝ f) (closure U) := by
  have hK : IsCompact (closure U) := hU_bdd.isCompact_closure
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hW_open hUW
  let δr : ℝ≥0 := ⟨δ / 2, by positivity⟩
  have hδr : 0 < δr := by change 0 < δ / 2; positivity
  have hC1 : ContDiffOn ℝ 1 (fderiv ℝ f) W := hf.fderiv_of_isOpen hW_open (by norm_num)
  have hf_cont : ContinuousOn f (closure U) := hf.continuousOn.mono hUW
  have hf1_cont : ContinuousOn (fderiv ℝ f) (closure U) := hC1.continuousOn.mono hUW
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hf_cont
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hf1_cont
  have hK_thick : IsCompact (cthickening (δ / 2) (closure U)) := hK.cthickening
  have hcthick_sub : cthickening (δ / 2) (closure U) ⊆ W :=
    (cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hthick
  have hf1_thick : ContinuousOn (fderiv ℝ f) (cthickening (δ / 2) (closure U)) :=
    hC1.continuousOn.mono hcthick_sub
  have hf2_thick : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (cthickening (δ / 2) (closure U)) :=
    (hC1.continuousOn_fderiv_of_isOpen hW_open le_rfl).mono hcthick_sub
  obtain ⟨B₁, hB₁⟩ := hK_thick.exists_bound_of_continuousOn hf1_thick
  obtain ⟨B₂, hB₂⟩ := hK_thick.exists_bound_of_continuousOn hf2_thick
  let M₀ : ℝ≥0 := C₀.toNNReal
  let M₁ : ℝ≥0 := C₁.toNNReal
  let K₁ : ℝ≥0 := B₁.toNNReal
  let K₂ : ℝ≥0 := B₂.toNNReal
  have hM₀ : ∀ x ∈ closure U, ‖f x‖ ≤ M₀ := fun x hx ↦
    (hC₀ x hx).trans (Real.le_coe_toNNReal C₀)
  have hM₁ : ∀ x ∈ closure U, ‖fderiv ℝ f x‖ ≤ M₁ := fun x hx ↦
    (hC₁ x hx).trans (Real.le_coe_toNNReal C₁)
  have hloc₀ : ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y < δr →
      dist (f x) (f y) ≤ K₁ * dist x y := by
    intro x hx y hy hxy
    have hball : ball x (δ / 2) ⊆ cthickening (δ / 2) (closure U) :=
      (ball_subset_thickening hx (δ / 2)).trans (thickening_subset_cthickening _ _)
    have hballW : ball x (δ / 2) ⊆ W := hball.trans hcthick_sub
    have hdiff_on : ∀ z ∈ ball x (δ / 2), DifferentiableAt ℝ f z := fun z hz ↦
      ((hf.differentiableOn (by norm_num)).differentiableAt (hW_open.mem_nhds (hballW hz)))
    have hbound : ∀ z ∈ ball x (δ / 2), ‖fderiv ℝ f z‖₊ ≤ K₁ := fun z hz ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hB₁ z (hball hz)).trans (Real.le_coe_toNNReal B₁)
    have hlip := convex_lipschitzOnWith_of_nnnorm_fderiv_le (convex_ball x (δ / 2)) hdiff_on hbound
    exact hlip.dist_le_mul x (mem_ball_self hδr) y (by rw [mem_ball, dist_comm]; exact hxy)
  have hloc₁ : ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y < δr →
      dist (fderiv ℝ f x) (fderiv ℝ f y) ≤ K₂ * dist x y := by
    intro x hx y hy hxy
    have hball : ball x (δ / 2) ⊆ cthickening (δ / 2) (closure U) :=
      (ball_subset_thickening hx (δ / 2)).trans (thickening_subset_cthickening _ _)
    have hballW : ball x (δ / 2) ⊆ W := hball.trans hcthick_sub
    have hdiff_on : ∀ z ∈ ball x (δ / 2), DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz ↦
      ((hC1.differentiableOn one_ne_zero).differentiableAt (hW_open.mem_nhds (hballW hz)))
    have hbound : ∀ z ∈ ball x (δ / 2), ‖fderiv ℝ (fderiv ℝ f) z‖₊ ≤ K₂ := fun z hz ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hB₂ z (hball hz)).trans (Real.le_coe_toNNReal B₂)
    have hlip := convex_lipschitzOnWith_of_nnnorm_fderiv_le (convex_ball x (δ / 2)) hdiff_on hbound
    exact hlip.dist_le_mul x (mem_ball_self hδr) y (by rw [mem_ball, dist_comm]; exact hxy)
  exact ⟨M₀, M₁, max K₁ (2 * M₀ / δr), max K₂ (2 * M₁ / δr), hM₀, hM₁,
    lipschitzOnWith_of_dist_lt_of_bound hδr hloc₀ hM₀,
    lipschitzOnWith_of_dist_lt_of_bound hδr hloc₁ hM₁⟩

/-- Construct an element of `ClosureC1Holder α U F` from a `C^2` map on an open neighborhood `W`
of `closure U` when `U` is bounded and `E` is proper (e.g. finite-dimensional). -/
def ofContDiffOnTwo [ProperSpace E] {α : ℝ≥0} {U W : Set E}
    (hU_bdd : Bornology.IsBounded U) (hα : (α : ℝ) ≤ 1)
    (hW_open : IsOpen W) (hUW : closure U ⊆ W) {f : E → F} (hf : ContDiffOn ℝ 2 f W) :
    ClosureC1Holder α U F :=
  let h := contDiffOnTwo_bounds_of_isCompact hU_bdd hW_open hUW hf
  ofLipschitzFDeriv hα f h.choose_spec.choose_spec.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    fun x hx ↦ ((hf.differentiableOn (by norm_num)).differentiableAt
      (hW_open.mem_nhds (hUW (subset_closure (interior_subset hx))))).hasFDerivAt

@[simp] theorem ofContDiffOnTwo_apply [ProperSpace E] {α : ℝ≥0} {U W : Set E}
    (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hα : (α : ℝ) ≤ 1)
    (hW_open : IsOpen W) (hUW : closure U ⊆ W) {f : E → F} (hf : ContDiffOn ℝ 2 f W)
    (z : closure U) :
    ofContDiffOnTwo (α := α) hU_bdd hα hW_open hUW hf z = f z.val := by
  rw [ofContDiffOnTwo]
  exact ofLipschitzFDeriv_apply hU hα f _ _ _ _ _ z

@[simp] theorem gradHolder_ofContDiffOnTwo_apply [ProperSpace E] {α : ℝ≥0} {U W : Set E}
    (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hα : (α : ℝ) ≤ 1)
    (hW_open : IsOpen W) (hUW : closure U ⊆ W) {f : E → F} (hf : ContDiffOn ℝ 2 f W)
    (z : closure U) :
    (ofContDiffOnTwo (α := α) hU_bdd hα hW_open hUW hf).gradHolder z = fderiv ℝ f z.val := by
  rw [ofContDiffOnTwo]
  exact gradHolder_ofLipschitzFDeriv_apply hU hα f _ _ _ _ _ z

/-- Constructor on a convex open neighborhood `W ⊇ closure U` with explicit `C^2` bounds
`(M₀, M₁, M₂)` (valid without `ProperSpace E`) and explicit linear norm estimate. -/
def ofContDiffOnTwoConvex {α : ℝ≥0} {U W : Set E} (hα : (α : ℝ) ≤ 1)
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hUW : closure U ⊆ W)
    {M₀ M₁ M₂ : ℝ≥0} {f : E → F} (hf : ContDiffOn ℝ 2 f W)
    (hM₀ : ∀ x ∈ W, ‖f x‖ ≤ M₀)
    (hM₁ : ∀ x ∈ W, ‖fderiv ℝ f x‖ ≤ M₁)
    (hM₂ : ∀ x ∈ W, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) :
    ClosureC1Holder α U F :=
  have hC1 : ContDiffOn ℝ 1 (fderiv ℝ f) W := hf.fderiv_of_isOpen hW_open (by norm_num)
  have hLip₀ : LipschitzOnWith M₁ f (closure U) := by
    have hd : ∀ x ∈ W, DifferentiableAt ℝ f x := fun x hx ↦
      (hf.differentiableOn (by norm_num)).differentiableAt (hW_open.mem_nhds hx)
    have hb : ∀ x ∈ W, ‖fderiv ℝ f x‖₊ ≤ M₁ := fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hM₁ x hx
    exact (convex_lipschitzOnWith_of_nnnorm_fderiv_le hW_conv hd hb).mono hUW
  have hLip₁ : LipschitzOnWith M₂ (fderiv ℝ f) (closure U) := by
    have hd : ∀ x ∈ W, DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx ↦
      (hC1.differentiableOn one_ne_zero).differentiableAt (hW_open.mem_nhds hx)
    have hb : ∀ x ∈ W, ‖fderiv ℝ (fderiv ℝ f) x‖₊ ≤ M₂ := fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ f),
        norm_iteratedFDeriv_fderiv]
      exact hM₂ x hx
    exact (convex_lipschitzOnWith_of_nnnorm_fderiv_le hW_conv hd hb).mono hUW
  ofLipschitzFDeriv hα f (fun x hx ↦ hM₀ x (hUW hx)) (fun x hx ↦ hM₁ x (hUW hx))
    hLip₀ hLip₁ fun x hx ↦ ((hf.differentiableOn (by norm_num)).differentiableAt
      (hW_open.mem_nhds (hUW (subset_closure (interior_subset hx))))).hasFDerivAt

theorem norm_ofContDiffOnTwoConvex_le {α : ℝ≥0} {U W : Set E} (hα : (α : ℝ) ≤ 1)
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hUW : closure U ⊆ W)
    {M₀ M₁ M₂ : ℝ≥0} {f : E → F} (hf : ContDiffOn ℝ 2 f W)
    (hM₀ : ∀ x ∈ W, ‖f x‖ ≤ M₀)
    (hM₁ : ∀ x ∈ W, ‖fderiv ℝ f x‖ ≤ M₁)
    (hM₂ : ∀ x ∈ W, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) :
    ‖ofContDiffOnTwoConvex (α := α) hα hW_open hW_conv hUW hf hM₀ hM₁ hM₂‖ ≤
      3 * ((M₀ : ℝ) + 2 * M₁ + M₂) := by
  have hC1 : ContDiffOn ℝ 1 (fderiv ℝ f) W := hf.fderiv_of_isOpen hW_open (by norm_num)
  have hLip₀ : LipschitzOnWith M₁ f (closure U) :=
    (convex_lipschitzOnWith_of_nnnorm_fderiv_le hW_conv
      (fun x hx ↦ (hf.differentiableOn (by norm_num)).differentiableAt (hW_open.mem_nhds hx))
      (fun x hx ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hM₁ x hx)).mono hUW
  have hLip₁ : LipschitzOnWith M₂ (fderiv ℝ f) (closure U) :=
    (convex_lipschitzOnWith_of_nnnorm_fderiv_le hW_conv
      (fun x hx ↦ (hC1.differentiableOn one_ne_zero).differentiableAt (hW_open.mem_nhds hx))
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ f),
          norm_iteratedFDeriv_fderiv]
        exact hM₂ x hx)).mono hUW
  have h := norm_ofLipschitzFDeriv_le (α := α) (U := U) hα f
    (fun x hx ↦ hM₀ x (hUW hx)) (fun x hx ↦ hM₁ x (hUW hx)) hLip₀ hLip₁
    fun x hx ↦ ((hf.differentiableOn (by norm_num)).differentiableAt
      (hW_open.mem_nhds (hUW (subset_closure (interior_subset hx))))).hasFDerivAt
  refine h.trans_eq ?_
  ring

@[simp] theorem ofContDiffOnTwoConvex_apply {α : ℝ≥0} {U W : Set E} (hU : IsOpen U)
    (hα : (α : ℝ) ≤ 1) (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hUW : closure U ⊆ W)
    {M₀ M₁ M₂ : ℝ≥0} {f : E → F} (hf : ContDiffOn ℝ 2 f W)
    (hM₀ : ∀ x ∈ W, ‖f x‖ ≤ M₀) (hM₁ : ∀ x ∈ W, ‖fderiv ℝ f x‖ ≤ M₁)
    (hM₂ : ∀ x ∈ W, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) (z : closure U) :
    ofContDiffOnTwoConvex (α := α) hα hW_open hW_conv hUW hf hM₀ hM₁ hM₂ z = f z.val := by
  rw [ofContDiffOnTwoConvex]
  exact ofLipschitzFDeriv_apply hU hα f _ _ _ _ _ z

@[simp] theorem gradHolder_ofContDiffOnTwoConvex_apply {α : ℝ≥0} {U W : Set E} (hU : IsOpen U)
    (hα : (α : ℝ) ≤ 1) (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hUW : closure U ⊆ W)
    {M₀ M₁ M₂ : ℝ≥0} {f : E → F} (hf : ContDiffOn ℝ 2 f W)
    (hM₀ : ∀ x ∈ W, ‖f x‖ ≤ M₀) (hM₁ : ∀ x ∈ W, ‖fderiv ℝ f x‖ ≤ M₁)
    (hM₂ : ∀ x ∈ W, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) (z : closure U) :
    (ofContDiffOnTwoConvex (α := α) hα hW_open hW_conv hUW hf hM₀ hM₁ hM₂).gradHolder z =
      fderiv ℝ f z.val := by
  rw [ofContDiffOnTwoConvex]
  exact gradHolder_ofLipschitzFDeriv_apply hU hα f _ _ _ _ _ z

end Constructors

end ClosureC1Holder

section DilationPullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Pullback `t ↦ h (ε • t)` into `ClosureC1Holder α V F` when `V` is bounded and open,
`(α : ℝ) ≤ 1`, `Ωo` is open, `h` is real analytic on `Ωo`, and `ε • t ∈ Ωo` for all
`t ∈ closure V`; otherwise `0`. -/
def dilationPullback (α : ℝ≥0) (V Ωo : Set E) (h : E → F) (ε : ℝ) : ClosureC1Holder α V F := by
  classical
  exact if hc : IsOpen V ∧ Bornology.IsBounded V ∧ (α : ℝ) ≤ 1 ∧ IsOpen Ωo ∧
      AnalyticOnNhd ℝ h Ωo ∧ ∀ t ∈ closure V, ε • t ∈ Ωo then
    let L : E →L[ℝ] E := ε • ContinuousLinearMap.id ℝ E
    have hpre : IsOpen (L ⁻¹' Ωo) := hc.2.2.2.1.preimage L.continuous
    have hsub : closure V ⊆ L ⁻¹' Ωo := fun t ht ↦ hc.2.2.2.2.2 t ht
    have hcont : ContDiffOn ℝ 2 (fun t ↦ h (ε • t)) (L ⁻¹' Ωo) :=
      (hc.2.2.2.2.1.comp (L.analyticOnNhd _) fun _ ht ↦ ht).contDiffOn_of_completeSpace
    ClosureC1Holder.ofContDiffOnTwo hc.2.1 hc.2.2.1 hpre hsub hcont
  else 0

@[simp] theorem dilationPullback_apply {α : ℝ≥0} {V Ωo : Set E} {h : E → F} {ε : ℝ}
    (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hα : (α : ℝ) ≤ 1)
    (hΩ : IsOpen Ωo) (hh : AnalyticOnNhd ℝ h Ωo) (hsub : ∀ t ∈ closure V, ε • t ∈ Ωo)
    (z : closure V) :
    dilationPullback α V Ωo h ε z = h (ε • z.val) := by
  have hc : IsOpen V ∧ Bornology.IsBounded V ∧ (α : ℝ) ≤ 1 ∧ IsOpen Ωo ∧
      AnalyticOnNhd ℝ h Ωo ∧ ∀ t ∈ closure V, ε • t ∈ Ωo :=
    ⟨hV, hV_bdd, hα, hΩ, hh, hsub⟩
  rw [dilationPullback, dite_eq_left_of_eq_true (eq_true hc)]
  exact ClosureC1Holder.ofContDiffOnTwo_apply hV hV_bdd hα _ _ _ z

@[simp] theorem gradHolder_dilationPullback_apply {α : ℝ≥0} {V Ωo : Set E} {h : E → F} {ε : ℝ}
    (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hα : (α : ℝ) ≤ 1)
    (hΩ : IsOpen Ωo) (hh : AnalyticOnNhd ℝ h Ωo) (hsub : ∀ t ∈ closure V, ε • t ∈ Ωo)
    (z : closure V) :
    (dilationPullback α V Ωo h ε).gradHolder z =
      ε • fderiv ℝ h (ε • z.val) := by
  have hc : IsOpen V ∧ Bornology.IsBounded V ∧ (α : ℝ) ≤ 1 ∧ IsOpen Ωo ∧
      AnalyticOnNhd ℝ h Ωo ∧ ∀ t ∈ closure V, ε • t ∈ Ωo :=
    ⟨hV, hV_bdd, hα, hΩ, hh, hsub⟩
  rw [dilationPullback, dite_eq_left_of_eq_true (eq_true hc)]
  refine (ClosureC1Holder.gradHolder_ofContDiffOnTwo_apply hV hV_bdd hα
    (hΩ.preimage (ε • ContinuousLinearMap.id ℝ E).continuous) hsub
    ((hh.comp ((ε • ContinuousLinearMap.id ℝ E).analyticOnNhd _)
      fun _ ht ↦ ht).contDiffOn_of_completeSpace) z).trans ?_
  have hd : DifferentiableAt ℝ h (ε • z.val) := (hh _ (hsub z.val z.property)).differentiableAt
  have hL : HasFDerivAt (⇑(ε • ContinuousLinearMap.id ℝ E))
      (ε • ContinuousLinearMap.id ℝ E) z.val :=
    (ε • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have hd_comp : HasFDerivAt (h ∘ ⇑(ε • ContinuousLinearMap.id ℝ E))
      ((fderiv ℝ h (ε • z.val)).comp (ε • ContinuousLinearMap.id ℝ E)) z.val :=
    hd.hasFDerivAt.comp z.val hL
  refine hd_comp.fderiv.trans ?_
  ext v
  simp

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private lemma analyticAt_smul_eval {Ωo : Set E} {h : E → F} (hh : AnalyticOnNhd ℝ h Ωo)
    {ε₀ : ℝ} {t₀ : E} (ht₀ : ε₀ • t₀ ∈ Ωo) :
    AnalyticAt ℝ (fun p : ℝ × E ↦ h (p.1 • p.2)) (ε₀, t₀) :=
  (hh (ε₀ • t₀) ht₀).comp (f := fun p : ℝ × E ↦ p.1 • p.2)
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).analyticAt_bilinear (ε₀, t₀))

omit [FiniteDimensional ℝ E] in
private lemma exists_cauchy_bound_around_point {g : ℝ × E → F} {ε₀ : ℝ} {t₀ : E}
    (hg : AnalyticAt ℝ g (ε₀, t₀)) :
    ∃ (δ R C : ℝ), 0 < δ ∧ 0 < R ∧ 0 ≤ C ∧
      (∀ t ∈ ball t₀ δ, AnalyticAt ℝ g (ε₀, t)) ∧
      (∀ t ∈ ball t₀ δ, ∀ m : ℕ, ∀ k ≤ 2,
        ((m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (m + k) g (ε₀, t)‖ ≤ C * R ^ m)) ∧
      (∀ t ∈ ball t₀ δ, ∀ ε : ℝ, |ε - ε₀| < R⁻¹ →
        HasSum (fun m : ℕ ↦ (ε - ε₀) ^ m •
          ((m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m g (ε₀, t) (fun _ ↦ (1, 0)))) (g (ε, t))) := by
  classical
  obtain ⟨q, r₀, hq⟩ := hg
  have h0_lt : (0 : ℝ≥0∞) < min r₀ q.radius := lt_min hq.r_pos (hq.r_pos.trans_le hq.r_le)
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp h0_lt
  rw [zero_add] at hr₁_lt
  let δn : ℝ≥0 := r₁ / 4
  let rn : ℝ≥0 := min (r₁ / 2) 1
  have hδ_pos : 0 < δn := div_pos hr₁_pos (by norm_num)
  have hrn_pos : 0 < rn := lt_min (div_pos hr₁_pos (by norm_num)) one_pos
  have hrn_le_one : (rn : ℝ) ≤ 1 := NNReal.coe_le_one.mpr (min_le_right _ _)
  have hsum_lt : (δn + rn : ℝ≥0∞) < min r₀ q.radius := by
    have hle : δn + rn < r₁ := by
      rw [← NNReal.coe_lt_coe]
      have hrn_le : (rn : ℝ) ≤ (r₁ : ℝ) / 2 := by exact_mod_cast min_le_left (r₁ / 2) 1
      have hr₁_real : (0 : ℝ) < (r₁ : ℝ) := hr₁_pos
      calc
        ((δn + rn : ℝ≥0) : ℝ) = (r₁ : ℝ) / 4 + (rn : ℝ) := by push_cast; rfl
        _ ≤ (r₁ : ℝ) / 4 + (r₁ : ℝ) / 2 := by gcongr
        _ < (r₁ : ℝ) := by linarith
    exact (ENNReal.coe_lt_coe.mpr hle).trans hr₁_lt
  have hsum_rad : (δn + rn : ℝ≥0∞) < q.radius := hsum_lt.trans_le (min_le_right _ _)
  have hsum_r0 : (δn + rn : ℝ≥0∞) < r₀ := hsum_lt.trans_le (min_le_left _ _)
  have hsummable := q.changeOriginSeries_summable_aux₁ hsum_rad
  let C₀ : ℝ≥0 := ∑' s : Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
    ‖q (s.1 + s.2.1)‖₊ * δn ^ s.2.1 * rn ^ s.1
  have hchange : ∀ (t : E) (ht : t ∈ ball t₀ δn),
      HasFPowerSeriesOnBall g (q.changeOrigin ((0 : ℝ), t - t₀)) (ε₀, t) rn := by
    intro t ht
    have hy_norm : ‖((0 : ℝ), t - t₀)‖₊ < δn := by
      have hdist : dist t t₀ < δn := mem_ball.mp ht
      rw [Prod.nnNorm_mk, nnNorm_zero, zero_max, ← NNReal.coe_lt_coe, coe_nnNorm,
        ← dist_eq_norm]
      exact hdist
    have hy_r0 : (‖((0 : ℝ), t - t₀)‖₊ : ℝ≥0∞) < r₀ :=
      (ENNReal.coe_lt_coe.mpr (hy_norm.trans (lt_add_of_pos_right _ hrn_pos))).trans hsum_r0
    have hball_eq : ((ε₀, t₀) + ((0 : ℝ), t - t₀)) = (ε₀, t) := by ext <;> simp
    have hch := hq.changeOrigin hy_r0
    rw [hball_eq] at hch
    have hle_rad : (rn : ℝ≥0∞) ≤ r₀ - ‖((0 : ℝ), t - t₀)‖₊ := by
      refine ENNReal.le_sub_of_add_le_left ENNReal.coe_ne_top ?_
      exact (add_le_add (ENNReal.coe_le_coe.mpr hy_norm.le) le_rfl).trans hsum_r0.le
    exact hch.mono (ENNReal.coe_pos.mpr hrn_pos) hle_rad
  have hchange_bound : ∀ (t : E) (ht : t ∈ ball t₀ δn) (n : ℕ),
      ‖q.changeOrigin ((0 : ℝ), t - t₀) n‖ ≤ (C₀ : ℝ) / (rn : ℝ) ^ n := by
    intro t ht n
    have hy_norm : ‖((0 : ℝ), t - t₀)‖₊ < δn := by
      have hdist : dist t t₀ < δn := mem_ball.mp ht
      rw [Prod.nnNorm_mk, nnNorm_zero, zero_max, ← NNReal.coe_lt_coe, coe_nnNorm,
        ← dist_eq_norm]
      exact hdist
    have hδ_rad : (δn : ℝ≥0∞) < q.radius :=
      (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ hrn_pos)).trans hsum_rad
    have hy_rad : (‖((0 : ℝ), t - t₀)‖₊ : ℝ≥0∞) < q.radius :=
      (ENNReal.coe_lt_coe.mpr hy_norm).trans hδ_rad
    have hs1 := q.changeOriginSeries_summable_aux₂ hδ_rad n
    have hs_y := q.changeOriginSeries_summable_aux₂ hy_rad n
    have hle1 : ‖q.changeOrigin ((0 : ℝ), t - t₀) n‖₊ ≤
        ∑' s : Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l },
          ‖q (n + s.1)‖₊ * δn ^ s.1 := by
      refine (q.nnNorm_changeOrigin_le n hy_rad).trans ?_
      refine hs_y.tsum_le_tsum (fun s ↦ ?_) hs1
      gcongr
    have hmul_pow :
        (∑' s : Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l },
          ‖q (n + s.1)‖₊ * δn ^ s.1) * rn ^ n ≤ C₀ := by
      have hs_outer : Summable (fun k : ℕ ↦
          ∑' s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
            ‖q (k + s.1)‖₊ * δn ^ s.1 * rn ^ k) :=
        (NNReal.summable_sigma.mp hsummable).2
      have h_eq : (∑' s : Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l },
          ‖q (n + s.1)‖₊ * δn ^ s.1) * rn ^ n =
          ∑' s : Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l },
            ‖q (n + s.1)‖₊ * δn ^ s.1 * rn ^ n :=
        (hs1.tsum_mul_right (rn ^ n)).symm
      rw [h_eq]
      refine (hs_outer.le_tsum' n).trans_eq ?_
      exact (hsummable.tsum_sigma' fun k ↦ (NNReal.summable_sigma.mp hsummable).1 k).symm
    have hnn : ‖q.changeOrigin ((0 : ℝ), t - t₀) n‖₊ * rn ^ n ≤ C₀ :=
      (mul_le_mul_of_nonneg_right hle1 (pow_nonneg hrn_pos.le n)).trans hmul_pow
    rw [le_div_iff₀ (pow_pos (NNReal.coe_pos.mpr hrn_pos) n)]
    exact_mod_cast hnn
  refine ⟨δn, 2 / (rn : ℝ), 5 * (C₀ : ℝ) / (rn : ℝ) ^ 2, hδ_pos, by positivity, by positivity,
    fun t ht ↦ (hchange t ht).analyticAt, ?_, ?_⟩
  · intro t ht m k hk
    have hnorm_it : ‖iteratedFDeriv ℝ (m + k) g (ε₀, t)‖ ≤
        ((m + k).factorial : ℝ) * ‖q.changeOrigin ((0 : ℝ), t - t₀) (m + k)‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      rw [(hchange t ht).iteratedFDeriv_eq_sum_of_completeSpace v]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ σ : Equiv.Perm (Fin (m + k)),
          ‖q.changeOrigin ((0 : ℝ), t - t₀) (m + k) (fun i ↦ v (σ i))‖ ≤
            ‖q.changeOrigin ((0 : ℝ), t - t₀) (m + k)‖ * ∏ i, ‖v i‖ := fun σ ↦ by
        refine ((q.changeOrigin ((0 : ℝ), t - t₀) (m + k)).le_opNorm _).trans_eq ?_
        congr 1
        exact Equiv.prod_comp σ (fun i ↦ ‖v i‖)
      calc
        ∑ σ : Equiv.Perm (Fin (m + k)),
            ‖q.changeOrigin ((0 : ℝ), t - t₀) (m + k) (fun i ↦ v (σ i))‖
          ≤ ∑ _σ : Equiv.Perm (Fin (m + k)),
              ‖q.changeOrigin ((0 : ℝ), t - t₀) (m + k)‖ * ∏ i, ‖v i‖ :=
            Finset.sum_le_sum fun σ _ ↦ hterm σ
        _ = ((m + k).factorial : ℝ) * ‖q.changeOrigin ((0 : ℝ), t - t₀) (m + k)‖ *
              ∏ i, ‖v i‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_assoc]
    have hfac : ((m + k).factorial : ℝ) / (m.factorial : ℝ) ≤ 5 * (2 : ℝ) ^ m := by
      have hdesc : (m + k).factorial / m.factorial ≤ (m + 2) * (m + 2) := by
        interval_cases k
        · rw [add_zero, Nat.div_self (Nat.factorial_pos m)]
          nlinarith
        · rw [Nat.factorial_succ, mul_comm m.succ, Nat.mul_div_cancel_left _ (Nat.factorial_pos m)]
          nlinarith
        · rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ,
            mul_comm (m + 1), ← mul_assoc, mul_comm (m + 1 + 1), mul_assoc m.factorial,
            Nat.mul_div_cancel_left _ (Nat.factorial_pos m)]
          nlinarith
      have hpow2 : ∀ n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 2) ≤ 5 * (2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih =>
          cases n with
          | zero => norm_num
          | succ k =>
            have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by norm_cast; omega
            have h3 : ((k + 1 + 1 : ℕ) + 2 : ℝ) * ((k + 1 + 1 : ℕ) + 2) ≤
                2 * (((k + 1 : ℕ) + 2 : ℝ) * ((k + 1 : ℕ) + 2)) := by
              push_cast; nlinarith
            calc
              ((k + 1 + 1 : ℕ) + 2 : ℝ) * ((k + 1 + 1 : ℕ) + 2)
                ≤ 2 * (((k + 1 : ℕ) + 2 : ℝ) * ((k + 1 : ℕ) + 2)) := h3
              _ ≤ 2 * (5 * (2 : ℝ) ^ (k + 1)) := by gcongr
              _ = 5 * (2 : ℝ) ^ (k + 1 + 1) := by ring
      have hcast : ((m + k).factorial : ℝ) / (m.factorial : ℝ) =
          (((m + k).factorial / m.factorial : ℕ) : ℝ) := by
        have hdvd : m.factorial ∣ (m + k).factorial :=
          Nat.factorial_dvd_factorial (Nat.le_add_right m k)
        exact (Nat.cast_div hdvd (by positivity)).symm
      rw [hcast]
      refine (Nat.cast_le.mpr hdesc).trans ?_
      push_cast
      exact hpow2 m
    have hrk : (rn : ℝ) ^ 2 ≤ (rn : ℝ) ^ k :=
      pow_le_pow_of_le_one (NNReal.coe_nonneg _) hrn_le_one hk
    have hrn_pos' : (0 : ℝ) < (rn : ℝ) := NNReal.coe_pos.mpr hrn_pos
    calc
      (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (m + k) g (ε₀, t)‖
        ≤ (m.factorial : ℝ)⁻¹ *
            (((m + k).factorial : ℝ) * ‖q.changeOrigin ((0 : ℝ), t - t₀) (m + k)‖) := by
          gcongr
      _ ≤ (m.factorial : ℝ)⁻¹ *
            (((m + k).factorial : ℝ) * ((C₀ : ℝ) / (rn : ℝ) ^ (m + k))) := by
          gcongr
          exact hchange_bound t ht (m + k)
      _ = (((m + k).factorial : ℝ) / (m.factorial : ℝ)) *
            ((C₀ : ℝ) / ((rn : ℝ) ^ k * (rn : ℝ) ^ m)) := by
          rw [pow_add, mul_comm ((rn : ℝ) ^ m)]
          ring
      _ ≤ (5 * (2 : ℝ) ^ m) * ((C₀ : ℝ) / ((rn : ℝ) ^ 2 * (rn : ℝ) ^ m)) := by
          gcongr
      _ = (5 * (C₀ : ℝ) / (rn : ℝ) ^ 2) * (2 / (rn : ℝ)) ^ m := by
          rw [div_pow]
          ring
  · intro t ht ε hε
    have hy_eball : (((ε - ε₀ : ℝ), (0 : E)) : ℝ × E) ∈ Metric.eball (0 : ℝ × E) (rn : ℝ≥0∞) := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
        ← NNReal.coe_lt_coe, coe_nnNorm, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        Real.norm_eq_abs]
      refine hε.trans_le ?_
      rw [inv_div]
      exact div_le_self (NNReal.coe_nonneg rn) (by norm_num)
    have hsum := (hchange t ht).hasSum_iteratedFDeriv hy_eball
    have hadd : (ε₀, t) + ((ε - ε₀ : ℝ), (0 : E)) = (ε, t) := by ext <;> simp
    rw [hadd] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    have hvec : (fun _ : Fin m ↦ ((ε - ε₀ : ℝ), (0 : E))) =
        fun _ : Fin m ↦ (ε - ε₀) • ((1 : ℝ), (0 : E)) := by
      ext _ <;> simp
    rw [hvec, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin,
      smul_comm]

private def sliceCoeff (g : ℝ × E → F) (ε₀ : ℝ) (m : ℕ) (t : E) : F :=
  (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m g (ε₀, t) (fun _ ↦ ((1 : ℝ), (0 : E)))

omit [FiniteDimensional ℝ E] in
private lemma norm_sliceCoeff_deriv_bounds {g : ℝ × E → F} {ε₀ : ℝ} {W₀ : Set E}
    (hW₀ : IsOpen W₀) (hg : ∀ t ∈ W₀, AnalyticAt ℝ g (ε₀, t)) (m : ℕ) :
    ContDiffOn ℝ 2 (sliceCoeff g ε₀ m) W₀ ∧
    (∀ t ∈ W₀, ‖sliceCoeff g ε₀ m t‖ ≤
      (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ m g (ε₀, t)‖) ∧
    (∀ t ∈ W₀, ‖fderiv ℝ (sliceCoeff g ε₀ m) t‖ ≤
      (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (m + 1) g (ε₀, t)‖) ∧
    (∀ t ∈ W₀, ‖fderiv ℝ (fderiv ℝ (sliceCoeff g ε₀ m)) t‖ ≤
      (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (m + 2) g (ε₀, t)‖) := by
  let e₁ : ℝ × E := ((1 : ℝ), (0 : E))
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, Prod.norm_def]
  let L_eval : ((ℝ × E) [×m]→L[ℝ] F) →L[ℝ] F :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ (m.factorial : ℝ)⁻¹ • T (fun _ ↦ e₁)
        map_add' := fun T₁ T₂ ↦ by simp [smul_add]
        map_smul' := fun r T ↦ by
          change (m.factorial : ℝ)⁻¹ • (r • T) (fun _ ↦ e₁) =
            r • ((m.factorial : ℝ)⁻¹ • T (fun _ ↦ e₁))
          rw [smul_apply]
          exact smul_comm _ _ _ }
      (m.factorial : ℝ)⁻¹ fun T ↦ by
        change ‖(m.factorial : ℝ)⁻¹ • T (fun _ ↦ e₁)‖ ≤ (m.factorial : ℝ)⁻¹ * ‖T‖
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (T.le_opNorm _).trans_eq (by simp [he₁])
  have hLeval_norm : ‖L_eval‖ ≤ (m.factorial : ℝ)⁻¹ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  let γ : E → ℝ × E := fun t ↦ (ε₀, t)
  have hγ_cd : ContDiff ℝ ∞ γ := contDiff_const.prodMk contDiff_id
  have hγ_deriv : ∀ t : E, HasFDerivAt γ (ContinuousLinearMap.inr ℝ ℝ E) t := fun t ↦
    (hasFDerivAt_const ε₀ t).prodMk (hasFDerivAt_id t)
  have hit_cd : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m g ∘ γ) W₀ := fun t ht ↦ by
    have hg_cd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m g) (ε₀, t) :=
      ((hg t ht).contDiffAt (n := ⊤)).iteratedFDeriv_right (m := ∞) le_top
    exact (hg_cd.comp t (hγ_cd.contDiffAt)).contDiffWithinAt
  have hslice_eq : sliceCoeff g ε₀ m = fun t ↦ L_eval (iteratedFDeriv ℝ m g (γ t)) := rfl
  have hcd2 : ContDiffOn ℝ 2 (sliceCoeff g ε₀ m) W₀ :=
    (L_eval.contDiff.comp_contDiffOn hit_cd).of_le (by simp)
  let inrCLM : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have hinr_norm : ‖inrCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp [inrCLM, Prod.norm_def]
  let L_post : ((ℝ × E) →L[ℝ] ((ℝ × E) [×m]→L[ℝ] F)) →L[ℝ] (E →L[ℝ] F) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ L_eval.comp (T.comp inrCLM)
        map_add' := fun T₁ T₂ ↦ by ext v; simp
        map_smul' := fun r T ↦ by ext v; simp }
      (m.factorial : ℝ)⁻¹ fun T ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg T))
          fun v ↦ ?_
        calc
          ‖L_eval (T (inrCLM v))‖ ≤ ‖L_eval‖ * ‖T (inrCLM v)‖ := L_eval.le_opNorm _
          _ ≤ (m.factorial : ℝ)⁻¹ * (‖T‖ * ‖inrCLM v‖) :=
              mul_le_mul hLeval_norm (T.le_opNorm _) (norm_nonneg _) (by positivity)
          _ ≤ (m.factorial : ℝ)⁻¹ * (‖T‖ * (1 * ‖v‖)) := by
              gcongr; exact inrCLM.le_opNorm v |>.trans (mul_le_mul_of_nonneg_right hinr_norm
                (norm_nonneg v))
          _ = (m.factorial : ℝ)⁻¹ * ‖T‖ * ‖v‖ := by ring
  have hLpost_norm : ‖L_post‖ ≤ (m.factorial : ℝ)⁻¹ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hfd_eq : ∀ t ∈ W₀,
      fderiv ℝ (sliceCoeff g ε₀ m) t = L_post (fderiv ℝ (iteratedFDeriv ℝ m g) (ε₀, t)) := by
    intro t ht
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) (ε₀, t) :=
      (((hg t ht).contDiffAt (n := ⊤)).iteratedFDeriv_right (m := ∞) le_top).differentiableAt
        (by simp)
    have hd_comp : HasFDerivAt (fun y ↦ L_eval (iteratedFDeriv ℝ m g (γ y)))
        (L_eval.comp ((fderiv ℝ (iteratedFDeriv ℝ m g) (ε₀, t)).comp inrCLM)) t :=
      (L_eval.hasFDerivAt.comp t (hdiff_it.hasFDerivAt.comp t (hγ_deriv t)))
    exact hd_comp.fderiv
  refine ⟨hcd2, fun t _ ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact L_eval.le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hLeval_norm (norm_nonneg _))
  · rw [hfd_eq t ht]
    have h1 : ‖fderiv ℝ (iteratedFDeriv ℝ m g) (ε₀, t)‖ =
        ‖iteratedFDeriv ℝ (m + 1) g (ε₀, t)‖ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), TauCeti.norm_iteratedFDeriv_iteratedFDeriv, add_comm]
    calc
      ‖L_post (fderiv ℝ (iteratedFDeriv ℝ m g) (ε₀, t))‖
        ≤ ‖L_post‖ * ‖fderiv ℝ (iteratedFDeriv ℝ m g) (ε₀, t)‖ := L_post.le_opNorm _
      _ ≤ (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (m + 1) g (ε₀, t)‖ := by
          rw [h1]; exact mul_le_mul_of_nonneg_right hLpost_norm (norm_nonneg _)
  · have hev : fderiv ℝ (sliceCoeff g ε₀ m) =ᶠ[𝓝 t]
        fun y ↦ L_post (fderiv ℝ (iteratedFDeriv ℝ m g) (γ y)) := by
      filter_upwards [hW₀.mem_nhds ht] with y hy
      exact hfd_eq y hy
    have hg_cd : ContDiffAt ℝ ∞ (fderiv ℝ (iteratedFDeriv ℝ m g)) (ε₀, t) := by
      have hcd_it : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m g) (ε₀, t) :=
        ((hg t ht).contDiffAt (n := ⊤)).iteratedFDeriv_right (m := ∞) le_top
      exact hcd_it.fderiv_right (by simp)
    have hdiff_it2 : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ m g)) (ε₀, t) :=
      hg_cd.differentiableAt (by simp)
    have hd2 : HasFDerivAt (fun y ↦ L_post (fderiv ℝ (iteratedFDeriv ℝ m g) (γ y)))
        (L_post.comp ((fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m g)) (ε₀, t)).comp inrCLM)) t :=
      L_post.hasFDerivAt.comp t (hdiff_it2.hasFDerivAt.comp t (hγ_deriv t))
    rw [hev.fderiv_eq, hd2.fderiv]
    have h2 : ‖fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m g)) (ε₀, t)‖ =
        ‖iteratedFDeriv ℝ (m + 2) g (ε₀, t)‖ := by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (iteratedFDeriv ℝ m g)
          (ε₀, t),
        LinearIsometryEquiv.norm_map, TauCeti.norm_iteratedFDeriv_iteratedFDeriv, add_comm]
    calc
      ‖L_post.comp ((fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m g)) (ε₀, t)).comp inrCLM)‖
        ≤ ‖L_post‖ * ‖(fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m g)) (ε₀, t)).comp inrCLM‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (m.factorial : ℝ)⁻¹ *
            (‖fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m g)) (ε₀, t)‖ * ‖inrCLM‖) :=
          mul_le_mul hLpost_norm (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            (by positivity)
      _ ≤ (m.factorial : ℝ)⁻¹ * (‖iteratedFDeriv ℝ (m + 2) g (ε₀, t)‖ * 1) := by
          rw [h2]; gcongr
      _ = (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (m + 2) g (ε₀, t)‖ := by rw [mul_one]

private lemma exists_radius_smul_mem {Ωo : Set E} {V : Set E}
    (hV_bdd : Bornology.IsBounded V) (hΩ : IsOpen Ωo) {ε₀ : ℝ}
    (hsub : ∀ t ∈ closure V, ε₀ • t ∈ Ωo) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ε : ℝ, |ε - ε₀| < r₁ → ∀ t ∈ closure V, ε • t ∈ Ωo := by
  by_cases hne : (closure V).Nonempty
  · have hK : IsCompact (closure V) := hV_bdd.isCompact_closure
    have hopen : IsOpen {p : ℝ × E | p.1 • p.2 ∈ Ωo} := hΩ.preimage continuous_smul
    have hsub_prod : {ε₀} ×ˢ closure V ⊆ {p : ℝ × E | p.1 • p.2 ∈ Ωo} := by
      rintro ⟨ε, t⟩ ⟨hε, ht⟩
      dsimp only at hε ht ⊢
      rw [mem_singleton_iff.mp hε]
      exact hsub t ht
    obtain ⟨U₁, U₂, hU₁, hU₂, hεU₁, hVU₂, hprod⟩ :=
      generalized_tube_lemma isCompact_singleton hK hopen hsub_prod
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hU₁ ε₀ (hεU₁ rfl)
    refine ⟨r₁, hr₁, fun ε hε t ht ↦ ?_⟩
    exact hprod (mk_mem_prod (hball (by simpa [Real.dist_eq] using hε)) (hVU₂ ht))
  · exact ⟨1, one_pos, fun _ _ t ht ↦ (hne ⟨t, ht⟩).elim⟩

/-- Real analyticity of the dilation pullback `ε ↦ (t ↦ h (ε • t))` into `ClosureC1Holder α V F`
at any parameter `ε₀` satisfying `∀ t ∈ closure V, ε₀ • t ∈ Ωo`. -/
theorem analyticAt_dilationPullback {α : ℝ≥0} {V Ωo : Set E} {h : E → F} {ε₀ : ℝ}
    (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hα : (α : ℝ) ≤ 1)
    (hΩ : IsOpen Ωo) (hh : AnalyticOnNhd ℝ h Ωo) (hsub : ∀ t ∈ closure V, ε₀ • t ∈ Ωo) :
    AnalyticAt ℝ (dilationPullback α V Ωo h) ε₀ := by
  by_cases hne : (closure V).Nonempty
  · obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_radius_smul_mem hV_bdd hΩ hsub
    let g : ℝ × E → F := fun p ↦ h (p.1 • p.2)
    have hpt : ∀ t : closure V, ∃ (δ R C : ℝ), 0 < δ ∧ 0 < R ∧ 0 ≤ C ∧
        (∀ y ∈ ball t.val δ, AnalyticAt ℝ g (ε₀, y)) ∧
        (∀ y ∈ ball t.val δ, ∀ m : ℕ, ∀ k ≤ 2,
          ((m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (m + k) g (ε₀, y)‖ ≤ C * R ^ m)) ∧
        (∀ y ∈ ball t.val δ, ∀ ε : ℝ, |ε - ε₀| < R⁻¹ →
          HasSum (fun m : ℕ ↦ (ε - ε₀) ^ m • sliceCoeff g ε₀ m y) (g (ε, y))) := fun t ↦
      exists_cauchy_bound_around_point (analyticAt_smul_eval hh (hsub t.val t.property))
    choose δ R C hδ_pos hR_pos hC_nn hg_an hg_bd hg_sum using hpt
    obtain ⟨tfin, hcov⟩ := hV_bdd.isCompact_closure.elim_finite_subcover
      (fun t : closure V ↦ ball t.val (δ t)) (fun _ ↦ isOpen_ball)
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_pos _)⟩
    have htfin_ne : tfin.Nonempty := by
      by_contra hne_t
      rw [Finset.not_nonempty_iff_eq_empty.mp hne_t] at hcov
      obtain ⟨x, hx⟩ := hne
      simpa using hcov hx
    let R₀ : ℝ := tfin.sup' htfin_ne R
    let C₀ : ℝ := tfin.sup' htfin_ne C
    have hR₀_pos : 0 < R₀ := by
      obtain ⟨t, ht⟩ := htfin_ne
      exact (hR_pos t).trans_le (Finset.le_sup' R ht)
    have hC₀_nn : 0 ≤ C₀ := by
      obtain ⟨t, ht⟩ := htfin_ne
      exact (hC_nn t).trans (Finset.le_sup' C ht)
    let W₀ : Set E := (⋃ t ∈ tfin, ball t.val (δ t)) ∩ (fun y : E ↦ ε₀ • y) ⁻¹' Ωo
    have hW₀_open : IsOpen W₀ :=
      (isOpen_biUnion fun _ _ ↦ isOpen_ball).inter
        (hΩ.preimage (continuous_const.smul continuous_id))
    have hVW₀ : closure V ⊆ W₀ := fun y hy ↦ ⟨hcov hy, hsub y hy⟩
    have hg_W₀ : ∀ y ∈ W₀, AnalyticAt ℝ g (ε₀, y) := fun y hy ↦ by
      obtain ⟨t, ht, hy_ball⟩ := mem_iUnion₂.mp hy.1
      exact hg_an t y hy_ball
    have hbd_W₀ : ∀ y ∈ W₀, ∀ m : ℕ, ∀ k ≤ 2,
        (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (m + k) g (ε₀, y)‖ ≤ C₀ * R₀ ^ m :=
      fun y hy m k hk ↦ by
        obtain ⟨t, ht, hy_ball⟩ := mem_iUnion₂.mp hy.1
        refine (hg_bd t y hy_ball m k hk).trans ?_
        exact mul_le_mul (Finset.le_sup' C ht)
          (pow_le_pow_left₀ (hR_pos t).le (Finset.le_sup' R ht) m)
          (pow_nonneg (hR_pos t).le m) hC₀_nn
    obtain ⟨δ_th, hδ_th_pos, hthick⟩ :=
      hV_bdd.isCompact_closure.exists_thickening_subset_open hW₀_open hVW₀
    let δr : ℝ≥0 := ⟨δ_th / 2, by positivity⟩
    have hδr_pos : 0 < δr := by change 0 < δ_th / 2; positivity
    have hball_W₀ : ∀ x ∈ closure V, ball x (δr : ℝ) ⊆ W₀ := fun x hx ↦
      (ball_subset_thickening hx (δr : ℝ)).trans
        ((thickening_mono (by change δ_th / 2 ≤ δ_th; linarith) _).trans hthick)
    let K_lip : ℝ≥0 := max 1 (2 / δr)
    have ha_exists : ∀ m : ℕ, ∃ a : ClosureC1Holder α V F,
        (∀ z : closure V, a z = sliceCoeff g ε₀ m z.val) ∧
        ‖a‖ ≤ 3 * (2 + 2 * (K_lip : ℝ)) * C₀ * R₀ ^ m := by
      intro m
      obtain ⟨hcd2, hbd0, hbd1, hbd2⟩ := norm_sliceCoeff_deriv_bounds hW₀_open hg_W₀ m
      let M_m : ℝ≥0 := (C₀ * R₀ ^ m).toNNReal
      have hMm_eq : (M_m : ℝ) = C₀ * R₀ ^ m :=
        Real.coe_toNNReal _ (mul_nonneg hC₀_nn (pow_nonneg hR₀_pos.le m))
      have hf₀ : ∀ x ∈ closure V, ‖sliceCoeff g ε₀ m x‖ ≤ (M_m : ℝ) := fun x hx ↦ by
        rw [hMm_eq]
        exact (hbd0 x (hVW₀ hx)).trans (by simpa using hbd_W₀ x (hVW₀ hx) m 0 (by norm_num))
      have hf₁ : ∀ x ∈ closure V, ‖fderiv ℝ (sliceCoeff g ε₀ m) x‖ ≤ (M_m : ℝ) := fun x hx ↦ by
        rw [hMm_eq]
        exact (hbd1 x (hVW₀ hx)).trans (hbd_W₀ x (hVW₀ hx) m 1 (by norm_num))
      have hloc₀ : ∀ x ∈ closure V, ∀ y ∈ closure V, dist x y < (δr : ℝ) →
          dist (sliceCoeff g ε₀ m x) (sliceCoeff g ε₀ m y) ≤ (M_m : ℝ) * dist x y := by
        intro x hx y hy hxy
        have hdiff_on : ∀ z ∈ ball x (δr : ℝ), DifferentiableAt ℝ (sliceCoeff g ε₀ m) z :=
          fun z hz ↦ (hcd2.differentiableOn (by norm_num)).differentiableAt
            (hW₀_open.mem_nhds (hball_W₀ x hx hz))
        have hbn : ∀ z ∈ ball x (δr : ℝ), ‖fderiv ℝ (sliceCoeff g ε₀ m) z‖₊ ≤ M_m := fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, hMm_eq]
          exact (hbd1 z (hball_W₀ x hx hz)).trans (hbd_W₀ z (hball_W₀ x hx hz) m 1 (by norm_num))
        have hlip :=
          convex_lipschitzOnWith_of_nnnorm_fderiv_le (convex_ball x (δr : ℝ)) hdiff_on hbn
        exact hlip.dist_le_mul x (mem_ball_self hδr_pos) y (by rw [mem_ball, dist_comm]; exact hxy)
      have hloc₁ : ∀ x ∈ closure V, ∀ y ∈ closure V, dist x y < (δr : ℝ) →
          dist (fderiv ℝ (sliceCoeff g ε₀ m) x) (fderiv ℝ (sliceCoeff g ε₀ m) y) ≤
            (M_m : ℝ) * dist x y := by
        intro x hx y hy hxy
        have hC1 : ContDiffOn ℝ 1 (fderiv ℝ (sliceCoeff g ε₀ m)) W₀ :=
          hcd2.fderiv_of_isOpen hW₀_open (by norm_num)
        have hdiff_on : ∀ z ∈ ball x (δr : ℝ),
            DifferentiableAt ℝ (fderiv ℝ (sliceCoeff g ε₀ m)) z := fun z hz ↦
          (hC1.differentiableOn one_ne_zero).differentiableAt
            (hW₀_open.mem_nhds (hball_W₀ x hx hz))
        have hbn : ∀ z ∈ ball x (δr : ℝ),
            ‖fderiv ℝ (fderiv ℝ (sliceCoeff g ε₀ m)) z‖₊ ≤ M_m := fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, hMm_eq]
          exact (hbd2 z (hball_W₀ x hx hz)).trans (hbd_W₀ z (hball_W₀ x hx hz) m 2 (by norm_num))
        have hlip :=
          convex_lipschitzOnWith_of_nnnorm_fderiv_le (convex_ball x (δr : ℝ)) hdiff_on hbn
        exact hlip.dist_le_mul x (mem_ball_self hδr_pos) y (by rw [mem_ball, dist_comm]; exact hxy)
      have hLip₀ : LipschitzOnWith (K_lip * M_m) (sliceCoeff g ε₀ m) (closure V) := by
        have hL := ClosureC1Holder.lipschitzOnWith_of_dist_lt_of_bound hδr_pos hloc₀ hf₀
        have hmax : max M_m (2 * M_m / δr) = K_lip * M_m := by
          rw [← NNReal.coe_inj]
          push_cast [K_lip]
          rw [max_mul_of_nonneg _ _ M_m.coe_nonneg, one_mul]
          congr 1
          ring
        rwa [hmax] at hL
      have hLip₁ : LipschitzOnWith (K_lip * M_m) (fderiv ℝ (sliceCoeff g ε₀ m)) (closure V) := by
        have hL := ClosureC1Holder.lipschitzOnWith_of_dist_lt_of_bound hδr_pos hloc₁ hf₁
        have hmax : max M_m (2 * M_m / δr) = K_lip * M_m := by
          rw [← NNReal.coe_inj]
          push_cast [K_lip]
          rw [max_mul_of_nonneg _ _ M_m.coe_nonneg, one_mul]
          congr 1
          ring
        rwa [hmax] at hL
      have hdiff : ∀ x ∈ interior V, HasFDerivAt (sliceCoeff g ε₀ m)
          (fderiv ℝ (sliceCoeff g ε₀ m) x) x := fun x hx ↦
        ((hcd2.differentiableOn (by norm_num)).differentiableAt
          (hW₀_open.mem_nhds (hVW₀ (subset_closure (interior_subset hx))))).hasFDerivAt
      refine ⟨ClosureC1Holder.ofLipschitzFDeriv hα (sliceCoeff g ε₀ m) hf₀ hf₁ hLip₀ hLip₁ hdiff,
        fun z ↦ ClosureC1Holder.ofLipschitzFDeriv_apply hV hα _ hf₀ hf₁ hLip₀ hLip₁ hdiff z, ?_⟩
      refine (ClosureC1Holder.norm_ofLipschitzFDeriv_le hα _ hf₀ hf₁ hLip₀ hLip₁ hdiff).trans_eq ?_
      push_cast
      rw [hMm_eq]
      ring
    choose a ha_apply ha_norm using ha_exists
    let ρ : ℝ := min (R₀⁻¹ / 2) r₁
    have hρ_pos : 0 < ρ := lt_min (half_pos (inv_pos.mpr hR₀_pos)) hr₁_pos
    let M_bd : ℝ := 3 * (2 + 2 * (K_lip : ℝ)) * C₀ + 1
    have hM_bd_pos : 0 < M_bd := by positivity
    have hR₀_le_inv : R₀ ≤ ρ⁻¹ := by
      have hρ_le : ρ ≤ R₀⁻¹ := (min_le_left _ _).trans (half_le_self (inv_pos.mpr hR₀_pos).le)
      rw [← inv_inv R₀]
      exact inv_anti₀ hρ_pos hρ_le
    refine AnalyticAt.iff_exists_multilinear_series_bound.mpr
      ⟨ρ, hρ_pos, M_bd, hM_bd_pos,
        fun j ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (a j), ?_, ?_⟩
    · intro j
      rw [ContinuousMultilinearMap.norm_mkPiRing]
      calc
        ‖a j‖ ≤ 3 * (2 + 2 * (K_lip : ℝ)) * C₀ * R₀ ^ j := ha_norm j
        _ ≤ M_bd * R₀ ^ j := by
            gcongr
            linarith
        _ ≤ M_bd * ρ⁻¹ ^ j := by
            gcongr
    · intro ε hε
      have hdist_ε : |ε - ε₀| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
      have hε_r1 : |ε - ε₀| < r₁ := hdist_ε.trans_le (min_le_right _ _)
      have hε_R0 : |ε - ε₀| < R₀⁻¹ / 2 := hdist_ε.trans_le (min_le_left _ _)
      have hε_R0_lt : |ε - ε₀| < R₀⁻¹ := hε_R0.trans (half_lt_self (inv_pos.mpr hR₀_pos))
      have hsub_ε : ∀ t ∈ closure V, ε • t ∈ Ωo := hr₁ ε hε_r1
      have hmul_lt : |ε - ε₀| * R₀ < 2⁻¹ := by
        rw [← lt_div_iff₀ hR₀_pos, div_eq_mul_inv, mul_comm (2⁻¹ : ℝ), ← div_eq_mul_inv]
        exact hε_R0
      have hsummable_norm : Summable fun m : ℕ ↦ ‖(ε - ε₀) ^ m • a m‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          ((summable_geometric_of_lt_one (by positivity)
            (hmul_lt.trans (by norm_num))).mul_left M_bd)
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        calc
          |ε - ε₀| ^ m * ‖a m‖ ≤ |ε - ε₀| ^ m * (M_bd * R₀ ^ m) := by
              gcongr
              exact (ha_norm m).trans (mul_le_mul_of_nonneg_right (by linarith)
                (pow_nonneg hR₀_pos.le m))
          _ = M_bd * (|ε - ε₀| * R₀) ^ m := by ring
      have hsummable_series : Summable fun m : ℕ ↦ (ε - ε₀) ^ m • a m :=
        hsummable_norm.of_norm
      have hsum_eq : ∑' m : ℕ, (ε - ε₀) ^ m • a m = dilationPullback α V Ωo h ε := by
        apply ClosureC1Holder.ext
        intro z
        have heval := hsummable_series.hasSum.map
          (ClosureC1Holder.evalCLM (α := α) (U := V) (F := F) z).toAddMonoidHom
          (ClosureC1Holder.evalCLM (α := α) (U := V) (F := F) z).continuous
        have heval' : HasSum (fun m : ℕ ↦ (ε - ε₀) ^ m • sliceCoeff g ε₀ m z.val)
            ((ClosureC1Holder.evalCLM z) (∑' m : ℕ, (ε - ε₀) ^ m • a m)) := by
          refine heval.congr_fun fun m ↦ ?_
          symm
          change (ClosureC1Holder.evalCLM z) ((ε - ε₀) ^ m • a m) =
            (ε - ε₀) ^ m • sliceCoeff g ε₀ m z.val
          rw [map_smul, ClosureC1Holder.evalCLM_apply, ha_apply m z]
        have hpt_sum : HasSum (fun m : ℕ ↦ (ε - ε₀) ^ m • sliceCoeff g ε₀ m z.val)
            (g (ε, z.val)) := by
          obtain ⟨t, ht, hz_ball⟩ := mem_iUnion₂.mp (hVW₀ z.property).1
          have hε_Rt : |ε - ε₀| < (R t)⁻¹ :=
            hε_R0_lt.trans_le (inv_anti₀ (hR_pos t) (Finset.le_sup' R ht))
          exact hg_sum t z.val hz_ball ε hε_Rt
        have hval_eq := heval'.unique hpt_sum
        rw [ClosureC1Holder.evalCLM_apply] at hval_eq
        rw [hval_eq, dilationPullback_apply hV hV_bdd hα hΩ hh hsub_ε z]
      have hs := hsummable_series.hasSum
      rw [hsum_eq] at hs
      refine hs.congr_fun fun m ↦ ?_
      rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin]
  · have hev : dilationPullback α V Ωo h = fun _ ↦ (0 : ClosureC1Holder α V F) := by
      ext ε z
      exact False.elim (hne ⟨z.val, z.property⟩)
    rw [hev]
    exact analyticAt_const

/-- Real analyticity of the dilation pullback on the open set `{ε | ∀ t ∈ closure V, ε • t ∈ Ωo}`.
-/
theorem analyticOnNhd_dilationPullback {α : ℝ≥0} {V Ωo : Set E} {h : E → F}
    (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hα : (α : ℝ) ≤ 1)
    (hΩ : IsOpen Ωo) (hh : AnalyticOnNhd ℝ h Ωo) :
    AnalyticOnNhd ℝ (dilationPullback α V Ωo h) {ε : ℝ | ∀ t ∈ closure V, ε • t ∈ Ωo} :=
  fun _ hsub ↦ analyticAt_dilationPullback hV hV_bdd hα hΩ hh hsub

end DilationPullback

end HolderPotential

end
