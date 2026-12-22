/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.GradientFlow.MoreauYosida.Convex
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Weak Convexity, Hilbert Clarke Subdifferentials, Moreau Envelopes, and Approximate Stationarity

Weak convexity/concavity on real inner product and Hilbert spaces, Riesz-identified Clarke
generalized gradients (`clarkeGradSet`), equivalence with strong subdifferentials and
hypomonotonicity (`isWeaklyConvex_tfae`), differentiable Moreau envelopes and proximal bounds
via `TauCeti.moreauEnvelope`/`TauCeti.proximalMap`, approximate Clarke and Goldstein stationarity,
and the Tian--Zhang--Zhang separation witness on `EuclideanSpace ℝ (Fin 2)`.

## References

* Ganzhao Yuan, *Coordinate Descent Methods for Fractional Minimization*, arXiv:2201.12691
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient Pointwise

namespace NonsmoothOptimization

/-! ### Weak Convexity and Weak Concavity -/

section WeakConvexityDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `f : E → ℝ` is *`ρ`-weakly convex on `s`* if `x ↦ f x + (ρ / 2) * ‖x‖ ^ 2` is convex on `s`. -/
def IsWeaklyConvexOn (ρ : ℝ) (s : Set E) (f : E → ℝ) : Prop :=
  ConvexOn ℝ s (fun x ↦ f x + (ρ / 2) * ‖x‖ ^ 2)

/-- Logical characterization of `IsWeaklyConvexOn`. -/
@[simp, grind =] theorem isWeaklyConvexOn_iff {ρ : ℝ} {s : Set E} {f : E → ℝ} :
    IsWeaklyConvexOn ρ s f ↔ ConvexOn ℝ s (fun x ↦ f x + (ρ / 2) * ‖x‖ ^ 2) := Iff.rfl

/-- `f : E → ℝ` is globally *`ρ`-weakly convex* if it is `ρ`-weakly convex on `univ`. -/
def IsWeaklyConvex (ρ : ℝ) (f : E → ℝ) : Prop := IsWeaklyConvexOn ρ Set.univ f

/-- Logical characterization of `IsWeaklyConvex`. -/
@[simp, grind =] theorem isWeaklyConvex_iff {ρ : ℝ} {f : E → ℝ} :
    IsWeaklyConvex ρ f ↔ ConvexOn ℝ Set.univ (fun x ↦ f x + (ρ / 2) * ‖x‖ ^ 2) := Iff.rfl

/-- `f : E → ℝ` is *`ρ`-weakly concave on `s`* if `-f` is `ρ`-weakly convex on `s`. -/
def IsWeaklyConcaveOn (ρ : ℝ) (s : Set E) (f : E → ℝ) : Prop := IsWeaklyConvexOn ρ s (-f)

/-- Logical characterization of `IsWeaklyConcaveOn`. -/
@[simp, grind =] theorem isWeaklyConcaveOn_iff {ρ : ℝ} {s : Set E} {f : E → ℝ} :
    IsWeaklyConcaveOn ρ s f ↔ ConvexOn ℝ s (fun x ↦ -f x + (ρ / 2) * ‖x‖ ^ 2) := Iff.rfl

/-- `f : E → ℝ` is globally *`ρ`-weakly concave* if it is `ρ`-weakly concave on `univ`. -/
def IsWeaklyConcave (ρ : ℝ) (f : E → ℝ) : Prop := IsWeaklyConcaveOn ρ Set.univ f

/-- Logical characterization of `IsWeaklyConcave`. -/
@[simp, grind =] theorem isWeaklyConcave_iff {ρ : ℝ} {f : E → ℝ} :
    IsWeaklyConcave ρ f ↔ IsWeaklyConvex ρ (-f) := Iff.rfl

private lemma norm_convex_combo_sq (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

private lemma convexOn_norm_sq {s : Set E} (hs : Convex ℝ s) : ConvexOn ℝ s (fun x : E ↦ ‖x‖ ^ 2) :=
  ⟨hs, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]; rw [norm_convex_combo_sq x y ha hb hab]
    nlinarith [mul_nonneg ha hb, sq_nonneg ‖x - y‖]⟩

/-- Monotonicity of weak convexity in the modulus `ρ`. -/
theorem IsWeaklyConvexOn.mono {ρ₁ ρ₂ : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsWeaklyConvexOn ρ₁ s f) (hρ : ρ₁ ≤ ρ₂) : IsWeaklyConvexOn ρ₂ s f := by
  rw [isWeaklyConvexOn_iff] at hf ⊢
  convert ConvexOn.add hf ((convexOn_norm_sq hf.1).smul (show 0 ≤ (ρ₂ - ρ₁) / 2 by linarith))
    using 1; ext x; simp only [Pi.add_apply, smul_eq_mul]; ring

/-- Every convex function on `s` is `ρ`-weakly convex on `s` for every `0 ≤ ρ`. -/
theorem _root_.ConvexOn.isWeaklyConvexOn {ρ : ℝ} {s : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ s f) (hρ : 0 ≤ ρ) : IsWeaklyConvexOn ρ s f :=
  (show IsWeaklyConvexOn 0 s f by simpa [isWeaklyConvexOn_iff] using hf).mono hρ

/-- Restriction of weak convexity to a convex subset. -/
theorem IsWeaklyConvexOn.mono_set {ρ : ℝ} {s t : Set E} {f : E → ℝ}
    (hf : IsWeaklyConvexOn ρ t f) (hst : s ⊆ t) (hs : Convex ℝ s) : IsWeaklyConvexOn ρ s f :=
  (isWeaklyConvexOn_iff.1 hf).subset hst hs

/-- Global weak convexity implies weak convexity on every convex subset. -/
theorem IsWeaklyConvex.isWeaklyConvexOn {ρ : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (hs : Convex ℝ s) : IsWeaklyConvexOn ρ s f :=
  hf.mono_set (subset_univ s) hs

/-- Global weak concavity implies weak concavity on every convex subset. -/
theorem IsWeaklyConcave.isWeaklyConcaveOn {ρ : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsWeaklyConcave ρ f) (hs : Convex ℝ s) : IsWeaklyConcaveOn ρ s f :=
  IsWeaklyConvex.isWeaklyConvexOn hf hs

/-- Negating a `ρ`-weakly convex function yields a `ρ`-weakly concave function. -/
theorem IsWeaklyConvexOn.neg {ρ : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsWeaklyConvexOn ρ s f) : IsWeaklyConcaveOn ρ s (-f) := by
  rwa [IsWeaklyConcaveOn, neg_neg]

/-- Negating a `ρ`-weakly concave function yields a `ρ`-weakly convex function. -/
theorem IsWeaklyConcaveOn.neg {ρ : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsWeaklyConcaveOn ρ s f) : IsWeaklyConvexOn ρ s (-f) := hf

/-- Addition of weakly convex functions adds their moduli. -/
theorem IsWeaklyConvexOn.add {ρ₁ ρ₂ : ℝ} {s : Set E} {f g : E → ℝ}
    (hf : IsWeaklyConvexOn ρ₁ s f) (hg : IsWeaklyConvexOn ρ₂ s g) :
    IsWeaklyConvexOn (ρ₁ + ρ₂) s (f + g) := by
  rw [isWeaklyConvexOn_iff] at hf hg ⊢
  convert ConvexOn.add hf hg using 1; ext x; simp only [Pi.add_apply]; ring

/-- Nonnegative scalar multiplication scales the weak convexity modulus. -/
theorem IsWeaklyConvexOn.smul {ρ c : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsWeaklyConvexOn ρ s f) (hc : 0 ≤ c) : IsWeaklyConvexOn (c * ρ) s (c • f) := by
  rw [isWeaklyConvexOn_iff] at hf ⊢
  convert ConvexOn.smul hc hf using 1; ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Pointwise supremum preserves `ρ`-weak convexity on `s` when pointwise bounded above. -/
theorem IsWeaklyConvexOn.iSup {ι : Type*} [Nonempty ι] {ρ : ℝ} {s : Set E} {f : ι → E → ℝ}
    (hs : Convex ℝ s) (hf : ∀ i, IsWeaklyConvexOn ρ s (f i))
    (hbd : ∀ x ∈ s, BddAbove (Set.range fun i ↦ f i x)) :
    IsWeaklyConvexOn ρ s (fun x ↦ ⨆ i, f i x) :=
  ⟨hs, fun x hx y hy a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    linarith [ciSup_le (f := fun i ↦ f i (a • x + b • y))
      (c := a * ((⨆ j, f j x) + (ρ / 2) * ‖x‖ ^ 2) + b * ((⨆ j, f j y) + (ρ / 2) * ‖y‖ ^ 2) -
        (ρ / 2) * ‖a • x + b • y‖ ^ 2) fun i ↦ by
      have hi := (hf i).2 hx hy ha hb hab; simp only [smul_eq_mul] at hi
      nlinarith [le_ciSup (hbd x hx) i, le_ciSup (hbd y hy) i]]⟩

/-- Pointwise infimum preserves `ρ`-weak concavity on `s` when pointwise bounded below. -/
theorem IsWeaklyConcaveOn.iInf {ι : Type*} [Nonempty ι] {ρ : ℝ} {s : Set E} {f : ι → E → ℝ}
    (hs : Convex ℝ s) (hf : ∀ i, IsWeaklyConcaveOn ρ s (f i))
    (hbd : ∀ x ∈ s, BddBelow (Set.range fun i ↦ f i x)) :
    IsWeaklyConcaveOn ρ s (fun x ↦ ⨅ i, f i x) := by
  have hneg : ∀ x, -(⨅ i, f i x) = ⨆ i, (-f i) x := fun x ↦ by
    change -(sInf (Set.range fun i ↦ f i x)) = sSup (Set.range fun i ↦ -f i x)
    rw [show Set.range (fun i ↦ -f i x) = -(Set.range fun i ↦ f i x) by
      ext r; simp only [Set.mem_range, Set.mem_neg]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by linarith⟩, fun ⟨i, hi⟩ ↦ ⟨i, by linarith⟩⟩, Real.sSup_neg]
  simpa [isWeaklyConcaveOn_iff, hneg] using IsWeaklyConvexOn.iSup hs (fun i ↦ (hf i).neg)
    fun x hx ↦ let ⟨m, hm⟩ := hbd x hx; ⟨-m, forall_mem_range.2 fun i ↦ neg_le_neg (hm ⟨i, rfl⟩)⟩

/-- Secant characterization of global `ρ`-weak convexity. -/
theorem isWeaklyConvex_iff_secant {ρ : ℝ} {f : E → ℝ} :
    IsWeaklyConvex ρ f ↔
      ∀ (x y : E) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ a * f x + b * f y + (ρ / 2) * a * b * ‖x - y‖ ^ 2 := by
  rw [isWeaklyConvex_iff]
  refine ⟨fun h x y a b ha hb hab ↦ ?_, fun h ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · have hc := h.2 (mem_univ x) (mem_univ y) ha hb hab; simp only [smul_eq_mul] at hc
    rw [norm_convex_combo_sq x y ha hb hab] at hc; linarith
  · simp only [smul_eq_mul]; rw [norm_convex_combo_sq x y ha hb hab]; linarith [h x y ha hb hab]

/-- Bridge from `IsWeaklyConvex ρ f` to `TauCeti.GeodesicallyConvex (-ρ) (fun x ↦ (f x : EReal))`.
-/
theorem IsWeaklyConvex.geodesicallyConvex {ρ : ℝ} {f : E → ℝ} (hf : IsWeaklyConvex ρ f) :
    TauCeti.GeodesicallyConvex (-ρ) (fun x ↦ (f x : EReal)) := by
  rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub (fun _ ↦ EReal.coe_ne_bot _)]
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := (isWeaklyConvex_iff.1 hf).2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hc
  rw [show ∀ x : E, f x - -ρ / 2 * ‖x‖ ^ 2 = f x + (ρ / 2) * ‖x‖ ^ 2 from fun _ ↦ by ring]
    at hp₁ hp₂ ⊢
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma isLocallyLipschitzAt_mul_norm_sq (c : ℝ) (x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z : E ↦ c * ‖z‖ ^ 2) x :=
  let ⟨K, U, hU, hlip⟩ := ((hasStrictFDerivAt_norm_sq x).const_mul c).exists_lipschitzOnWith
  ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
    ⟨U, hU, hlip⟩⟩

/-- Continuous weakly convex functions are locally Lipschitz at every point. -/
theorem IsWeaklyConvex.isLocallyLipschitzAt {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt f x := by
  have hshift := VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
    (isWeaklyConvex_iff.1 hf)
    ((hcont.add (continuous_const.mul (continuous_norm.pow 2))).continuousAt (x := x))
  convert hshift.add (isLocallyLipschitzAt_mul_norm_sq (-(ρ / 2)) x) using 1
  ext z; simp only [Pi.add_apply]; ring

end WeakConvexityDefs

section SmoothWeakConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasStrictFDerivAt_half_norm_sq (c : ℝ) (x : E) :
    HasStrictFDerivAt (fun w : E ↦ (c / 2) * ‖w‖ ^ 2) (InnerProductSpace.toDual ℝ E (c • x)) x := by
  convert (hasStrictFDerivAt_norm_sq x).const_mul (c / 2) using 1
  ext u; simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring

/-- **Smoothness implies weak convexity**: `L`-Lipschitz gradient implies `IsWeaklyConvex L f`. -/
theorem isWeaklyConvex_of_lipschitz_grad {f : E → ℝ} {g : E → E} {L : ℝ}
    (hgrad : ∀ x, HasGradientAt f (g x) x) (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    IsWeaklyConvex L f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  let φ : ℝ → ℝ := fun t ↦ f (y + t • (x - y)) + (L / 2) * ‖y + t • (x - y)‖ ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (⟪g (y + t • (x - y)) + L • (y + t • (x - y)), x - y⟫) t := fun t ↦ by
    set z := y + t • (x - y)
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa using (hasDerivAt_id t |>.smul_const (x - y)).const_add y
    have h1 := (hgrad z).hasFDerivAt.comp_hasDerivAt t hline
    have h2 := (hasStrictFDerivAt_half_norm_sq L z).hasFDerivAt.comp_hasDerivAt t hline
    have h12 : HasDerivAt (fun s : ℝ ↦ f (y + s • (x - y)) + (L / 2) * ‖y + s • (x - y)‖ ^ 2)
        ((InnerProductSpace.toDual ℝ E (g z)) (x - y) +
          (InnerProductSpace.toDual ℝ E (L • z)) (x - y)) t := h1.add h2
    simpa [φ, InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left] using h12
  have hmono : Monotone (deriv φ) := fun s t hst ↦ by
    rw [(hderiv s).deriv, (hderiv t).deriv]
    set zs := y + s • (x - y); set zt := y + t • (x - y)
    have hdiff : zt - zs = (t - s) • (x - y) := by simp only [zs, zt]; module
    have hsub : ⟪g zt + L • zt, x - y⟫ - ⟪g zs + L • zs, x - y⟫ =
        ⟪g zt - g zs, x - y⟫ + L * (t - s) * ‖x - y‖ ^ 2 := by
      rw [← inner_sub_left,
        show (g zt + L • zt) - (g zs + L • zs) = (g zt - g zs) + L • (zt - zs) by module,
        inner_add_left, hdiff, smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h1 : -⟪g zt - g zs, x - y⟫ ≤ ‖g zt - g zs‖ * ‖x - y‖ := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    have h2 : ‖g zt - g zs‖ ≤ L * ((t - s) * ‖x - y‖) := by
      have hlip' := hlip zt zs
      rwa [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hst)] at hlip'
    linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (x - y)),
      show L * ((t - s) * ‖x - y‖) * ‖x - y‖ = L * (t - s) * ‖x - y‖ ^ 2 by ring]
  have heval := (hmono.convexOn_univ_of_deriv fun t ↦ (hderiv t).differentiableAt).2
    (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ)) ha hb hab
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at heval
  simpa [φ, show y + a • (x - y) = a • x + b • y by
    rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel] using heval

/-- **Smoothness implies weak concavity**: `L`-Lipschitz gradient implies `IsWeaklyConcave L f`. -/
theorem isWeaklyConcave_of_lipschitz_grad {f : E → ℝ} {g : E → E} {L : ℝ}
    (hgrad : ∀ x, HasGradientAt f (g x) x) (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    IsWeaklyConcave L f :=
  isWeaklyConvex_of_lipschitz_grad (g := fun x ↦ -g x)
    (fun x ↦ hasGradientAt_iff_hasFDerivAt.2
      (by simpa only [map_neg] using (hgrad x).hasFDerivAt.neg))
    (fun x y ↦ by rw [show -g x - -g y = -(g x - g y) by abel, norm_neg]; exact hlip x y)

/-- Two-sided quadratic secant error bound for `L`-smooth functions. -/
theorem abs_combo_sub_le_of_lipschitz_grad {f : E → ℝ} {g : E → E} {L : ℝ}
    (hgrad : ∀ x, HasGradientAt f (g x) x) (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    |a * f x + b * f y - f (a • x + b • y)| ≤ (L / 2) * a * b * ‖x - y‖ ^ 2 := by
  have hwc := isWeaklyConvex_iff_secant.1 (isWeaklyConvex_of_lipschitz_grad hgrad hlip)
    x y ha hb hab
  have hwcc := isWeaklyConvex_iff_secant.1 (isWeaklyConcave_of_lipschitz_grad hgrad hlip)
    x y ha hb hab
  simp only [Pi.neg_apply] at hwcc; exact abs_le.2 ⟨by linarith, by linarith⟩

end SmoothWeakConvexity

/-! ### Riesz-Identified Hilbert Clarke Subdifferential -/

section ClarkeGradSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Riesz-identified Clarke generalized gradient `∂_C f(x) ⊆ E` on a real Hilbert space `E`. -/
noncomputable def clarkeGradSet (f : E → ℝ) (x : E) : Set E :=
  (InnerProductSpace.toDual ℝ E).symm '' VariationalAnalysis.clarkeSubdiff f x

/-- Definitional unfolding of `clarkeGradSet`. -/
theorem clarkeGradSet_def (f : E → ℝ) (x : E) :
    clarkeGradSet f x =
      (InnerProductSpace.toDual ℝ E).symm '' VariationalAnalysis.clarkeSubdiff f x := rfl

/-- Membership characterization for `clarkeGradSet`. -/
@[simp, grind =] theorem mem_clarkeGradSet_iff {f : E → ℝ} {x v : E} :
    v ∈ clarkeGradSet f x ↔
      InnerProductSpace.toDual ℝ E v ∈ VariationalAnalysis.clarkeSubdiff f x :=
  ⟨fun ⟨_, hξ, h⟩ ↦ by rwa [← h, LinearIsometryEquiv.apply_symm_apply],
    fun hv ↦ ⟨InnerProductSpace.toDual ℝ E v, hv, LinearIsometryEquiv.symm_apply_apply _ v⟩⟩

/-- Directional characterization of `clarkeGradSet`. -/
theorem mem_clarkeGradSet_iff_forall_inner_le {f : E → ℝ} {x v : E} :
    v ∈ clarkeGradSet f x ↔
      ∀ d : E, (⟪v, d⟫ : EReal) ≤ VariationalAnalysis.clarkeDirDeriv f x d := by
  rw [mem_clarkeGradSet_iff, VariationalAnalysis.mem_clarkeSubdiff_iff]
  simp [InnerProductSpace.toDual_apply_apply]

/-- At every point `x : E`, `clarkeGradSet f x` is norm-closed. -/
theorem isClosed_clarkeGradSet (f : E → ℝ) (x : E) : IsClosed (clarkeGradSet f x) := by
  rw [show clarkeGradSet f x =
      (InnerProductSpace.toDual ℝ E) ⁻¹' VariationalAnalysis.clarkeSubdiff f x by
    ext v; exact mem_clarkeGradSet_iff]
  exact (VariationalAnalysis.isClosed_clarkeSubdiff f x).preimage
    (InnerProductSpace.toDual ℝ E).continuous

/-- At every point `x : E`, `clarkeGradSet f x` is convex. -/
theorem convex_clarkeGradSet (f : E → ℝ) (x : E) : Convex ℝ (clarkeGradSet f x) :=
  fun _ hv₁ _ hv₂ _ _ ha hb hab ↦ by
    rw [mem_clarkeGradSet_iff] at hv₁ hv₂ ⊢; rw [map_add, map_smul, map_smul]
    exact VariationalAnalysis.convex_clarkeSubdiff f x hv₁ hv₂ ha hb hab

/-- Nonemptiness of `clarkeGradSet f x` when `f` is locally Lipschitz at `x`. -/
theorem nonempty_clarkeGradSet_of_isLocallyLipschitzAt {f : E → ℝ} {x : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) : (clarkeGradSet f x).Nonempty :=
  let ⟨ξ, hξ⟩ := hf.nonempty_clarkeSubdiff
  ⟨(InnerProductSpace.toDual ℝ E).symm ξ, by
    rwa [mem_clarkeGradSet_iff, LinearIsometryEquiv.apply_symm_apply]⟩

/-- Reflection rule: `clarkeGradSet (-f) x = -clarkeGradSet f x`. -/
theorem clarkeGradSet_neg (f : E → ℝ) (x : E) : clarkeGradSet (-f) x = -clarkeGradSet f x := by
  ext v; rw [Set.mem_neg, mem_clarkeGradSet_iff, mem_clarkeGradSet_iff,
    VariationalAnalysis.clarkeSubdiff_neg, Set.mem_neg, map_neg]

/-- Exact scalar rule: `clarkeGradSet (c • f) x = c • clarkeGradSet f x`. -/
theorem clarkeGradSet_smul {f : E → ℝ} {x : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) (c : ℝ) :
    clarkeGradSet (c • f) x = c • clarkeGradSet f x := by
  ext v; rw [mem_clarkeGradSet_iff, VariationalAnalysis.clarkeSubdiff_smul hf c]
  refine ⟨fun ⟨ξ, hξ, hv⟩ ↦ ⟨(InnerProductSpace.toDual ℝ E).symm ξ,
      by rwa [mem_clarkeGradSet_iff, LinearIsometryEquiv.apply_symm_apply],
      (InnerProductSpace.toDual ℝ E).injective (by rwa [map_smul,
        LinearIsometryEquiv.apply_symm_apply])⟩,
    fun ⟨w, hw, hwv⟩ ↦ ⟨InnerProductSpace.toDual ℝ E w, mem_clarkeGradSet_iff.1 hw,
      by rw [← hwv, map_smul]⟩⟩

/-- For a strictly Fréchet differentiable function at `x` with gradient `g`,
`clarkeGradSet f x = {g}`. -/
theorem _root_.HasStrictFDerivAt.clarkeGradSet_eq_singleton {f : E → ℝ} {g x : E}
    (hf : HasStrictFDerivAt f (InnerProductSpace.toDual ℝ E g) x) : clarkeGradSet f x = {g} := by
  ext v; rw [mem_clarkeGradSet_iff, hf.clarkeSubdiff_eq_singleton, mem_singleton_iff,
    mem_singleton_iff]; exact (InnerProductSpace.toDual ℝ E).injective.eq_iff

/-- For a globally convex function continuous at `x`, `clarkeGradSet f x` coincides with
`TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x`. -/
theorem clarkeGradSet_eq_subdifferential_of_convexOn {f : E → ℝ} {x : E}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) :
    clarkeGradSet f x = TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x := by
  ext v; rw [mem_clarkeGradSet_iff, VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn
    hf hcont, TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  exact forall_congr' fun _ ↦ by
    simp [LinearMap.flip_apply, topDualPairing_apply, InnerProductSpace.toDual_apply_apply,
      innerₗ_apply_apply, real_inner_comm]

omit [CompleteSpace E] in
private lemma clarkeDirDeriv_add_strict {f g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) (hg : HasStrictFDerivAt g g' x) (d : E) :
    VariationalAnalysis.clarkeDirDeriv (f + g) x d =
      VariationalAnalysis.clarkeDirDeriv f x d + (g' d : EReal) := by
  obtain ⟨K, U, hU, hlip⟩ := hg.exists_lipschitzOnWith
  have hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g x :=
    ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, hlip⟩⟩
  have hle₁ : VariationalAnalysis.clarkeDirDeriv (f + g) x d ≤
      VariationalAnalysis.clarkeDirDeriv f x d + (g' d : EReal) := by
    rw [← hg.clarkeDirDeriv_eq d]; exact VariationalAnalysis.clarkeDirDeriv_add_le (Or.inl hf) d
  have hle₂ : VariationalAnalysis.clarkeDirDeriv f x d ≤
      VariationalAnalysis.clarkeDirDeriv (f + g) x d + ((-g') d : EReal) := by
    rw [← hg.neg.clarkeDirDeriv_eq d]; conv_lhs => rw [show f = (f + g) + (-g) by ext z; simp]
    exact VariationalAnalysis.clarkeDirDeriv_add_le (Or.inl (hf.add hg_lip)) d
  refine le_antisymm hle₁ ?_
  have hadd := add_le_add_left hle₂ (g' d : EReal)
  rwa [add_assoc, neg_apply, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hadd

/-- Exact quadratic shift rule for `clarkeGradSet`. -/
theorem clarkeGradSet_add_half_norm_sq {f : E → ℝ} {x v : E} (ρ : ℝ)
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    v ∈ clarkeGradSet f x ↔ v + ρ • x ∈ clarkeGradSet (fun y ↦ f y + (ρ / 2) * ‖y‖ ^ 2) x := by
  rw [mem_clarkeGradSet_iff_forall_inner_le, mem_clarkeGradSet_iff_forall_inner_le]
  refine forall_congr' fun d ↦ ?_
  have hsum : (fun y : E ↦ f y + (ρ / 2) * ‖y‖ ^ 2) = f + (fun y : E ↦ (ρ / 2) * ‖y‖ ^ 2) := rfl
  rw [hsum, clarkeDirDeriv_add_strict hf (hasStrictFDerivAt_half_norm_sq ρ x) d,
    InnerProductSpace.toDual_apply_apply, inner_add_left]
  rcases hf with ⟨K, hK⟩
  rw [← hK.coe_toReal_clarkeDirDeriv d, ← EReal.coe_add, EReal.coe_le_coe_iff,
    EReal.coe_le_coe_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Clarke subdifferential equals strong subdifferential for continuous weakly convex functions**.
-/
theorem clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (x : E) :
    clarkeGradSet f x = TauCeti.strongSubdifferential (-ρ) (fun z ↦ (f z : EReal)) x := by
  ext v
  rw [clarkeGradSet_add_half_norm_sq ρ (hf.isLocallyLipschitzAt hcont x),
    clarkeGradSet_eq_subdifferential_of_convexOn (isWeaklyConvex_iff.1 hf)
      (hcont.add (continuous_const.mul (continuous_norm.pow 2))).continuousAt,
    TauCeti.mem_strongSubdifferential_iff_mem_subdifferential_sub, neg_smul, sub_neg_eq_add,
    show (fun z : E ↦ (f z : EReal) - ((-ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) =
      (fun z : E ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) by
      ext z; rw [← EReal.coe_sub]; congr 1; ring]

/-- Quadratic lower subgradient inequality for continuous `ρ`-weakly convex functions. -/
theorem IsWeaklyConvex.subgradient_le {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) {x v : E} (hv : v ∈ clarkeGradSet f x)
    (y : E) : f x + ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  rw [clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex hf hcont x] at hv
  have h := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential hv (EReal.coe_ne_top (f y))
  simp only [EReal.toReal_coe] at h; linarith

/-- Quadratic upper subgradient inequality for continuous `ρ`-weakly concave functions. -/
theorem IsWeaklyConcave.le_subgradient {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConcave ρ f) (hcont : Continuous f) {x v : E} (hv : v ∈ clarkeGradSet f x)
    (y : E) : f y ≤ f x + ⟪v, y - x⟫ + (ρ / 2) * ‖y - x‖ ^ 2 := by
  have h := IsWeaklyConvex.subgradient_le hf hcont.neg
    (show -v ∈ clarkeGradSet (-f) x by rwa [clarkeGradSet_neg, Set.mem_neg, neg_neg]) y
  simp only [Pi.neg_apply, inner_neg_left] at h; linarith

/-- **TFAE characterization of `ρ`-weak convexity** for everywhere locally Lipschitz functions on
a real Hilbert space `E` (secant, Clarke subgradient lower bound, `-ρ`-hypomonotonicity). -/
theorem isWeaklyConvex_tfae {ρ : ℝ} {f : E → ℝ}
    (hlip : ∀ x, VariationalAnalysis.IsLocallyLipschitzAt f x) :
    List.TFAE [
      IsWeaklyConvex ρ f,
      ∀ (x y : E) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ a * f x + b * f y + (ρ / 2) * a * b * ‖x - y‖ ^ 2,
      ∀ x y : E, ∀ v ∈ clarkeGradSet f x, f x + ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ f y,
      ∀ x y : E, ∀ v ∈ clarkeGradSet f x, ∀ w ∈ clarkeGradSet f y,
        -ρ * ‖x - y‖ ^ 2 ≤ ⟪v - w, x - y⟫
    ] := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hlip x).continuousAt
  tfae_have 1 ↔ 2 := isWeaklyConvex_iff_secant
  tfae_have 1 → 3 := fun h x y v hv ↦ h.subgradient_le hcont hv y
  tfae_have 3 → 4 := fun h x y v hv w hw ↦ by
    have h1 := h x y v hv; have h2 := h y x w hw; rw [norm_sub_rev y x] at h1
    linarith [show ⟪v, y - x⟫ + ⟪w, x - y⟫ = -⟪v - w, x - y⟫ by
      rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring]
  tfae_have 4 → 1 := fun hmono ↦ by
    let g : E → ℝ := fun z ↦ f z + (ρ / 2) * ‖z‖ ^ 2
    have hg_lip : ∀ z : E, VariationalAnalysis.IsLocallyLipschitzAt g z :=
      fun z ↦ (hlip z).add (isLocallyLipschitzAt_mul_norm_sq (ρ / 2) z)
    have hg_mono : ∀ x y u, u ∈ clarkeGradSet g x → ∀ w, w ∈ clarkeGradSet g y →
        0 ≤ ⟪u - w, x - y⟫ := fun x y u hu w hw ↦ by
      have hsub := hmono x y (u - ρ • x)
        (by rw [clarkeGradSet_add_half_norm_sq ρ (hlip x), sub_add_cancel]; exact hu)
        (w - ρ • y) (by rw [clarkeGradSet_add_half_norm_sq ρ (hlip y), sub_add_cancel]; exact hw)
      rw [show (u - ρ • x) - (w - ρ • y) = (u - w) - ρ • (x - y) by module,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hsub; linarith
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
    rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
    by_cases hxy : x = y
    · subst hxy; rw [← add_smul, hab, one_smul, ← add_mul, hab, one_mul]
    set z : E := a • x + b • y
    have hxz_eq : x - z = b • (x - y) := by
      calc x - z = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
        _ = b • (x - y) := by module
    have hyz_eq : y - z = (-a) • (x - y) := by
      calc y - z = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
        _ = (-a) • (x - y) := by module
    have hxz : z ≠ x := fun heq ↦ hxy <| sub_eq_zero.1 <|
      (smul_eq_zero.1 (by rw [← hxz_eq, heq, sub_self])).resolve_left hb_pos.ne'
    have hyz : z ≠ y := fun heq ↦ hxy <| sub_eq_zero.1 <|
      (smul_eq_zero.1 (by rw [← hyz_eq, heq, sub_self])).resolve_left (neg_ne_zero.2 ha_pos.ne')
    obtain ⟨p, hp_seg, ξp, hξp, hgp⟩ :=
      VariationalAnalysis.exists_mem_openSegment_clarkeSubdiff_eq hxz (fun w _ ↦ hg_lip w)
    obtain ⟨q, hq_seg, ξq, hξq, hgq⟩ :=
      VariationalAnalysis.exists_mem_openSegment_clarkeSubdiff_eq hyz (fun w _ ↦ hg_lip w)
    set vp := (InnerProductSpace.toDual ℝ E).symm ξp
    set vq := (InnerProductSpace.toDual ℝ E).symm ξq
    rw [openSegment_eq_image'] at hp_seg hq_seg
    obtain ⟨s, ⟨hs0, _⟩, rfl⟩ := hp_seg; obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hq_seg
    have hmon := hg_mono _ _ vp
      (by rwa [mem_clarkeGradSet_iff, LinearIsometryEquiv.apply_symm_apply])
      vq (by rwa [mem_clarkeGradSet_iff, LinearIsometryEquiv.apply_symm_apply])
    rw [show (z + s • (x - z)) - (z + t • (y - z)) = (s * b + t * a) • (x - y) by
      rw [hxz_eq, hyz_eq]; module, real_inner_smul_right] at hmon
    have hinner : 0 ≤ ⟪vp, x - y⟫ - ⟪vq, x - y⟫ := by
      rw [← inner_sub_left]
      exact nonneg_of_mul_nonneg_right hmon (add_pos (mul_pos hs0 hb_pos) (mul_pos ht0 ha_pos))
    have hnonneg : 0 ≤ a * (g x - g z) + b * (g y - g z) := by
      rw [show a * (g x - g z) + b * (g y - g z) = (a * b) * (⟪vp, x - y⟫ - ⟪vq, x - y⟫) by
        rw [hgp, hgq, (InnerProductSpace.toDual_symm_apply).symm,
          (InnerProductSpace.toDual_symm_apply).symm, hxz_eq, hyz_eq, real_inner_smul_right,
          real_inner_smul_right]; ring]
      exact mul_nonneg (mul_nonneg ha hb) hinner
    change g z ≤ a * g x + b * g y
    linarith [show a * g z + b * g z = g z by rw [← add_mul, hab, one_mul]]
  tfae_finish

end ClarkeGradSet

/-! ### Weakly Convex Moreau Envelope and Proximal Mapping -/

section WeakMoreauEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma penalized_eq_shifted_weak {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x z : E) :
    ((f z : EReal) + (edist x z ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞)) =
      (((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) +
        (edist ((1 - ρ * (γ : ℝ))⁻¹ • x) z ^ 2 /
          (2 * ((Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ))) : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞)) -
        ((ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hγ' hργ)
  have hσ_coe : (σ : ℝ) = (γ : ℝ) / (1 - ρ * (γ : ℝ)) :=
    Real.coe_toNNReal _ (div_pos hγ' hργ).le
  set x' : E := (1 - ρ * (γ : ℝ))⁻¹ • x
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, dist_eq_norm, dist_eq_norm,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  have hsum_eq : -(ρ / 2) + (2 * (γ : ℝ))⁻¹ = (1 - ρ * (γ : ℝ)) / (2 * γ) := by field_simp; ring
  have hcs := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (a := -(ρ / 2)) (b := (2 * (γ : ℝ))⁻¹)
    (hsum_eq ▸ div_ne_zero hργ.ne' (by positivity)) x z
  rw [show (2 * (γ : ℝ))⁻¹ / (-(ρ / 2) + (2 * (γ : ℝ))⁻¹) = (1 - ρ * (γ : ℝ))⁻¹ by
      field_simp; ring,
    show -(ρ / 2) * (2 * (γ : ℝ))⁻¹ / (-(ρ / 2) + (2 * (γ : ℝ))⁻¹) =
      -(ρ / (2 * (1 - ρ * (γ : ℝ)))) by rw [hsum_eq]; field_simp,
    show -(ρ / 2) + (2 * (γ : ℝ))⁻¹ = (2 * (σ : ℝ))⁻¹ by rw [hσ_coe]; field_simp; ring,
    norm_sub_rev z x'] at hcs
  linarith [show (2 * (σ : ℝ))⁻¹ * ‖x' - z‖ ^ 2 = ‖x' - z‖ ^ 2 / (2 * (σ : ℝ)) by ring,
    show (2 * (γ : ℝ))⁻¹ * ‖x - z‖ ^ 2 = ‖x - z‖ ^ 2 / (2 * (γ : ℝ)) by ring]

omit [CompleteSpace E] in
private lemma shifted_convex_data {ρ : ℝ} {f : E → ℝ} (hf : IsWeaklyConvex ρ f)
    (hcont : Continuous f) :
    let ψ : E → EReal := fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
    TauCeti.IsProper ψ ∧ Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ := by
  refine ⟨TauCeti.isProper_coe _, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_,
    (continuous_coe_real_ereal.comp
      (hcont.add (continuous_const.mul (continuous_norm.pow 2)))).lowerSemicontinuous⟩
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := (isWeaklyConvex_iff.1 hf).2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hc
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

omit [CompleteSpace E] in
private lemma moreauYosida_eq_shifted_weak {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : E) :
    TauCeti.moreauYosida (fun z ↦ (f z : EReal)) γ x =
      TauCeti.moreauYosida (fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • x) -
        ((ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  set ψ : E → EReal := fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))
  set x' : E := (1 - ρ * (γ : ℝ))⁻¹ • x; set c : ℝ := ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf]
  refine le_antisymm ?_ (le_iInf fun z ↦ by
    rw [penalized_eq_shifted_weak hγ hργ x z]
    exact EReal.sub_le_sub
      (iInf_le (fun w : E ↦ ψ w + (edist x' w ^ 2 / (2 * (σ : ℝ≥0∞)) : ℝ≥0∞)) z) le_rfl)
  have hle_iInf : (⨅ w : E, (f w : EReal) + (edist x w ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞)) +
      (c : EReal) ≤ ⨅ w : E, ψ w + (edist x' w ^ 2 / (2 * (σ : ℝ≥0∞)) : ℝ≥0∞) := le_iInf fun z ↦ by
    have hle := iInf_le (fun w : E ↦ (f w : EReal) + (edist x w ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞)) z
    rw [penalized_eq_shifted_weak hγ hργ x z] at hle
    exact (add_le_add_left hle (c : EReal)).trans_eq EReal.sub_add_cancel
  have hsub := EReal.sub_le_sub hle_iInf (le_refl (c : EReal))
  rwa [show ∀ a : EReal, a + (c : EReal) - (c : EReal) = a from fun a ↦ by
    rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,
      EReal.coe_zero, add_zero]] at hsub

private lemma moreauEnvelope_eq_shifted_weak {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : E) :
    TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) γ x =
      TauCeti.moreauEnvelope (fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • x) -
        ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2 := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_convex_data hf hcont
  rw [TauCeti.moreauEnvelope_def, moreauYosida_eq_shifted_weak hγ hργ x,
    ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hψ_prop hψ_conv hψ_lsc
      (Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hργ)) _,
    ← EReal.coe_sub, EReal.toReal_coe]

/-- **Unique proximal point for weakly convex functions**. -/
theorem existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : E) : ∃! p : E, p ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) γ x :=
  hf.geodesicallyConvex.existsUnique_mem_moreauYosidaResolvent
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
    (EReal.coe_ne_top (f x)) (EReal.coe_ne_bot (f x)) hγ (by linarith) x

/-- Under the weakly convex Moreau hypotheses, `proximalMap` lies in `moreauYosidaResolvent`. -/
theorem proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : E) :
    TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x ∈
      TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) γ x :=
  TauCeti.proximalMap_mem_of_nonempty
    (existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvex hf hcont hγ hργ x).exists

private lemma proximalMap_eq_shifted_weak {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : E) :
    TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x =
      TauCeti.proximalMap (fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • x) := by
  have hres : TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) γ x =
      TauCeti.moreauYosidaResolvent (fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • x) := by
    ext p; rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    rw [penalized_eq_shifted_weak hγ hργ x p, penalized_eq_shifted_weak hγ hργ x z]
    set c : ℝ := ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2
    exact ⟨fun h ↦ by
        have h' := add_le_add_left h (c : EReal)
        rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at h',
      fun h ↦ EReal.sub_le_sub h le_rfl⟩
  have huniq := existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvex hf hcont hγ hργ x
  exact huniq.unique (proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex hf hcont hγ hργ x)
    (by rw [hres]; exact TauCeti.proximalMap_mem_of_nonempty (hres ▸ huniq.exists))

/-- Attainment identity for the Moreau envelope of a weakly convex function. -/
theorem moreauEnvelope_eq_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : E) :
    TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) γ x =
      f (TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x) +
        ‖x - TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x‖ ^ 2 / (2 * (γ : ℝ)) := by
  have hp := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
    (proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex hf hcont hγ hργ x)).2
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, ← EReal.coe_add] at hp
  rw [TauCeti.moreauEnvelope_def, ← hp, EReal.toReal_coe]

/-- Upper bound for the Moreau envelope of a weakly convex function at any point `z`. -/
theorem moreauEnvelope_le_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x z : E) :
    TauCeti.moreauEnvelope (fun w ↦ (f w : EReal)) γ x ≤ f z + ‖x - z‖ ^ 2 / (2 * (γ : ℝ)) := by
  have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hγ
    (proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex hf hcont hγ hργ x) z
  simp only [dist_eq_norm, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rwa [← moreauEnvelope_eq_of_isWeaklyConvex hf hcont hγ hργ x] at hle

/-- **Proximal subgradient inclusion**: `(γ : ℝ)⁻¹ • (x - p) ∈ clarkeGradSet f p`. -/
theorem smul_sub_proximalMap_mem_clarkeGradSet {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : E) :
    (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x) ∈
      clarkeGradSet f (TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x) := by
  rw [clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex hf hcont]
  exact TauCeti.smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent
    (TauCeti.isProper_coe f) hf.geodesicallyConvex hγ (by linarith)
    (proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex hf hcont hγ hργ x)

/-- **Moreau envelope decrease bound** for continuous `ρ`-weakly convex functions with
`0 < γ` and `0 < 1 - ρ * γ`. -/
theorem moreauEnvelope_le_sub_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : E) :
    TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) γ x ≤
      f x - ((1 - ρ * (γ : ℝ)) / (2 * (γ : ℝ))) *
        ‖x - TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x‖ ^ 2 := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set p := TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x
  have hsub := hf.subgradient_le hcont (smul_sub_proximalMap_mem_clarkeGradSet hf hcont hγ hργ x) x
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hsub
  rw [moreauEnvelope_eq_of_isWeaklyConvex hf hcont hγ hργ x]
  linarith [show (γ : ℝ)⁻¹ * ‖x - p‖ ^ 2 - (ρ / 2) * ‖x - p‖ ^ 2 - ‖x - p‖ ^ 2 / (2 * (γ : ℝ)) =
    ((1 - ρ * (γ : ℝ)) / (2 * (γ : ℝ))) * ‖x - p‖ ^ 2 by field_simp; ring]

/-- **Fréchet differentiability and gradient formula** for the weakly convex Moreau envelope
when `0 < γ` and `0 < 1 - ρ * γ`. -/
theorem hasGradientAt_moreauEnvelope_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : E) :
    HasGradientAt (TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) γ)
      ((γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x)) x := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set α : ℝ := 1 - ρ * (γ : ℝ); set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / α)
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hγ' hργ)
  have hσ_coe : (σ : ℝ) = (γ : ℝ) / α := Real.coe_toNNReal _ (div_pos hγ' hργ).le
  set ψ : E → EReal := fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_convex_data hf hcont
  have hcomp := (TauCeti.hasGradientAt_moreauEnvelope hψ_prop hψ_conv hψ_lsc hσ
    (α⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul α⁻¹)
  have hquad : HasFDerivAt (fun y : E ↦ (ρ / (2 * α)) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((ρ / α) • x)) x := by
    rw [show (fun y : E ↦ (ρ / (2 * α)) * ‖y‖ ^ 2) = fun y : E ↦ ((ρ / α) / 2) * ‖y‖ ^ 2 by
      ext y; field_simp]
    exact (hasStrictFDerivAt_half_norm_sq (ρ / α) x).hasFDerivAt
  rw [show TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) γ =
      (TauCeti.moreauEnvelope ψ σ ∘ (α⁻¹ • ·)) - (fun y : E ↦ (ρ / (2 * α)) * ‖y‖ ^ 2) from
      funext fun y ↦ moreauEnvelope_eq_shifted_weak hf hcont hγ hργ y,
    hasGradientAt_iff_hasFDerivAt]
  convert hcomp.sub hquad using 1
  rw [proximalMap_eq_shifted_weak hf hcont hγ hργ x]
  set p := TauCeti.proximalMap ψ σ (α⁻¹ • x); ext d
  simp only [sub_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left]
  have hα_ne : α ≠ 0 := hργ.ne'; have hγ_ne : (γ : ℝ) ≠ 0 := hγ'.ne'; rw [hσ_coe]
  have hc1 : ((γ : ℝ) / α)⁻¹ * (α⁻¹ * α⁻¹) - ρ / α = (γ : ℝ)⁻¹ := by
    have : α + ρ * (γ : ℝ) = 1 := by simp only [α]; ring
    field_simp; linarith
  have hc2 : ((γ : ℝ) / α)⁻¹ * α⁻¹ = (γ : ℝ)⁻¹ := by field_simp
  linear_combination -⟪x, d⟫ * hc1 + ⟪p, d⟫ * hc2

/-- Gradient formula `∇ (moreauEnvelope f γ) x = γ⁻¹ • (x - proximalMap f γ x)`. -/
theorem gradient_moreauEnvelope_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : E) :
    ∇ (TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) γ) x =
      (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x) :=
  (hasGradientAt_moreauEnvelope_of_isWeaklyConvex hf hcont hγ hργ x).gradient

/-- **Lipschitz continuity of the weakly convex Moreau envelope gradient**:
`∇ (moreauEnvelope f γ)` is `max (γ⁻¹) (|ρ| / (1 - ρ * γ))`-Lipschitz. -/
theorem lipschitzWith_gradient_moreauEnvelope_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) :
    LipschitzWith (Real.toNNReal (max (γ : ℝ)⁻¹ (|ρ| / (1 - ρ * (γ : ℝ)))))
      (∇ (TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) γ)) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set α : ℝ := 1 - ρ * (γ : ℝ); set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / α)
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hγ' hργ)
  set ψ : E → EReal := fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_convex_data hf hcont
  set L : ℝ := max (γ : ℝ)⁻¹ (|ρ| / α)
  have hL_nn : 0 ≤ L := le_trans (by positivity) (le_max_left _ _)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL_nn, dist_eq_norm, dist_eq_norm,
    gradient_moreauEnvelope_of_isWeaklyConvex hf hcont hγ hργ x,
    gradient_moreauEnvelope_of_isWeaklyConvex hf hcont hγ hργ y,
    proximalMap_eq_shifted_weak hf hcont hγ hργ x, proximalMap_eq_shifted_weak hf hcont hγ hργ y]
  set p := TauCeti.proximalMap ψ σ (α⁻¹ • x); set q := TauCeti.proximalMap ψ σ (α⁻¹ • y)
  set d : E := x - y; set u : E := p - q
  have hα_ne : α ≠ 0 := hργ.ne'; have hγ_ne : (γ : ℝ) ≠ 0 := hγ'.ne'
  have hfirm' : ‖u‖ ^ 2 ≤ α⁻¹ * ⟪u, d⟫ := by
    have hfirm := TauCeti.norm_proximalMap_sub_sq_le_inner hψ_prop hψ_conv hψ_lsc hσ
      (α⁻¹ • x) (α⁻¹ • y)
    rwa [show α⁻¹ • x - α⁻¹ • y = α⁻¹ • d by simp only [d, smul_sub],
      real_inner_smul_right] at hfirm
  rw [show (γ : ℝ)⁻¹ • (x - p) - (γ : ℝ)⁻¹ • (y - q) = (γ : ℝ)⁻¹ • (d - u) by
      simp only [d, u]; module, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le)]
  have h1 : α * ‖u‖ ^ 2 ≤ ⟪u, d⟫ := by
    have := mul_le_mul_of_nonneg_left hfirm' hργ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul] at this
  have hbound : ‖d - u‖ ^ 2 ≤ ‖d‖ ^ 2 + (1 - 2 * α) * ‖u‖ ^ 2 := by
    linarith [norm_sub_sq_real d u, real_inner_comm d u]
  have hsq : ((γ : ℝ)⁻¹ * ‖d - u‖) ^ 2 ≤ (L * ‖d‖) ^ 2 := by
    rw [mul_pow, mul_pow]
    by_cases h12 : 1 - 2 * α ≤ 0
    · exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖u‖] : ‖d - u‖ ^ 2 ≤ ‖d‖ ^ 2)
        (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2) (sq_nonneg _))
    · push Not at h12
      have hu_le : ‖u‖ ≤ α⁻¹ * ‖d‖ := by
        by_cases hu0 : ‖u‖ = 0; · rw [hu0]; positivity
        have hcs := hfirm'.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm u d)
          (inv_nonneg.2 hργ.le))
        exact le_of_mul_le_mul_left (by linarith [sq ‖u‖,
          show α⁻¹ * (‖u‖ * ‖d‖) = ‖u‖ * (α⁻¹ * ‖d‖) by ring])
          (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0))
      have hu_sq : ‖u‖ ^ 2 ≤ α⁻¹ ^ 2 * ‖d‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg u) hu_le 2
      have hcoef : (γ : ℝ)⁻¹ ^ 2 * (1 + (1 - 2 * α) * α⁻¹ ^ 2) = (ρ / α) ^ 2 := by
        rw [show 1 + (1 - 2 * α) * α⁻¹ ^ 2 = ((1 - α) / α) ^ 2 by field_simp; ring,
          show 1 - α = ρ * (γ : ℝ) by simp only [α]; ring]; field_simp
      have hL2_sq : (ρ / α) ^ 2 ≤ L ^ 2 := by
        simpa [div_pow, sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ |ρ| / α)
          (le_max_right _ _) 2
      calc (γ : ℝ)⁻¹ ^ 2 * ‖d - u‖ ^ 2
          ≤ (γ : ℝ)⁻¹ ^ 2 * ((1 + (1 - 2 * α) * α⁻¹ ^ 2) * ‖d‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        _ = (ρ / α) ^ 2 * ‖d‖ ^ 2 := by rw [← mul_assoc, hcoef]
        _ ≤ L ^ 2 * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right hL2_sq (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' (by linarith) (mul_nonneg hL_nn (norm_nonneg d))).2

/-- **Proximal stationarity lower bound**:
`γ * infDist 0 (clarkeGradSet f (prox x)) ≤ ‖x - prox x‖`. -/
theorem mul_infDist_clarkeGradSet_proximalMap_le {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : E) :
    (γ : ℝ) * Metric.infDist 0 (clarkeGradSet f (TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x)) ≤
      ‖x - TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x‖ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hdist := Metric.infDist_le_dist_of_mem (x := (0 : E))
    (smul_sub_proximalMap_mem_clarkeGradSet hf hcont hγ hργ x)
  rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le)] at hdist
  have hmul := mul_le_mul_of_nonneg_left hdist hγ'.le
  rwa [← mul_assoc, mul_inv_cancel₀ hγ'.ne', one_mul] at hmul

/-- **Proximal step upper bound**:
`‖x - prox x‖ ≤ (γ / (1 - ρ * γ)) * infDist 0 (clarkeGradSet f x)`. -/
theorem norm_sub_proximalMap_le_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : E) :
    ‖x - TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x‖ ≤
      ((γ : ℝ) / (1 - ρ * (γ : ℝ))) * Metric.infDist 0 (clarkeGradSet f x) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set p := TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x
  have hne := nonempty_clarkeGradSet_of_isLocallyLipschitzAt (hf.isLocallyLipschitzAt hcont x)
  have hv := smul_sub_proximalMap_mem_clarkeGradSet hf hcont hγ hργ x
  rw [Metric.infDist_eq_iInf]
  let : Nonempty (clarkeGradSet f x) := hne.to_subtype
  rw [Real.mul_iInf_of_nonneg (div_pos hγ' hργ).le]
  refine le_ciInf fun ⟨g, hg⟩ ↦ ?_; rw [dist_zero_left]
  have h1 := hf.subgradient_le hcont hg p; have h2 := hf.subgradient_le hcont hv x
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h2; rw [norm_sub_rev p x] at h1
  have hcs : -⟪g, p - x⟫ ≤ ‖g‖ * ‖x - p‖ := by
    rw [show p - x = -(x - p) by abel, inner_neg_right, neg_neg]; exact real_inner_le_norm g _
  have hquad : ((1 - ρ * (γ : ℝ)) / (γ : ℝ)) * ‖x - p‖ ^ 2 ≤ ‖g‖ * ‖x - p‖ := by
    linarith [show (γ : ℝ)⁻¹ * ‖x - p‖ ^ 2 - ρ * ‖x - p‖ ^ 2 =
      ((1 - ρ * (γ : ℝ)) / (γ : ℝ)) * ‖x - p‖ ^ 2 by field_simp]
  by_cases hxp : ‖x - p‖ = 0; · rw [hxp]; positivity
  have hdiv : ((1 - ρ * (γ : ℝ)) / (γ : ℝ)) * ‖x - p‖ ≤ ‖g‖ :=
    le_of_mul_le_mul_right (by linarith [show ((1 - ρ * (γ : ℝ)) / (γ : ℝ)) * ‖x - p‖ *
      ‖x - p‖ = ((1 - ρ * (γ : ℝ)) / (γ : ℝ)) * ‖x - p‖ ^ 2 by ring])
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxp))
  have hmul := mul_le_mul_of_nonneg_left hdiv (div_pos hγ' hργ).le
  rwa [← mul_assoc, div_mul_div_cancel₀ hργ.ne', div_self hγ'.ne', one_mul] at hmul

/-- **Fixed-point Clarke stationarity characterization**:
`proximalMap f γ x = x ↔ 0 ∈ clarkeGradSet f x`. -/
theorem proximalMap_eq_self_iff_zero_mem_clarkeGradSet {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : E) :
    TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x = x ↔ (0 : E) ∈ clarkeGradSet f x :=
  ⟨fun heq ↦ by
    have hv := smul_sub_proximalMap_mem_clarkeGradSet hf hcont hγ hργ x
    rwa [heq, sub_self, smul_zero] at hv,
   fun h0 ↦ by
    have hle := norm_sub_proximalMap_le_of_isWeaklyConvex hf hcont hγ hργ x
    rw [Metric.infDist_zero_of_mem h0, mul_zero] at hle
    exact (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))).symm⟩

end WeakMoreauEnvelope

/-! ### Approximate Clarke and Goldstein Stationarity -/

section ApproxStationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The union of Clarke generalized gradients over `Metric.closedBall x δ`. -/
noncomputable def clarkeGradBall (f : E → ℝ) (δ : ℝ) (x : E) : Set E :=
  ⋃ y ∈ Metric.closedBall x δ, clarkeGradSet f y

/-- Definitional unfolding of `clarkeGradBall`. -/
theorem clarkeGradBall_def (f : E → ℝ) (δ : ℝ) (x : E) :
    clarkeGradBall f δ x = ⋃ y ∈ Metric.closedBall x δ, clarkeGradSet f y := rfl

/-- Membership characterization for `clarkeGradBall`. -/
@[simp, grind =] theorem mem_clarkeGradBall_iff {f : E → ℝ} {δ : ℝ} {x g : E} :
    g ∈ clarkeGradBall f δ x ↔ ∃ y ∈ Metric.closedBall x δ, g ∈ clarkeGradSet f y := by
  simp [clarkeGradBall_def]

/-- The *Goldstein `δ`-subdifferential* `closure (convexHull ℝ (clarkeGradBall f δ x))`. -/
noncomputable def goldsteinSubdiff (f : E → ℝ) (δ : ℝ) (x : E) : Set E :=
  closure (convexHull ℝ (clarkeGradBall f δ x))

/-- Definitional unfolding of `goldsteinSubdiff`. -/
theorem goldsteinSubdiff_def (f : E → ℝ) (δ : ℝ) (x : E) :
    goldsteinSubdiff f δ x = closure (convexHull ℝ (clarkeGradBall f δ x)) := rfl

/-- Every element of `clarkeGradBall f δ x` lies in `goldsteinSubdiff f δ x`. -/
theorem clarkeGradBall_subset_goldsteinSubdiff (f : E → ℝ) (δ : ℝ) (x : E) :
    clarkeGradBall f δ x ⊆ goldsteinSubdiff f δ x := (subset_convexHull ℝ _).trans subset_closure

/-- `x : E` is *`(δ, ε)`-approximate Clarke stationary* for `f` if some `y ∈ closedBall x δ`
admits `g ∈ clarkeGradSet f y` with `‖g‖ ≤ ε`. -/
def IsApproxClarkeStationary (f : E → ℝ) (δ ε : ℝ) (x : E) : Prop :=
  ∃ y ∈ Metric.closedBall x δ, ∃ g ∈ clarkeGradSet f y, ‖g‖ ≤ ε

/-- Logical characterization of `IsApproxClarkeStationary`. -/
@[simp, grind =] theorem isApproxClarkeStationary_iff {f : E → ℝ} {δ ε : ℝ} {x : E} :
    IsApproxClarkeStationary f δ ε x ↔
      ∃ y ∈ Metric.closedBall x δ, ∃ g ∈ clarkeGradSet f y, ‖g‖ ≤ ε := Iff.rfl

/-- `x : E` is *`(δ, ε)`-approximate Goldstein stationary* for `f` if `goldsteinSubdiff f δ x`
contains `g` with `‖g‖ ≤ ε`. -/
def IsApproxGoldsteinStationary (f : E → ℝ) (δ ε : ℝ) (x : E) : Prop :=
  ∃ g ∈ goldsteinSubdiff f δ x, ‖g‖ ≤ ε

/-- Logical characterization of `IsApproxGoldsteinStationary`. -/
@[simp, grind =] theorem isApproxGoldsteinStationary_iff {f : E → ℝ} {δ ε : ℝ} {x : E} :
    IsApproxGoldsteinStationary f δ ε x ↔ ∃ g ∈ goldsteinSubdiff f δ x, ‖g‖ ≤ ε := Iff.rfl

/-- Distance-to-subdifferential characterization of `IsApproxClarkeStationary`. -/
theorem isApproxClarkeStationary_iff_exists_infDist_le {f : E → ℝ} {δ ε : ℝ} {x : E} :
    IsApproxClarkeStationary f δ ε x ↔
      ∃ y ∈ Metric.closedBall x δ,
        (clarkeGradSet f y).Nonempty ∧ Metric.infDist 0 (clarkeGradSet f y) ≤ ε := by
  refine ⟨fun ⟨y, hy, g, hg, hgn⟩ ↦ ⟨y, hy, ⟨g, hg⟩,
      (Metric.infDist_le_dist_of_mem hg).trans (by simpa [dist_zero_left] using hgn)⟩,
    fun ⟨y, hy, hne, hinf⟩ ↦ ?_⟩
  obtain ⟨g, hg, hgeq⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isClosed_clarkeGradSet f y).isComplete (convex_clarkeGradSet f y) 0
  refine ⟨y, hy, g, hg, ?_⟩
  rw [← show ‖(0 : E) - g‖ = ‖g‖ by rw [zero_sub, norm_neg], hgeq,
    show (⨅ z : clarkeGradSet f y, ‖(0 : E) - z‖) = Metric.infDist 0 (clarkeGradSet f y) by
      rw [Metric.infDist_eq_iInf]; exact iInf_congr fun _ ↦ (dist_eq_norm _ _).symm]
  exact hinf

/-- Every `(δ, ε)`-approximate Clarke stationary point is `(δ, ε)`-approximate Goldstein
stationary. -/
theorem IsApproxClarkeStationary.isApproxGoldsteinStationary {f : E → ℝ} {δ ε : ℝ} {x : E}
    (h : IsApproxClarkeStationary f δ ε x) : IsApproxGoldsteinStationary f δ ε x :=
  let ⟨y, hy, g, hg, hgn⟩ := h
  ⟨g, clarkeGradBall_subset_goldsteinSubdiff f δ x (mem_clarkeGradBall_iff.2 ⟨y, hy, hg⟩), hgn⟩

/-- Monotonicity of `IsApproxClarkeStationary` in radius `δ` and tolerance `ε`. -/
theorem IsApproxClarkeStationary.mono {f : E → ℝ} {δ₁ δ₂ ε₁ ε₂ : ℝ} {x : E}
    (h : IsApproxClarkeStationary f δ₁ ε₁ x) (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) :
    IsApproxClarkeStationary f δ₂ ε₂ x :=
  let ⟨y, hy, g, hg, hgn⟩ := h
  ⟨y, Metric.closedBall_subset_closedBall hδ hy, g, hg, hgn.trans hε⟩

/-- Monotonicity of `IsApproxGoldsteinStationary` in radius `δ` and tolerance `ε`. -/
theorem IsApproxGoldsteinStationary.mono {f : E → ℝ} {δ₁ δ₂ ε₁ ε₂ : ℝ} {x : E}
    (h : IsApproxGoldsteinStationary f δ₁ ε₁ x) (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) :
    IsApproxGoldsteinStationary f δ₂ ε₂ x :=
  let ⟨g, hg, hgn⟩ := h
  ⟨g, closure_mono (convexHull_mono fun _ hz ↦
    let ⟨y, hy, hgy⟩ := mem_clarkeGradBall_iff.1 hz
    mem_clarkeGradBall_iff.2 ⟨y, Metric.closedBall_subset_closedBall hδ hy, hgy⟩) hg,
    hgn.trans hε⟩

/-- Negation invariance of `IsApproxClarkeStationary`. -/
theorem isApproxClarkeStationary_neg_iff {f : E → ℝ} {δ ε : ℝ} {x : E} :
    IsApproxClarkeStationary (-f) δ ε x ↔ IsApproxClarkeStationary f δ ε x := by
  constructor <;> rintro ⟨y, hy, g, hg, hgn⟩
  · rw [clarkeGradSet_neg, Set.mem_neg] at hg; exact ⟨y, hy, -g, hg, by rwa [norm_neg]⟩
  · exact ⟨y, hy, -g, by rwa [clarkeGradSet_neg, Set.mem_neg, neg_neg], by rwa [norm_neg]⟩

/-- Negation invariance of `IsApproxGoldsteinStationary`. -/
theorem isApproxGoldsteinStationary_neg_iff {f : E → ℝ} {δ ε : ℝ} {x : E} :
    IsApproxGoldsteinStationary (-f) δ ε x ↔ IsApproxGoldsteinStationary f δ ε x := by
  have hball : clarkeGradBall (-f) δ x = (-1 : ℝ) • clarkeGradBall f δ x := by
    ext g; simp only [mem_clarkeGradBall_iff, clarkeGradSet_neg, Set.mem_neg,
      Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0),
      inv_neg, inv_one, neg_smul, one_smul]
  have hgold : goldsteinSubdiff (-f) δ x = -goldsteinSubdiff f δ x := by
    rw [goldsteinSubdiff_def, goldsteinSubdiff_def, hball, convexHull_smul,
      show (-1 : ℝ) • convexHull ℝ (clarkeGradBall f δ x) =
        (Homeomorph.smulOfNeZero (-1 : ℝ) (by norm_num)) ''
          convexHull ℝ (clarkeGradBall f δ x) from rfl, ← Homeomorph.image_closure]
    ext z; simp [Homeomorph.smulOfNeZero]
  rw [isApproxGoldsteinStationary_iff, isApproxGoldsteinStationary_iff, hgold]
  exact ⟨fun ⟨g, hg, hgn⟩ ↦ ⟨-g, Set.mem_neg.1 hg, by rwa [norm_neg]⟩,
    fun ⟨g, hg, hgn⟩ ↦ ⟨-g, by rwa [Set.mem_neg, neg_neg], by rwa [norm_neg]⟩⟩

/-- **Moreau gradient stationarity implies approximate Clarke stationarity**:
`‖∇ (moreauEnvelope f γ) x‖ ≤ ε` implies `IsApproxClarkeStationary f (γ * ε) ε x`. -/
theorem isApproxClarkeStationary_of_norm_gradient_moreauEnvelope_le {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    {x : E} {ε : ℝ}
    (hgrad : ‖∇ (TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) γ) x‖ ≤ ε) :
    IsApproxClarkeStationary f ((γ : ℝ) * ε) ε x := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set p := TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x
  rw [gradient_moreauEnvelope_of_isWeaklyConvex hf hcont hγ hργ x] at hgrad
  refine ⟨p, ?_, (γ : ℝ)⁻¹ • (x - p), smul_sub_proximalMap_mem_clarkeGradSet hf hcont hγ hργ x,
    hgrad⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le)] at hgrad
  have hmul := mul_le_mul_of_nonneg_left hgrad hγ'.le
  rwa [← mul_assoc, mul_inv_cancel₀ hγ'.ne', one_mul] at hmul

end ApproxStationarity

/-! ### Non-Vacuity and Tian--Zhang--Zhang Separation Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsWeaklyConvex`. -/
theorem exists_nontrivial_isWeaklyConvex (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (x y : E), f x ≠ f y ∧ IsWeaklyConvex 1 f ∧ ¬ IsWeaklyConvex 0 f := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hy)
  refine ⟨fun z ↦ -(1 / 2) * ‖z‖ ^ 2, 0, y, by simp [hy_pos.ne'], ?_, fun h0 ↦ ?_⟩
  · simpa [isWeaklyConvex_iff, show ∀ z : E, -(1 / 2) * ‖z‖ ^ 2 + (1 / 2) * ‖z‖ ^ 2 = (0 : ℝ) from
      fun _ ↦ by ring] using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E))
  · have hc := (isWeaklyConvex_iff_secant.1 h0) y (-y) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) = 0 by rw [smul_neg, add_neg_cancel],
      norm_zero, norm_neg] at hc; nlinarith

/-- Negative `[Nontrivial]` witness for `IsWeaklyConvex`. -/
theorem exists_nontrivial_not_isWeaklyConvex (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ), Continuous f ∧ ∀ ρ : ℝ, ¬ IsWeaklyConvex ρ f := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E); have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  refine ⟨fun z ↦ -‖z‖, continuous_norm.neg, fun ρ hρ ↦ ?_⟩
  let t : ℝ := 1 / ((|ρ| + 1) * ‖u‖); have ht_pos : 0 < t := by positivity
  have hc := (isWeaklyConvex_iff_secant.1 hρ) (t • u) (-(t • u)) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (t • u) + (1 / 2 : ℝ) • (-(t • u)) = 0 by rw [smul_neg, add_neg_cancel],
    show t • u - -(t • u) = (2 * t) • u by module, norm_zero, norm_neg, norm_smul, norm_smul,
    Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * t)] at hc
  have hle : ρ / 2 * (t * ‖u‖) ≤ 1 / 2 := by
    rw [show t * ‖u‖ = 1 / (|ρ| + 1) by dsimp [t]; field_simp]
    have h1 : |ρ| / (|ρ| + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [abs_nonneg ρ])
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self ρ) (by positivity : 0 ≤ (|ρ| + 1)⁻¹)
    linarith [show ρ / 2 * (1 / (|ρ| + 1)) = (ρ * (|ρ| + 1)⁻¹) / 2 by ring,
      show |ρ| / (|ρ| + 1) / 2 = (|ρ| * (|ρ| + 1)⁻¹) / 2 by ring]
  nlinarith [mul_pos ht_pos hu_pos]

/-- Positive `[Nontrivial]` witness for `IsWeaklyConcave`. -/
theorem exists_nontrivial_isWeaklyConcave (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (x y : E), f x ≠ f y ∧ IsWeaklyConcave 1 f ∧ ¬ IsWeaklyConcave 0 f :=
  let ⟨f, x, y, hne, h1, h0⟩ := exists_nontrivial_isWeaklyConvex E
  ⟨-f, x, y, by simpa using hne, by simpa [isWeaklyConcave_iff, neg_neg] using h1,
    by simpa [isWeaklyConcave_iff, neg_neg] using h0⟩

/-- Negative `[Nontrivial]` witness for `IsWeaklyConcave`. -/
theorem exists_nontrivial_not_isWeaklyConcave (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ), Continuous f ∧ ∀ ρ : ℝ, ¬ IsWeaklyConcave ρ f :=
  let ⟨f, hcont, hnot⟩ := exists_nontrivial_not_isWeaklyConvex E
  ⟨-f, hcont.neg, fun ρ h ↦ hnot ρ (by simpa [isWeaklyConcave_iff, neg_neg] using h)⟩

/-- Convex `2`-Lipschitz piecewise-affine function on `EuclideanSpace ℝ (Fin 2)` separating
approximate Goldstein and approximate Clarke stationarity with sharp lower bound `2 / √5`. -/
noncomputable def tianSeparationFun (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (2 * x 0 - (3 / 2) * δ) (max (-2 * x 0 - (3 / 2) * δ) (-x 1))

/-- Definitional unfolding of `tianSeparationFun`. -/
theorem tianSeparationFun_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tianSeparationFun δ x =
      max (2 * x 0 - (3 / 2) * δ) (max (-2 * x 0 - (3 / 2) * δ) (-x 1)) := rfl

private lemma convexOn_linear_eucl2 (a b c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * x 0 + b * x 1 + c) :=
  ⟨convex_univ, fun _ _ _ _ s t _ _ hst ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [show c = s * c + t * c by rw [← add_mul, hst, one_mul]]⟩

/-- `tianSeparationFun δ` is globally convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_tianSeparationFun (δ : ℝ) : ConvexOn ℝ Set.univ (tianSeparationFun δ) :=
  (show ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 - (3 / 2) * δ) by
    simpa [sub_eq_add_neg, zero_mul, add_zero] using
      convexOn_linear_eucl2 2 0 (-(3 / 2 * δ))).sup <|
  (show ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ -2 * x 0 - (3 / 2) * δ) by
    simpa [sub_eq_add_neg, zero_mul, add_zero] using
      convexOn_linear_eucl2 (-2) 0 (-(3 / 2 * δ))).sup
  (by simpa [zero_mul, zero_add, neg_one_mul, add_zero] using convexOn_linear_eucl2 0 (-1) 0)

private lemma norm_sq_eucl2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- `tianSeparationFun δ` is globally `2`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_tianSeparationFun (δ : ℝ) : LipschitzWith 2 (tianSeparationFun δ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, Real.dist_eq, dist_eq_norm, tianSeparationFun_def, tianSeparationFun_def]
  have hcs (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ 4) :
      |a * (x 0 - y 0) + b * (x 1 - y 1)| ≤ 2 * ‖x - y‖ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_sq_eucl2]; simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (a * (x 1 - y 1) - b * (x 0 - y 0)), sq_nonneg (x 0 - y 0),
      sq_nonneg (x 1 - y 1)]
  have hmax (a₁ a₂ b₁ b₂ : ℝ) (ha : |a₁ - b₁| ≤ 2 * ‖x - y‖) (hb : |a₂ - b₂| ≤ 2 * ‖x - y‖) :
      |max a₁ a₂ - max b₁ b₂| ≤ 2 * ‖x - y‖ :=
    (abs_max_sub_max_le_max a₁ a₂ b₁ b₂).trans (max_le ha hb)
  refine hmax _ _ _ _ ?_ (hmax _ _ _ _ ?_ ?_)
  · rw [show (2 * x 0 - (3 / 2) * δ) - (2 * y 0 - (3 / 2) * δ) =
      2 * (x 0 - y 0) + 0 * (x 1 - y 1) by ring]
    exact hcs 2 0 (by norm_num)
  · rw [show (-2 * x 0 - (3 / 2) * δ) - (-2 * y 0 - (3 / 2) * δ) =
      (-2) * (x 0 - y 0) + 0 * (x 1 - y 1) by ring]
    exact hcs (-2) 0 (by norm_num)
  · rw [show (-x 1) - (-y 1) = 0 * (x 0 - y 0) + (-1) * (x 1 - y 1) by ring]
    exact hcs 0 (-1) (by norm_num)

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma inner_vec2 (v x : EuclideanSpace ℝ (Fin 2)) : ⟪v, x⟫ = v 0 * x 0 + v 1 * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma mem_clarkeGradSet_tian_iff (δ : ℝ) (y g : EuclideanSpace ℝ (Fin 2)) :
    g ∈ clarkeGradSet (tianSeparationFun δ) y ↔
      ∀ z, tianSeparationFun δ y + ⟪g, z - y⟫ ≤ tianSeparationFun δ z := by
  rw [clarkeGradSet_eq_subdifferential_of_convexOn (convexOn_tianSeparationFun δ)
    (lipschitzWith_tianSeparationFun δ).continuous.continuousAt,
    TauCeti.mem_subdifferential_coe_iff]
  exact forall_congr' fun _ ↦ by rw [innerₗ_apply_apply, real_inner_comm]

/-- For every `δ > 0`, `0 ∈ goldsteinSubdiff (tianSeparationFun δ) δ 0`. -/
theorem zero_mem_goldsteinSubdiff_tianSeparationFun {δ : ℝ} (hδ : 0 < δ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ goldsteinSubdiff (tianSeparationFun δ) δ 0 := by
  have hball_x (s : ℝ) (hs : |s| ≤ δ) :
      vec2 s 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (abs_le_of_sq_le_sq' (by
      rw [norm_sq_eucl2, vec2_zero, vec2_one]; nlinarith [abs_le.1 hs]) hδ.le).2
  have hg1 : vec2 2 0 ∈ clarkeGradBall (tianSeparationFun δ) δ 0 :=
    mem_clarkeGradBall_iff.2 ⟨vec2 δ 0, hball_x δ (by rw [abs_of_pos hδ]),
      (mem_clarkeGradSet_tian_iff δ _ _).2 fun z ↦ by
        rw [tianSeparationFun_def, inner_vec2]; simp only [PiLp.sub_apply, vec2_zero, vec2_one]
        rw [max_eq_right (by linarith : -2 * δ - (3 / 2) * δ ≤ -0), max_eq_left (by linarith)]
        linarith [show 2 * z 0 - (3 / 2) * δ ≤ tianSeparationFun δ z from le_max_left _ _]⟩
  have hg2 : vec2 (-2) 0 ∈ clarkeGradBall (tianSeparationFun δ) δ 0 :=
    mem_clarkeGradBall_iff.2 ⟨vec2 (-δ) 0, hball_x (-δ) (by rw [abs_neg, abs_of_pos hδ]),
      (mem_clarkeGradSet_tian_iff δ _ _).2 fun z ↦ by
        rw [tianSeparationFun_def, inner_vec2]; simp only [PiLp.sub_apply, vec2_zero, vec2_one]
        rw [max_eq_left (by linarith : -0 ≤ -2 * (-δ) - (3 / 2) * δ), max_eq_right (by linarith)]
        linarith [show -2 * z 0 - (3 / 2) * δ ≤ tianSeparationFun δ z from
          le_max_of_le_right (le_max_left _ _)]⟩
  have hcomb : (1 / 2 : ℝ) • vec2 2 0 + (1 / 2 : ℝ) • vec2 (-2) 0 = 0 := by
    ext i; fin_cases i <;> simp [vec2_zero, vec2_one]
  exact subset_closure <| hcomb ▸ convex_convexHull ℝ (clarkeGradBall (tianSeparationFun δ) δ 0)
    (subset_convexHull ℝ _ hg1) (subset_convexHull ℝ _ hg2) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)

/-- Uniform lower bound: every `g ∈ clarkeGradSet (tianSeparationFun δ) y` on `closedBall 0 δ`
satisfies `2 / √5 ≤ ‖g‖`. -/
theorem norm_ge_of_mem_clarkeGradSet_tianSeparationFun {δ : ℝ} (hδ : 0 < δ)
    {y g : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.closedBall 0 δ)
    (hg : g ∈ clarkeGradSet (tianSeparationFun δ) y) : 2 / Real.sqrt 5 ≤ ‖g‖ := by
  have hsub := (mem_clarkeGradSet_tian_iff δ y g).1 hg
  have hy_sq : y 0 ^ 2 + y 1 ^ 2 ≤ δ ^ 2 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [← norm_sq_eucl2]; exact pow_le_pow_left₀ (norm_nonneg y) hy 2
  have hy1_le : y 1 ≤ δ := (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (y 0)]) hδ.le).2
  set t : ℝ := δ / 10; have ht : 0 < t := by positivity
  have hfrom_dir (d : EuclideanSpace ℝ (Fin 2)) (hd_norm : ‖d‖ ^ 2 = 5)
      (hdec : tianSeparationFun δ (y + t • d) ≤ tianSeparationFun δ y - 2 * t) :
      2 / Real.sqrt 5 ≤ ‖g‖ := by
    have hst := hsub (y + t • d); rw [add_sub_cancel_left, real_inner_smul_right] at hst
    have hcs : -⟪g, d⟫ ≤ ‖g‖ * ‖d‖ := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      ((by nlinarith : (2 : ℝ) ≤ -⟪g, d⟫).trans hcs) 2
    rw [mul_pow, hd_norm] at hsq
    have hdiv : (2 / Real.sqrt 5) ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; linarith
    exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg g)).2
  have hb1 : 2 * y 0 - (3 / 2) * δ ≤ tianSeparationFun δ y := le_max_left _ _
  have hb2 : -2 * y 0 - (3 / 2) * δ ≤ tianSeparationFun δ y :=
    le_max_of_le_right (le_max_left _ _)
  have hb3 : -y 1 ≤ tianSeparationFun δ y := le_max_of_le_right (le_max_right _ _)
  rcases le_total 0 (y 0) with hy0 | hy0
  · refine hfrom_dir (vec2 (-1) 2) (by rw [norm_sq_eucl2, vec2_zero, vec2_one]; norm_num) ?_
    rw [tianSeparationFun_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, max_le_iff]
    exact ⟨by linarith, by simp only [t] at *; linarith, by linarith⟩
  · refine hfrom_dir (vec2 1 2) (by rw [norm_sq_eucl2, vec2_zero, vec2_one]; norm_num) ?_
    rw [tianSeparationFun_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, max_le_iff]
    exact ⟨by simp only [t] at *; linarith, by linarith, by linarith⟩

/-- **Strict separation of Goldstein and Clarke approximate stationarity**: for every `δ > 0` and
`ε > 0`, there exists a convex globally Lipschitz function `f : EuclideanSpace ℝ (Fin 2) → ℝ` such
that `0` is `(δ, 0)`-approximate Goldstein stationary yet not `(δ, ε)`-approximate Clarke
stationary. -/
theorem exists_goldstein_not_clarke_stationary {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (K : ℝ≥0),
      ConvexOn ℝ Set.univ f ∧ LipschitzWith K f ∧
      IsApproxGoldsteinStationary f δ 0 0 ∧ ¬ IsApproxClarkeStationary f δ ε 0 := by
  let c : ℝ := 2 * ε; have hc : 0 < c := by positivity
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := c • tianSeparationFun δ
  have hf_lip : LipschitzWith (Real.toNNReal c * 2) f := by
    have hmul : LipschitzWith (Real.toNNReal c) (fun r : ℝ ↦ c * r) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [Real.coe_toNNReal c hc.le, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos hc]
    exact hmul.comp (lipschitzWith_tianSeparationFun δ)
  have hfloc (y : EuclideanSpace ℝ (Fin 2)) :
      VariationalAnalysis.IsLocallyLipschitzAt (tianSeparationFun δ) y :=
    ⟨2, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Set.univ, Filter.univ_mem, (lipschitzWith_tianSeparationFun δ).lipschitzOnWith⟩⟩
  refine ⟨f, Real.toNNReal c * 2, (convexOn_tianSeparationFun δ).smul hc.le, hf_lip, ?_, ?_⟩
  · refine ⟨0, ?_, by simp⟩
    have hball : clarkeGradBall f δ 0 = c • clarkeGradBall (tianSeparationFun δ) δ 0 := by
      ext g; simp only [mem_clarkeGradBall_iff, Set.mem_smul_set]
      exact ⟨fun ⟨y, hy, hg⟩ ↦ let ⟨v, hv, hvg⟩ := clarkeGradSet_smul (hfloc y) c ▸ hg
          ⟨v, ⟨y, hy, hv⟩, hvg⟩,
        fun ⟨v, ⟨y, hy, hv⟩, hvg⟩ ↦ ⟨y, hy, clarkeGradSet_smul (hfloc y) c ▸ ⟨v, hv, hvg⟩⟩⟩
    have hgold : goldsteinSubdiff f δ 0 = c • goldsteinSubdiff (tianSeparationFun δ) δ 0 := by
      rw [goldsteinSubdiff_def, goldsteinSubdiff_def, hball, convexHull_smul,
        show c • convexHull ℝ (clarkeGradBall (tianSeparationFun δ) δ 0) =
          (Homeomorph.smulOfNeZero c hc.ne') ''
            convexHull ℝ (clarkeGradBall (tianSeparationFun δ) δ 0) from rfl,
        ← Homeomorph.image_closure]; rfl
    rw [hgold]; exact ⟨0, zero_mem_goldsteinSubdiff_tianSeparationFun hδ, smul_zero c⟩
  · rintro ⟨y, hy, g, hg, hgn⟩
    rcases (clarkeGradSet_smul (hfloc y) c ▸ hg) with ⟨v, hv, rfl⟩
    have hv_ge := norm_ge_of_mem_clarkeGradSet_tianSeparationFun hδ hy hv
    have hsqrt5 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hge_half : (2 / 3 : ℝ) < 2 / Real.sqrt 5 :=
      div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.2 (by norm_num)) hsqrt5
    rw [norm_smul, Real.norm_of_nonneg hc.le] at hgn; simp only [c] at hgn; nlinarith

end Witnesses

end NonsmoothOptimization
