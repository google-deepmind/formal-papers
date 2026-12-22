/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Minimax.DanskinEnvelope
import TauCeti.Analysis.Convex.Strong

/-!
# Composite Fenchel Dual Regularity, Primal Recovery, and Subspace-Invariant Fast Gradient Methods

Hilbert-space Fenchel duality, KKT recovery, subspace-invariant Nesterov constant-momentum fast
gradient methods, primal-space adjoint dual iterations, and isometric null-space parametrizations
for `μ`-strongly convex `L`-smooth optimization under linear equality constraints `A x = 0`.

## Main declarations

* Conjugate & composite dual: `fenchelConjReal`, `constrainedConjReal`, `dualPrimalMap`,
  `hasLipschitzGrad_fenchelConjReal`, `strongConvexOn_fenchelConjReal`, `compositeDualObj`,
  `compositeDualGrad`, `hasLipschitzGrad_compositeDualObj`, `strongConvexOn_compositeDualObj`,
  `existsUnique_isMinOn_compositeDualObj`, `primal_kkt_of_compositeDualGrad_zero`,
  `sub_primal_le_two_mul_of_norm_compositeDualGrad_le`, `norm_compositeDualGrad_sq_le_two_mul_sub`.
* Subspace FGM & adjoint method: `DualFGMState`, `dualFGMInit`, `dualFGMExtrap`, `dualFGMStep`,
  `dualFGMIter`, `dualFGMIter_sub_le`, `dualFGMIter_sub_le_norm_sq`,
  `norm_dualFGMIter_cur_le_two_mul`, `adjointDualStep`, `adjointDualIter`, `adjointDualIter_cur_eq`,
  `adjointDualIter_dual_sub_le`, `adjointDualIter_primal_norm_sub_sq_le`.
* Null-space parametrization & sharpness: `reducedObj`, `strongConvexOn_reducedObj`,
  `hasLipschitzGrad_reducedObj`, `constrainedConjReal_range_eq_fenchelConjReal_reducedObj`,
  `fenchelConjReal_reducedObj_eq_constrainedConjReal_range`,
  `not_hasLipschitzGrad_one_reducedObj_two_mul`, `not_strongConvexOn_one_reducedObj_half_mul`,
  `exists_singular_compositeDual_subspace_witness`.

## References

* Alexander Rogozin, Demyan Yarmoshik, Ksenia Kopylova, Alexander Gasnikov, *Decentralized
  Strongly-Convex Optimization with Affine Constraints: Primal and Dual Approaches*,
  arXiv:2207.04555 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open PaperLib.Optimization.FirstOrder
  (baillon_haddad_of_hasGradientAt strongConvexOn_iff_inner_sub_le_of_hasGradientAt)
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### 1. Legendre–Fenchel Conjugate Oracle, Composite Dual Regularity, and Primal Recovery -/

section ConjugateDefs
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
/-- Real-valued Legendre–Fenchel conjugate `F^*(q) = sSup (Set.range fun x ↦ ⟪q, x⟫_ℝ - F x)`. -/
def fenchelConjReal (F : X → ℝ) (q : X) : ℝ := sSup (Set.range fun x : X ↦ ⟪q, x⟫_ℝ - F x)

theorem fenchelConjReal_def (F : X → ℝ) (q : X) :
    fenchelConjReal F q = sSup (Set.range fun x : X ↦ ⟪q, x⟫_ℝ - F x) := rfl

/-- Bridge to `TauCeti.fenchelConjugate` when `x ↦ ⟪q, x⟫_ℝ - F x` is bounded above. -/
theorem coe_fenchelConjReal_eq_fenchelConjugate {F : X → ℝ} {q : X}
    (hbdd : BddAbove (Set.range fun x : X ↦ ⟪q, x⟫_ℝ - F x)) :
    (fenchelConjReal F q : EReal) =
      TauCeti.fenchelConjugate (innerₗ X) (fun x ↦ (F x : EReal)) q := by
  rw [fenchelConjReal_def, TauCeti.fenchelConjugate_apply]
  simp_rw [show ∀ x : X, ((innerₗ X x q : EReal) - (F x : EReal)) =
    ((⟪q, x⟫_ℝ - F x : ℝ) : EReal) from fun x ↦ by
      rw [innerₗ_apply_apply, real_inner_comm q x, ← EReal.coe_sub]]
  refine le_antisymm ?_ (iSup_le fun x ↦ EReal.coe_le_coe_iff.2 (le_csSup hbdd (mem_range_self x)))
  have hz0 := le_iSup (fun x : X ↦ ((⟪q, x⟫_ℝ - F x : ℝ) : EReal)) 0
  have hle := le_iSup (fun z : X ↦ ((⟪q, z⟫_ℝ - F z : ℝ) : EReal))
  generalize hz : (⨆ x : X, ((⟪q, x⟫_ℝ - F x : ℝ) : EReal)) = z at hz0 hle ⊢
  induction z with
  | bot => exact absurd (le_bot_iff.1 hz0) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe r => exact EReal.coe_le_coe_iff.2 <|
      csSup_le (range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ EReal.coe_le_coe_iff.1 (hle x)

/-- Constrained Legendre–Fenchel conjugate `F^*_K(v) = sSup ((fun x ↦ ⟪v, x⟫_ℝ - F x) '' K)`. -/
def constrainedConjReal (F : X → ℝ) (K : Set X) (v : X) : ℝ :=
  sSup ((fun x : X ↦ ⟪v, x⟫_ℝ - F x) '' K)

theorem constrainedConjReal_def (F : X → ℝ) (K : Set X) (v : X) :
    constrainedConjReal F K v = sSup ((fun x : X ↦ ⟪v, x⟫_ℝ - F x) '' K) := rfl

/-- Over `Set.univ`, `constrainedConjReal` coincides with `fenchelConjReal`. -/
@[simp, grind =] theorem constrainedConjReal_univ (F : X → ℝ) (v : X) :
    constrainedConjReal F Set.univ v = fenchelConjReal F v := by
  rw [constrainedConjReal_def, fenchelConjReal_def, Set.image_univ]

@[simp, grind =] theorem constrainedConjReal_empty (F : X → ℝ) (v : X) :
    constrainedConjReal F ∅ v = 0 := by
  rw [constrainedConjReal_def, Set.image_empty, Real.sSup_empty]

/-- Primal recovery map `x^*(q)` selecting a global maximizer of `z ↦ ⟪q, z⟫_ℝ - F z` on `univ`. -/
def dualPrimalMap (F : X → ℝ) (q : X) : X := by
  classical exact let P := fun x : X ↦ IsMaxOn (fun z ↦ ⟪q, z⟫_ℝ - F z) Set.univ x
    if h : ∃ x, P x then Classical.choose h else 0

theorem dualPrimalMap_def (F : X → ℝ) (q : X) : dualPrimalMap F q = (by classical
  exact let P := fun x : X ↦ IsMaxOn (fun z ↦ ⟪q, z⟫_ℝ - F z) Set.univ x
    if h : ∃ x, P x then Classical.choose h else 0) := rfl
end ConjugateDefs

section PrivateHelpers
private lemma strongConvexOn_convexOn_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {μ : ℝ} {f : E → ℝ} (hf : StrongConvexOn s μ f) (hμ : 0 ≤ μ) :
    ConvexOn ℝ s f := ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
  have hnn : 0 ≤ a * b * (μ / 2 * ‖x - y‖ ^ 2) := by positivity
  have hle := hf.2 hx hy ha hb hab; simp only [smul_eq_mul] at hle ⊢; linarith⟩

private lemma strongConcaveOn_inner_sub {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {μ : ℝ} {F : X → ℝ} (hconv : StrongConvexOn Set.univ μ F) (q : X) :
    StrongConcaveOn Set.univ μ (fun x : X ↦ ⟪q, x⟫_ℝ - F x) := by
  rw [strongConcaveOn_iff_strongConvexOn_neg]
  refine ⟨convex_univ, fun x hx y hy _ _ ha hb hab ↦ ?_⟩
  have hF := hconv.2 hx hy ha hb hab
  simp only [Pi.neg_apply, smul_eq_mul, inner_add_right, real_inner_smul_right] at hF ⊢; linarith

private lemma hasFDerivAt_inner_sub {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {F : X → ℝ} {gx x : X} (hd : HasFDerivAt F (innerSL ℝ gx) x) (q : X) :
    HasFDerivAt (fun z : X ↦ ⟪q, z⟫_ℝ - F z) (innerSL ℝ (q - gx)) x :=
  (((innerSL ℝ q).hasFDerivAt).sub hd).congr_fderiv (by ext v; simp)

private lemma isMaxOn_neg_iff_isMinOn {α : Type*} {s : Set α} {f : α → ℝ} {x : α} :
    IsMaxOn (-f) s x ↔ IsMinOn f s x :=
  ⟨fun h _ hy ↦ neg_le_neg_iff.1 (h hy), fun h _ hy ↦ neg_le_neg (h hy)⟩

private lemma norm_le_sqrt_mul_of_sq_le {LA a b : ℝ} (hLA0 : 0 ≤ LA) (hb : 0 ≤ b)
    (hsq : a ^ 2 ≤ LA * b ^ 2) : a ≤ Real.sqrt LA * b := by
  have hrhs_sq : (Real.sqrt LA * b) ^ 2 = LA * b ^ 2 := by rw [mul_pow, Real.sq_sqrt hLA0]
  nlinarith [mul_nonneg (Real.sqrt_nonneg LA) hb]

private lemma adjoint_norm_le_sqrt_mul {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : X →L[ℝ] Y} {AT : Y →L[ℝ] X} {LA : ℝ}
    (hLA0 : 0 ≤ LA) (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2) (y : Y) : ‖AT y‖ ≤ Real.sqrt LA * ‖y‖ := by
  by_cases h0 : AT y = 0
  · rw [h0, norm_zero]; exact mul_nonneg (Real.sqrt_nonneg LA) (norm_nonneg y)
  · have hA := norm_le_sqrt_mul_of_sq_le hLA0 (norm_nonneg _) (hLA (AT y))
    have hin : ‖AT y‖ ^ 2 ≤ ‖A (AT y)‖ * ‖y‖ := by
      rw [← real_inner_self_eq_norm_sq, ← hadj (AT y) y]; exact real_inner_le_norm _ _
    have h1 := mul_le_mul_of_nonneg_right hA (norm_nonneg y)
    exact le_of_mul_le_mul_right (by nlinarith : ‖AT y‖ * ‖AT y‖ ≤ (Real.sqrt LA * ‖y‖) * ‖AT y‖)
      (norm_pos_iff.2 h0)
end PrivateHelpers

section ConjugateRegularity
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {μ L : ℝ} {F : X → ℝ} {g : X → X}
/-- `dualPrimalMap F q` globally maximizes `x ↦ ⟪q, x⟫_ℝ - F x` on `Set.univ`. -/
theorem isMaxOn_dualPrimalMap (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (q : X) :
    IsMaxOn (fun x ↦ ⟪q, x⟫_ℝ - F x) Set.univ (dualPrimalMap F q) := by
  classical
  obtain ⟨u, ⟨_, humax⟩, _⟩ := existsUnique_isMaxOn_of_strongConcaveOn (univ_nonempty (α := X))
    isClosed_univ ((innerSL ℝ q).continuous.sub hsmooth.continuous).continuousOn
    (strongConcaveOn_inner_sub hconv q) hμ
  have hex : ∃ x : X, IsMaxOn (fun z ↦ ⟪q, z⟫_ℝ - F z) Set.univ x := ⟨u, humax⟩
  have heq : dualPrimalMap F q = Classical.choose hex := by
    simp only [dualPrimalMap_def, hex, ↓reduceDIte]
  rw [heq]; exact Classical.choose_spec hex

/-- Unique-maximizer characterization `IsMaxOn (fun z ↦ ⟪q, z⟫_ℝ - F z) Set.univ x ↔ x = x^*(q)`. -/
theorem isMaxOn_iff_eq_dualPrimalMap (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (q x : X) :
    IsMaxOn (fun z ↦ ⟪q, z⟫_ℝ - F z) Set.univ x ↔ x = dualPrimalMap F q := by
  obtain ⟨u, _, huniq⟩ := existsUnique_isMaxOn_of_strongConcaveOn (univ_nonempty (α := X))
    isClosed_univ ((innerSL ℝ q).continuous.sub hsmooth.continuous).continuousOn
    (strongConcaveOn_inner_sub hconv q) hμ
  have hdp : dualPrimalMap F q = u :=
    huniq _ ⟨mem_univ _, isMaxOn_dualPrimalMap hμ hconv hsmooth q⟩
  exact ⟨fun hx ↦ (huniq x ⟨mem_univ x, hx⟩).trans hdp.symm,
    fun hx ↦ hx ▸ isMaxOn_dualPrimalMap hμ hconv hsmooth q⟩

/-- First-order gradient inversion (right inverse): `g (dualPrimalMap F q) = q`. -/
theorem grad_dualPrimalMap (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (q : X) : g (dualPrimalMap F q) = q := by
  have hconc : ConcaveOn ℝ Set.univ (fun z : X ↦ ⟪q, z⟫_ℝ - F z) := by
    simpa using (strongConvexOn_convexOn_of_nonneg
      (strongConcaveOn_iff_strongConvexOn_neg.1 (strongConcaveOn_inner_sub hconv q)) hμ.le).neg
  exact (sub_eq_zero.1 ((isMaxOn_univ_iff_grad_eq_zero_of_concaveOn hconc
    (hasFDerivAt_inner_sub (hsmooth.hasFDerivAt (dualPrimalMap F q)) q)).1
    (isMaxOn_dualPrimalMap hμ hconv hsmooth q))).symm

/-- First-order gradient inversion (left inverse): `dualPrimalMap F (g x) = x`. -/
theorem dualPrimalMap_grad (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (x : X) : dualPrimalMap F (g x) = x := by
  symm; rw [← isMaxOn_iff_eq_dualPrimalMap hμ hconv hsmooth (g x) x]
  have hconc : ConcaveOn ℝ Set.univ (fun z : X ↦ ⟪g x, z⟫_ℝ - F z) := by
    simpa using (strongConvexOn_convexOn_of_nonneg
      (strongConcaveOn_iff_strongConvexOn_neg.1 (strongConcaveOn_inner_sub hconv (g x))) hμ.le).neg
  exact (isMaxOn_univ_iff_grad_eq_zero_of_concaveOn hconc
    (hasFDerivAt_inner_sub (hsmooth.hasFDerivAt x) (g x))).2 (sub_self (g x))

/-- Exact attainment of `fenchelConjReal F q` at `dualPrimalMap F q`. -/
theorem fenchelConjReal_eq_eval_dualPrimalMap (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (q : X) :
    fenchelConjReal F q = ⟪q, dualPrimalMap F q⟫_ℝ - F (dualPrimalMap F q) := by
  rw [fenchelConjReal_def, ← Set.image_univ]
  exact sSup_image_eq_of_isMaxOn (mem_univ _) (isMaxOn_dualPrimalMap hμ hconv hsmooth q)

/-- Smoothness of `fenchelConjReal F`: `(1 / μ)`-Lipschitz gradient `dualPrimalMap F`. -/
theorem hasLipschitzGrad_fenchelConjReal (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) :
    TauCeti.HasLipschitzGrad (1 / μ) (fenchelConjReal F) (dualPrimalMap F) := by
  have hlip : ∀ q₁ q₂ : X, ‖dualPrimalMap F q₁ - dualPrimalMap F q₂‖ ≤ (1 / μ) * ‖q₁ - q₂‖ := by
    intro q₁ q₂; set x₁ := dualPrimalMap F q₁; set x₂ := dualPrimalMap F q₂
    by_cases h0 : x₁ = x₂
    · simp only [h0, sub_self, norm_zero]; positivity
    · have h1 := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x₁) x₂
      have h2 := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x₂) x₁
      rw [grad_dualPrimalMap hμ hconv hsmooth q₁, norm_sub_rev x₂ x₁] at h1
      rw [grad_dualPrimalMap hμ hconv hsmooth q₂] at h2
      have hdiff : ⟪q₁, x₂ - x₁⟫_ℝ + ⟪q₂, x₁ - x₂⟫_ℝ = -⟪q₁ - q₂, x₁ - x₂⟫_ℝ := by
        rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, inner_sub_left]; ring
      have hcs : μ * ‖x₁ - x₂‖ * ‖x₁ - x₂‖ ≤ ‖q₁ - q₂‖ * ‖x₁ - x₂‖ := by
        simpa only [sq, mul_assoc] using (by linarith : μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪q₁ - q₂, x₁ - x₂⟫_ℝ)
          |>.trans (real_inner_le_norm (q₁ - q₂) (x₁ - x₂))
      rw [one_div_mul_eq_div, le_div_iff₀' hμ]
      exact le_of_mul_le_mul_right hcs (norm_pos_iff.2 (sub_ne_zero.2 h0))
  have hcont : Continuous (dualPrimalMap F) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (1 / μ)) fun q₁ q₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (1 / μ) (by positivity)]
      exact hlip q₁ q₂).continuous
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨by positivity, fun q₀ ↦ ?_, hlip⟩
  let φ : X → X → ℝ := fun q x ↦ ⟪q, x⟫_ℝ - F x
  have hφ : ∀ p : X × X, HasFDerivAt (fun q ↦ φ q p.2) (innerSL ℝ p.2) p.1 := fun p ↦ by
    have hlin := (innerSL ℝ p.2).hasFDerivAt (x := p.1)
    rw [show (innerSL ℝ p.2 : X → ℝ) = fun q ↦ ⟪q, p.2⟫_ℝ from
      funext fun q ↦ real_inner_comm q p.2] at hlin
    simpa only [φ, sub_zero] using hlin.sub_const (F p.2)
  have hdanskin := hasFDerivAt_sSup_innerSL_of_isMaxOn (C := Set.univ) (φ := φ)
    (gx := fun _ x ↦ x) (u := dualPrimalMap F) (x₀ := q₀)
    (Eventually.of_forall fun q ↦ ⟨mem_univ _, isMaxOn_dualPrimalMap hμ hconv hsmooth q⟩)
    hcont.continuousAt (Eventually.of_forall hφ) continuous_snd.continuousAt
  rwa [show (fun q ↦ sSup ((φ q) '' Set.univ)) = fenchelConjReal F from
    funext fun q ↦ by rw [Set.image_univ, fenchelConjReal_def]] at hdanskin

/-- Strong convexity `(1 / L)` of `fenchelConjReal F` on `Set.univ` for `0 < μ ≤ L`. -/
theorem strongConvexOn_fenchelConjReal (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g) :
    StrongConvexOn Set.univ (1 / L) (fenchelConjReal F) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hconj_sm := hasLipschitzGrad_fenchelConjReal hμ hconv hsmooth
  have hgF : ∀ x : X, HasGradientAt F (g x) x := fun x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.2 (hsmooth.hasFDerivAt x)
  have hgConj : ∀ q ∈ (Set.univ : Set X),
      HasGradientAt (fenchelConjReal F) (dualPrimalMap F q) q := fun q _ ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.2 (hconj_sm.hasFDerivAt q)
  have hglip : LipschitzWith (Real.toNNReal L) g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le]; exact hsmooth.lipschitz x y
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ hgConj]; intro q₁ _ q₂ _
  have hbh := baillon_haddad_of_hasGradientAt (strongConvexOn_convexOn_of_nonneg hconv hμ.le)
    hgF hglip (dualPrimalMap F q₁) (dualPrimalMap F q₂)
  rw [Real.coe_toNNReal L hL.le, grad_dualPrimalMap hμ hconv hsmooth q₁,
    grad_dualPrimalMap hμ hconv hsmooth q₂, real_inner_comm _ (q₂ - q₁)] at hbh
  rwa [one_div_mul_eq_div, div_le_iff₀' hL]
end ConjugateRegularity

section CompositeDualDefs
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
/-- Composite Fenchel dual objective `Φ(y) = F^*(AT y)`. -/
def compositeDualObj (F : X → ℝ) (AT : Y →L[ℝ] X) (y : Y) : ℝ := fenchelConjReal F (AT y)

theorem compositeDualObj_def (F : X → ℝ) (AT : Y →L[ℝ] X) (y : Y) :
    compositeDualObj F AT y = fenchelConjReal F (AT y) := rfl

@[simp, grind =] theorem compositeDualObj_zero (F : X → ℝ) (AT : Y →L[ℝ] X) :
    compositeDualObj F AT 0 = fenchelConjReal F 0 := by rw [compositeDualObj_def, map_zero]

/-- Saddle variational representation `compositeDualObj F AT y = sSup_x (-F x + ⟪y, A x⟫_ℝ)`. -/
theorem compositeDualObj_eq_sSup (F : X → ℝ) {A : X →L[ℝ] Y} {AT : Y →L[ℝ] X}
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (y : Y) :
    compositeDualObj F AT y = sSup (Set.range fun x : X ↦ -F x + ⟪y, A x⟫_ℝ) := by
  rw [compositeDualObj_def, fenchelConjReal_def]; congr 2; funext x
  rw [real_inner_comm x (AT y), ← hadj x y, real_inner_comm y (A x)]; ring

/-- Composite dual gradient map `∇Φ(y) = A (dualPrimalMap F (AT y))`. -/
def compositeDualGrad (F : X → ℝ) (A : X →L[ℝ] Y) (AT : Y →L[ℝ] X) (y : Y) : Y :=
  A (dualPrimalMap F (AT y))

theorem compositeDualGrad_def (F : X → ℝ) (A : X →L[ℝ] Y) (AT : Y →L[ℝ] X) (y : Y) :
    compositeDualGrad F A AT y = A (dualPrimalMap F (AT y)) := rfl

@[simp, grind =] theorem compositeDualGrad_zero_left (F : X → ℝ) (AT : Y →L[ℝ] X) (y : Y) :
    compositeDualGrad F (0 : X →L[ℝ] Y) AT y = 0 := by simp [compositeDualGrad_def]

/-- Primal residual identity `A (dualPrimalMap F (AT y)) = compositeDualGrad F A AT y`. -/
theorem apply_dualPrimalMap_eq_compositeDualGrad (F : X → ℝ) (A : X →L[ℝ] Y) (AT : Y →L[ℝ] X)
    (y : Y) : A (dualPrimalMap F (AT y)) = compositeDualGrad F A AT y := rfl

/-- Any dual-gradient norm bound `‖compositeDualGrad F A AT y‖ ≤ ε` bounds primal infeasibility. -/
theorem norm_apply_dualPrimalMap_le {F : X → ℝ} {A : X →L[ℝ] Y} {AT : Y →L[ℝ] X} {y : Y} {ε : ℝ}
    (h : ‖compositeDualGrad F A AT y‖ ≤ ε) : ‖A (dualPrimalMap F (AT y))‖ ≤ ε := h

/-- Cauchy–Schwarz bound `⟪y, ∇Φ(y)⟫_ℝ ≤ ‖y‖ * ‖compositeDualGrad F A AT y‖`. -/
theorem inner_compositeDualGrad_le_norm_mul (F : X → ℝ) (A : X →L[ℝ] Y) (AT : Y →L[ℝ] X) (y : Y) :
    ⟪y, compositeDualGrad F A AT y⟫_ℝ ≤ ‖y‖ * ‖compositeDualGrad F A AT y‖ :=
  real_inner_le_norm y (compositeDualGrad F A AT y)

private lemma inner_AT_dualPrimalMap (F : X → ℝ) {A : X →L[ℝ] Y} {AT : Y →L[ℝ] X}
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (z w : Y) :
    ⟪AT z, dualPrimalMap F (AT w)⟫_ℝ = ⟪z, compositeDualGrad F A AT w⟫_ℝ := by
  rw [real_inner_comm _ (AT z), ← hadj _ z, real_inner_comm z, compositeDualGrad_def]
end CompositeDualDefs

section CompositeDualRegularity
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {μ L μA LA Ry ε : ℝ} {F : X → ℝ} {g : X → X} {A : X →L[ℝ] Y} {AT : Y →L[ℝ] X}
  {S : Submodule ℝ Y} {yStar y : Y}
/-- Smoothness `(LA / μ)` of `compositeDualObj F AT` with gradient `compositeDualGrad F A AT`. -/
theorem hasLipschitzGrad_compositeDualObj (hμ : 0 < μ) (hLA0 : 0 ≤ LA)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2) :
    TauCeti.HasLipschitzGrad (LA / μ) (compositeDualObj F AT) (compositeDualGrad F A AT) := by
  have hconj := hasLipschitzGrad_fenchelConjReal hμ hconv hsmooth
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨div_nonneg hLA0 hμ.le, fun z ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · refine ((hconj.hasFDerivAt (AT z)).comp z AT.hasFDerivAt).congr_fderiv ?_
    ext h; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, compositeDualGrad_def]
    exact (hadj (dualPrimalMap F (AT z)) h).symm
  · rw [compositeDualGrad_def, compositeDualGrad_def, ← map_sub]
    set u := dualPrimalMap F (AT y₁) - dualPrimalMap F (AT y₂)
    have hAu := norm_le_sqrt_mul_of_sq_le hLA0 (norm_nonneg _) (hLA u)
    have hu : ‖u‖ ≤ (1 / μ) * ‖AT (y₁ - y₂)‖ := by
      simpa only [map_sub, u] using hconj.lipschitz (AT y₁) (AT y₂)
    have hAT := adjoint_norm_le_sqrt_mul hLA0 hadj hLA (y₁ - y₂)
    have h1 := hAu.trans (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left hAT (by positivity))) (Real.sqrt_nonneg LA))
    have hroot : Real.sqrt LA * Real.sqrt LA = LA := by simpa only [sq] using Real.sq_sqrt hLA0
    exact h1.trans_eq (by rw [show Real.sqrt LA * ((1 / μ) * (Real.sqrt LA * ‖y₁ - y₂‖)) =
      (Real.sqrt LA * Real.sqrt LA) * (1 / μ) * ‖y₁ - y₂‖ by ring, hroot]; ring)

/-- Restricted `(μA / L)`-strong convexity of `compositeDualObj F AT` on `S : Submodule ℝ Y`. -/
theorem strongConvexOn_compositeDualObj (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hμA : ∀ y ∈ S, μA * ‖y‖ ^ 2 ≤ ‖AT y‖ ^ 2) :
    StrongConvexOn (S : Set Y) (μA / L) (compositeDualObj F AT) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hsc := strongConvexOn_fenchelConjReal hμ hμL hconv hsmooth
  refine ⟨S.convex, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hstep := hsc.2 (mem_univ (AT y₁)) (mem_univ (AT y₂)) ha hb hab
  have hAT_lb : (μA / L) * ‖y₁ - y₂‖ ^ 2 ≤ (1 / L) * ‖AT y₁ - AT y₂‖ ^ 2 := by
    rw [← map_sub]; simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left (hμA (y₁ - y₂) (S.sub_mem hy₁ hy₂)) (by positivity : 0 ≤ 1 / L)
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  simp only [compositeDualObj_def, map_add, map_smul, smul_eq_mul] at hstep ⊢; nlinarith

/-- Any minimizer `yStar ∈ S` of `compositeDualObj F AT` on `S` satisfies `∇Φ(yStar) = 0`. -/
theorem compositeDualGrad_eq_zero_of_isMinOn (hμ : 0 < μ) (hLA0 : 0 ≤ LA)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2)
    (hrange : LinearMap.range A.toLinearMap ≤ S) (hyStar : yStar ∈ S)
    (hmin : IsMinOn (compositeDualObj F AT) (S : Set Y) yStar) :
    compositeDualGrad F A AT yStar = 0 := by
  have hd_sm := hasLipschitzGrad_compositeDualObj hμ hLA0 hconv hsmooth hadj hLA
  have hd_neg : HasFDerivAt (-compositeDualObj F AT)
      (innerSL ℝ (-compositeDualGrad F A AT yStar)) yStar := by
    simpa only [map_neg] using (hd_sm.hasFDerivAt yStar).neg
  have hle := inner_sub_nonpos_of_isMaxOn S.convex (isMaxOn_neg_iff_isMinOn.2 hmin) hyStar hd_neg
    (yStar - compositeDualGrad F A AT yStar)
    (S.sub_mem hyStar (hrange ⟨dualPrimalMap F (AT yStar), rfl⟩))
  rw [sub_sub_cancel_left, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq] at hle
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg (compositeDualGrad F A AT yStar)])

/-- Any stationary point `compositeDualGrad F A AT yStar = 0` globally minimizes `Φ` on `univ`. -/
theorem isMinOn_univ_compositeDualObj (hμ : 0 < μ) (hμL : μ ≤ L) (hLA0 : 0 ≤ LA)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2)
    (hgrad0 : compositeDualGrad F A AT yStar = 0) :
    IsMinOn (compositeDualObj F AT) Set.univ yStar := by
  have hL : 0 < L := hμ.trans_le hμL
  have hsc0 : StrongConvexOn Set.univ 0 (compositeDualObj F AT) := by
    rw [strongConvexOn_iff_convex, show (fun z ↦ compositeDualObj F AT z - 0 / 2 * ‖z‖ ^ 2) =
      compositeDualObj F AT from funext fun z ↦ by ring]
    exact (strongConvexOn_convexOn_of_nonneg
      (strongConvexOn_fenchelConjReal hμ hμL hconv hsmooth) (by positivity)).comp_linearMap
      AT.toLinearMap
  have hd_sm := hasLipschitzGrad_compositeDualObj hμ hLA0 hconv hsmooth hadj hLA
  intro z hz
  have h1 := hsc0.add_add_le_of_hasFDerivWithinAt (mem_univ yStar) hz
    (hd_sm.hasFDerivAt yStar).hasFDerivWithinAt
  simp only [innerSL_apply_apply, hgrad0, inner_zero_left, zero_div, zero_mul, add_zero] at h1
  exact h1

/-- Primal KKT optimality, strong duality, and primal-dual quadratic growth at `x^*(AT yStar)`. -/
theorem primal_kkt_of_compositeDualGrad_zero (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    (hgrad0 : compositeDualGrad F A AT yStar = 0) :
    let xStar := dualPrimalMap F (AT yStar)
    A xStar = 0 ∧ g xStar = AT yStar ∧ F xStar = -compositeDualObj F AT yStar ∧
      IsMinOn F {x : X | A x = 0} xStar ∧
      (∀ x : X, A x = 0 → (μ / 2) * ‖x - xStar‖ ^ 2 ≤ F x - F xStar) ∧
      (∀ y : Y, (μ / 2) * ‖dualPrimalMap F (AT y) - xStar‖ ^ 2 ≤
        compositeDualObj F AT y - compositeDualObj F AT yStar) := by
  dsimp only; set xStar := dualPrimalMap F (AT yStar)
  have hAx : A xStar = 0 := hgrad0
  have hgx : g xStar = AT yStar := grad_dualPrimalMap hμ hconv hsmooth (AT yStar)
  have hdual_star : compositeDualObj F AT yStar = -F xStar := by
    rw [compositeDualObj_def, fenchelConjReal_eq_eval_dualPrimalMap hμ hconv hsmooth (AT yStar),
      inner_AT_dualPrimalMap F hadj yStar yStar, hgrad0, inner_zero_right, zero_sub]
  have hker_grow : ∀ x : X, A x = 0 → (μ / 2) * ‖x - xStar‖ ^ 2 ≤ F x - F xStar := fun x hx ↦ by
    have htan := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar) x
    rw [hgx, real_inner_comm (x - xStar) (AT yStar), ← hadj (x - xStar) yStar, map_sub, hx, hAx,
      sub_self, inner_zero_left, add_zero] at htan; linarith
  refine ⟨hAx, hgx, by linarith, fun x hx ↦ by
    have := hker_grow x hx; have : 0 ≤ (μ / 2) * ‖x - xStar‖ ^ 2 := by positivity
    change F xStar ≤ F x; linarith, hker_grow, fun z ↦ ?_⟩
  set xz := dualPrimalMap F (AT z)
  have htan := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xz) xStar
  rw [grad_dualPrimalMap hμ hconv hsmooth (AT z), norm_sub_rev xStar xz, inner_sub_right,
    inner_AT_dualPrimalMap F hadj z yStar, hgrad0, inner_zero_right, zero_sub] at htan
  rw [compositeDualObj_def]
  linarith [fenchelConjReal_eq_eval_dualPrimalMap hμ hconv hsmooth (AT z)]

/-- Unique primal optimality of `dualPrimalMap F (AT yStar)` on `{x : X | A x = 0}`. -/
theorem existsUnique_isMinOn_ker_of_compositeDualGrad_zero (hμ : 0 < μ)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hgrad0 : compositeDualGrad F A AT yStar = 0) :
    ∃! x : X, x ∈ {z : X | A z = 0} ∧ IsMinOn F {z : X | A z = 0} x := by
  obtain ⟨hAx, _, _, hmin, hgrow, _⟩ :=
    primal_kkt_of_compositeDualGrad_zero hμ hconv hsmooth hadj hgrad0
  refine ⟨dualPrimalMap F (AT yStar), ⟨hAx, hmin⟩, fun x ⟨hxA, hxmin⟩ ↦ ?_⟩
  have hg1 := hgrow x hxA; have hle : F x ≤ F (dualPrimalMap F (AT yStar)) := hxmin hAx
  have hsq : ‖x - dualPrimalMap F (AT yStar)‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - dualPrimalMap F (AT yStar))]))

/-- Lower primal suboptimality bound from dual stationarity `compositeDualGrad F A AT yStar = 0`. -/
theorem neg_norm_mul_le_sub_primal (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    (hgrad0 : compositeDualGrad F A AT yStar = 0) (y : Y) :
    -‖yStar‖ * ‖compositeDualGrad F A AT y‖ ≤
      F (dualPrimalMap F (AT y)) - F (dualPrimalMap F (AT yStar)) := by
  have hmax := isMaxOn_dualPrimalMap hμ hconv hsmooth (AT yStar) (mem_univ (dualPrimalMap F (AT y)))
  change ⟪AT yStar, dualPrimalMap F (AT y)⟫_ℝ - F (dualPrimalMap F (AT y)) ≤
    ⟪AT yStar, dualPrimalMap F (AT yStar)⟫_ℝ - F (dualPrimalMap F (AT yStar)) at hmax
  rw [inner_AT_dualPrimalMap F hadj yStar y, inner_AT_dualPrimalMap F hadj yStar yStar, hgrad0,
    inner_zero_right] at hmax
  linarith [(abs_le.1 (abs_real_inner_le_norm yStar (compositeDualGrad F A AT y))).1]

/-- Upper primal suboptimality bound `F(x(y)) - F(x^*) ≤ ⟪y, compositeDualGrad F A AT y⟫_ℝ`. -/
theorem sub_primal_le_inner_compositeDualGrad (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    (hgrad0 : compositeDualGrad F A AT yStar = 0) (y : Y) :
    F (dualPrimalMap F (AT y)) - F (dualPrimalMap F (AT yStar)) ≤
      ⟪y, compositeDualGrad F A AT y⟫_ℝ := by
  have hmax := isMaxOn_dualPrimalMap hμ hconv hsmooth (AT y) (mem_univ (dualPrimalMap F (AT yStar)))
  change ⟪AT y, dualPrimalMap F (AT yStar)⟫_ℝ - F (dualPrimalMap F (AT yStar)) ≤
    ⟪AT y, dualPrimalMap F (AT y)⟫_ℝ - F (dualPrimalMap F (AT y)) at hmax
  rw [inner_AT_dualPrimalMap F hadj y yStar, hgrad0, inner_zero_right,
    inner_AT_dualPrimalMap F hadj y y] at hmax; linarith

private lemma sub_primal_le_norm_mul (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    (hgrad0 : compositeDualGrad F A AT yStar = 0) (y : Y) :
    F (dualPrimalMap F (AT y)) - F (dualPrimalMap F (AT yStar)) ≤
      ‖y‖ * ‖compositeDualGrad F A AT y‖ :=
  (sub_primal_le_inner_compositeDualGrad hμ hconv hsmooth hadj hgrad0 y).trans
    (inner_compositeDualGrad_le_norm_mul F A AT y)

/-- Primal suboptimality `≤ 2 * ε` when `0 < Ry`, `‖y‖ ≤ 2 * Ry`, and `‖∇Φ(y)‖ ≤ ε / Ry`. -/
theorem sub_primal_le_two_mul_of_norm_compositeDualGrad_le (hμ : 0 < μ)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hgrad0 : compositeDualGrad F A AT yStar = 0)
    (hRy : 0 < Ry) (hy : ‖y‖ ≤ 2 * Ry) (hg_le : ‖compositeDualGrad F A AT y‖ ≤ ε / Ry) :
    F (dualPrimalMap F (AT y)) - F (dualPrimalMap F (AT yStar)) ≤ 2 * ε :=
  (sub_primal_le_norm_mul hμ hconv hsmooth hadj hgrad0 y).trans <|
    (mul_le_mul hy hg_le (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hRy.ne'])

/-- Sharpened `ε` primal suboptimality bound when `‖y‖ ≤ 2 * Ry` and `‖∇Φ(y)‖ ≤ ε / (2 * Ry)`. -/
theorem sub_primal_le_of_norm_compositeDualGrad_le_div_two (hμ : 0 < μ)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hgrad0 : compositeDualGrad F A AT yStar = 0)
    (hRy : 0 < Ry) (hy : ‖y‖ ≤ 2 * Ry) (hg_le : ‖compositeDualGrad F A AT y‖ ≤ ε / (2 * Ry)) :
    F (dualPrimalMap F (AT y)) - F (dualPrimalMap F (AT yStar)) ≤ ε :=
  (sub_primal_le_norm_mul hμ hconv hsmooth hadj hgrad0 y).trans <|
    (mul_le_mul hy hg_le (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hRy.ne'])

/-- Sharpened `ε` primal suboptimality bound when `‖y‖ ≤ Ry` and `‖∇Φ(y)‖ ≤ ε / Ry`. -/
theorem sub_primal_le_of_norm_le_of_norm_compositeDualGrad_le (hμ : 0 < μ)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hgrad0 : compositeDualGrad F A AT yStar = 0)
    (hRy : 0 < Ry) (hy : ‖y‖ ≤ Ry) (hg_le : ‖compositeDualGrad F A AT y‖ ≤ ε / Ry) :
    F (dualPrimalMap F (AT y)) - F (dualPrimalMap F (AT yStar)) ≤ ε :=
  (sub_primal_le_norm_mul hμ hconv hsmooth hadj hgrad0 y).trans <|
    (mul_le_mul hy hg_le (norm_nonneg _) hRy.le).trans_eq (mul_div_cancel₀ ε hRy.ne')

/-- Dual gradient-to-gap bound from `(LA / μ)`-smoothness at a global dual minimizer `yStar`. -/
theorem norm_compositeDualGrad_sq_le_two_mul_sub (hμ : 0 < μ) (hLA0 : 0 ≤ LA)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2)
    (hmin : IsMinOn (compositeDualObj F AT) Set.univ yStar) (y : Y) :
    ‖compositeDualGrad F A AT y‖ ^ 2 ≤
      2 * (LA / μ) * (compositeDualObj F AT y - compositeDualObj F AT yStar) :=
  (hasLipschitzGrad_compositeDualObj hμ hLA0 hconv hsmooth hadj
    hLA).norm_grad_sq_le_two_mul_sub_of_isMin hmin y
end CompositeDualRegularity

section CompleteDualMinimizer
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {μ L μA LA : ℝ} {F : X → ℝ} {g : X → X} {A : X →L[ℝ] Y} {AT : Y →L[ℝ] X} {S : Submodule ℝ Y}
/-- Unique dual minimizer `yStar ∈ S` of `compositeDualObj F AT` on closed `S : Submodule ℝ Y`. -/
theorem existsUnique_isMinOn_compositeDualObj (hμ : 0 < μ) (hμL : μ ≤ L) (hμA_pos : 0 < μA)
    (hμALA : μA ≤ LA) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2) (hSclosed : IsClosed (S : Set Y))
    (hμA : ∀ y ∈ S, μA * ‖y‖ ^ 2 ≤ ‖AT y‖ ^ 2) :
    ∃! yStar : Y, yStar ∈ S ∧ IsMinOn (compositeDualObj F AT) (S : Set Y) yStar := by
  have hd_sm := hasLipschitzGrad_compositeDualObj hμ (hμA_pos.le.trans hμALA) hconv hsmooth hadj hLA
  have hd_sc := strongConvexOn_compositeDualObj hμ hμL hconv hsmooth hμA
  have hconc : StrongConcaveOn (S : Set Y) (μA / L) (-compositeDualObj F AT) :=
    strongConcaveOn_iff_strongConvexOn_neg.2 (by simpa only [neg_neg] using hd_sc)
  obtain ⟨u, ⟨huS, hmax⟩, huniq⟩ := existsUnique_isMaxOn_of_strongConcaveOn ⟨0, S.zero_mem⟩
    hSclosed hd_sm.continuous.neg.continuousOn hconc (div_pos hμA_pos (hμ.trans_le hμL))
  exact ⟨u, ⟨huS, isMaxOn_neg_iff_isMinOn.1 hmax⟩,
    fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, isMaxOn_neg_iff_isMinOn.2 hy2⟩⟩
end CompleteDualMinimizer

/-! ### 2. Subspace-Invariant Nesterov Constant-Momentum FGM and Adjoint Iteration -/

section DualFGMDefs
/-- Two-point state `(y^k, y^{k-1})` for constant-momentum fast gradient iterations. -/
@[ext] structure DualFGMState (Y : Type*) where
  /-- Current iterate `y^k`. -/
  cur : Y
  /-- Previous iterate `y^{k-1}`. -/
  prev : Y

/-- Canonical stationary initialization `(y0, y0)` with `y^{-1} = y^0 = y0`. -/
def dualFGMInit {Y : Type*} (y0 : Y) : DualFGMState Y := ⟨y0, y0⟩

theorem dualFGMInit_def {Y : Type*} (y0 : Y) : dualFGMInit y0 = ⟨y0, y0⟩ := rfl

@[simp, grind =] theorem dualFGMInit_cur {Y : Type*} (y0 : Y) : (dualFGMInit y0).cur = y0 := rfl

@[simp, grind =] theorem dualFGMInit_prev {Y : Type*} (y0 : Y) : (dualFGMInit y0).prev = y0 := rfl
section ModuleState
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
/-- Nesterov constant-momentum extrapolation `w = s.cur + β • (s.cur - s.prev)`. -/
def dualFGMExtrap (β : ℝ) (s : DualFGMState Y) : Y := s.cur + β • (s.cur - s.prev)

theorem dualFGMExtrap_def (β : ℝ) (s : DualFGMState Y) :
    dualFGMExtrap β s = s.cur + β • (s.cur - s.prev) := rfl

@[simp, grind =] theorem dualFGMExtrap_init (β : ℝ) (y0 : Y) :
    dualFGMExtrap β (dualFGMInit y0) = y0 := by simp [dualFGMExtrap_def]

/-- One step of the constant-momentum fast gradient method. -/
def dualFGMStep (η β : ℝ) (grad : Y → Y) (s : DualFGMState Y) : DualFGMState Y :=
  let w := dualFGMExtrap β s; ⟨w - η • grad w, s.cur⟩

theorem dualFGMStep_def (η β : ℝ) (grad : Y → Y) (s : DualFGMState Y) :
    dualFGMStep η β grad s = (let w := dualFGMExtrap β s; ⟨w - η • grad w, s.cur⟩) := rfl

@[simp, grind =] theorem dualFGMStep_cur (η β : ℝ) (grad : Y → Y) (s : DualFGMState Y) :
    (dualFGMStep η β grad s).cur = dualFGMExtrap β s - η • grad (dualFGMExtrap β s) := rfl

@[simp, grind =] theorem dualFGMStep_prev (η β : ℝ) (grad : Y → Y) (s : DualFGMState Y) :
    (dualFGMStep η β grad s).prev = s.cur := rfl

/-- Iterated constant-momentum fast gradient sequence starting from `dualFGMInit y0`. -/
def dualFGMIter (η β : ℝ) (grad : Y → Y) (y0 : Y) : ℕ → DualFGMState Y
  | 0 => dualFGMInit y0
  | k + 1 => dualFGMStep η β grad (dualFGMIter η β grad y0 k)

@[simp, grind =] theorem dualFGMIter_zero (η β : ℝ) (grad : Y → Y) (y0 : Y) :
    dualFGMIter η β grad y0 0 = dualFGMInit y0 := rfl

@[simp, grind =] theorem dualFGMIter_succ (η β : ℝ) (grad : Y → Y) (y0 : Y) (k : ℕ) :
    dualFGMIter η β grad y0 (k + 1) = dualFGMStep η β grad (dualFGMIter η β grad y0 k) := rfl

private def dualFGMAux (q μΦ η β : ℝ) (grad : Y → Y) (y0 : Y) : ℕ → Y
  | 0 => y0
  | k + 1 => let w := dualFGMExtrap β (dualFGMIter η β grad y0 k)
      (1 - q) • dualFGMAux q μΦ η β grad y0 k + q • w - (q / μΦ) • grad w
end ModuleState
end DualFGMDefs

section SubspaceNesterovConvergence
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {S : Submodule ℝ Y} {Φ : Y → ℝ} {grad : Y → Y} {μΦ MΦ η β Ry : ℝ} {yStar y0 : Y}
private def dualFGMPotential (Φ : Y → ℝ) (yStar : Y) (q μΦ η β : ℝ) (grad : Y → Y) (y0 : Y)
    (k : ℕ) : ℝ := Φ (dualFGMIter η β grad y0 k).cur - Φ yStar +
  (μΦ / 2) * ‖dualFGMAux q μΦ η β grad y0 k - yStar‖ ^ 2

/-- For `0 < μΦ < MΦ`, the inverse square-root condition ratio `q = √(μΦ / MΦ)` lies in `(0, 1)`. -/
theorem sqrt_div_mem_Ioo (hμΦ : 0 < μΦ) (hμM : μΦ < MΦ) :
    Real.sqrt (μΦ / MΦ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hMΦ : 0 < MΦ := hμΦ.trans hμM
  have hdiv_pos : 0 < μΦ / MΦ := div_pos hμΦ hMΦ
  have hdiv_lt : μΦ / MΦ < 1 := (div_lt_one hMΦ).2 hμM
  have hsq : Real.sqrt (μΦ / MΦ) ^ 2 = μΦ / MΦ := Real.sq_sqrt hdiv_pos.le
  exact ⟨Real.sqrt_pos.2 hdiv_pos, by nlinarith [Real.sqrt_nonneg (μΦ / MΦ)]⟩

/-- For `q ∈ (0, 1)`, Nesterov's constant momentum `β = (1 - q) / (1 + q)` lies in `(0, 1)`. -/
theorem nesterovMomentum_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - q) / (1 + q) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos (sub_pos.2 hq.2) (by linarith [hq.1]),
    (div_lt_one (by linarith [hq.1])).2 (by linarith [hq.1])⟩

private lemma dualFGMIter_mem_pair (hgradS : ∀ y ∈ S, grad y ∈ S) (hy0 : y0 ∈ S) :
    ∀ k : ℕ, (dualFGMIter η β grad y0 k).cur ∈ S ∧ (dualFGMIter η β grad y0 k).prev ∈ S
  | 0 => ⟨hy0, hy0⟩
  | k + 1 => by
    obtain ⟨hcur, hprev⟩ := dualFGMIter_mem_pair hgradS hy0 k
    have hw := S.add_mem hcur (S.smul_mem β (S.sub_mem hcur hprev))
    exact ⟨S.sub_mem hw (S.smul_mem η (hgradS _ hw)), hcur⟩

/-- Subspace invariance of `(dualFGMIter η β grad y0 k).cur`. -/
theorem dualFGMIter_cur_mem (hgradS : ∀ y ∈ S, grad y ∈ S) (hy0 : y0 ∈ S) (k : ℕ) :
    (dualFGMIter η β grad y0 k).cur ∈ S := (dualFGMIter_mem_pair hgradS hy0 k).1

/-- Subspace invariance of `(dualFGMIter η β grad y0 k).prev`. -/
theorem dualFGMIter_prev_mem (hgradS : ∀ y ∈ S, grad y ∈ S) (hy0 : y0 ∈ S) (k : ℕ) :
    (dualFGMIter η β grad y0 k).prev ∈ S := (dualFGMIter_mem_pair hgradS hy0 k).2

/-- Subspace invariance of `dualFGMExtrap β (dualFGMIter η β grad y0 k)`. -/
theorem dualFGMExtrap_iter_mem (hgradS : ∀ y ∈ S, grad y ∈ S) (hy0 : y0 ∈ S) (k : ℕ) :
    dualFGMExtrap β (dualFGMIter η β grad y0 k) ∈ S := by
  obtain ⟨hcur, hprev⟩ := dualFGMIter_mem_pair hgradS hy0 k
  exact S.add_mem hcur (S.smul_mem β (S.sub_mem hcur hprev))

private lemma one_add_smul_dualFGMExtrap_iter (hμΦ : 0 < μΦ) (hμM : μΦ < MΦ) (grad : Y → Y)
    (y0 : Y) : let q := Real.sqrt (μΦ / MΦ); let β := (1 - q) / (1 + q); let η := 1 / MΦ
    ∀ k : ℕ, (1 + q) • dualFGMExtrap β (dualFGMIter η β grad y0 k) =
      (dualFGMIter η β grad y0 k).cur + q • dualFGMAux q μΦ η β grad y0 k := by
  intro q β η; have hMΦ : 0 < MΦ := hμΦ.trans hμM
  have h1q : 1 + q ≠ 0 := by linarith [(sqrt_div_mem_Ioo hμΦ hμM).1]
  have hq_sq : q ^ 2 = μΦ / MΦ := Real.sq_sqrt (div_nonneg hμΦ.le hMΦ.le)
  have hstep_id : η + q * (q / μΦ) = 2 * η := by
    rw [show q * (q / μΦ) = q ^ 2 / μΦ by ring, hq_sq]; dsimp only [η]
    field_simp [hμΦ.ne', hMΦ.ne']; ring
  have hbeta1 : (1 + q) * (1 + β) = 2 := by dsimp only [β]; field_simp [h1q]; ring
  have hbeta2 : (1 + q) * β = 1 - q := by dsimp only [β]; field_simp [h1q]
  intro k; induction k with
  | zero => simp only [dualFGMIter_zero, dualFGMExtrap_init, dualFGMInit_cur, dualFGMAux]; module
  | succ k ih =>
    set sk := dualFGMIter η β grad y0 k; set wk := dualFGMExtrap β sk
    set vk := dualFGMAux q μΦ η β grad y0 k
    have hqv : q • vk = (1 + q) • wk - sk.cur := eq_sub_of_add_eq' ih.symm
    have hrhs : (dualFGMIter η β grad y0 (k + 1)).cur +
        q • dualFGMAux q μΦ η β grad y0 (k + 1) =
        (2 : ℝ) • (wk - η • grad wk) - (1 - q) • sk.cur := by
      change (wk - η • grad wk) + q • ((1 - q) • vk + q • wk - (q / μΦ) • grad wk) =
        (2 : ℝ) • (wk - η • grad wk) - (1 - q) • sk.cur
      rw [smul_sub, smul_add, show q • ((1 - q) • vk) = (1 - q) • (q • vk) by module, hqv,
        smul_smul, ← sq, smul_sub (2 : ℝ) wk (η • grad wk), smul_smul (2 : ℝ) η (grad wk),
        ← hstep_id]; module
    have hlhs : (1 + q) • dualFGMExtrap β (dualFGMIter η β grad y0 (k + 1)) =
        (2 : ℝ) • (wk - η • grad wk) - (1 - q) • sk.cur := by
      set ynext := wk - η • grad wk
      change (1 + q) • (ynext + β • (ynext - sk.cur)) = (2 : ℝ) • ynext - (1 - q) • sk.cur
      have hcomb : ynext + β • (ynext - sk.cur) = (1 + β) • ynext - β • sk.cur := by
        rw [add_smul, one_smul, smul_sub]; abel
      rw [hcomb, smul_sub, smul_smul, smul_smul, hbeta1, hbeta2]
    exact hlhs.trans hrhs.symm

private lemma norm_convex_comb_sq_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b : Y) :
    ‖(1 - q) • a + q • b‖ ^ 2 ≤ (1 - q) * ‖a‖ ^ 2 + q * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real ((1 - q) • a) (q • b); have h2 := norm_sub_sq_real a b
  rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (sub_nonneg.2 hq1), Real.norm_of_nonneg hq0, mul_pow, mul_pow] at h1
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) hq0) (sq_nonneg ‖a - b‖)]

private lemma half_mul_norm_sub_sq_le_sub_of_grad_eq_zero
    (hsmooth : TauCeti.HasLipschitzGrad MΦ Φ grad) (hconv : StrongConvexOn (S : Set Y) μΦ Φ)
    (hyStar : yStar ∈ S) (hgrad0 : grad yStar = 0) {y : Y} (hy : y ∈ S) :
    (μΦ / 2) * ‖y - yStar‖ ^ 2 ≤ Φ y - Φ yStar := by
  have h1 := hconv.add_add_le_of_hasFDerivWithinAt hyStar hy
    (hsmooth.hasFDerivAt yStar).hasFDerivWithinAt
  simp only [innerSL_apply_apply, hgrad0, inner_zero_left, add_zero] at h1; linarith

/-- **Linear convergence of subspace-invariant Nesterov constant-momentum FGM** (potential form):
`Φ y^k - Φ y^* ≤ (1 - q) ^ k * (Φ y0 - Φ y^* + (μΦ / 2) * ‖y0 - y^*‖ ^ 2)`. -/
theorem dualFGMIter_sub_le (hμΦ : 0 < μΦ) (hμM : μΦ < MΦ)
    (hsmooth : TauCeti.HasLipschitzGrad MΦ Φ grad) (hconv : StrongConvexOn (S : Set Y) μΦ Φ)
    (hgradS : ∀ y ∈ S, grad y ∈ S) (hyStar : yStar ∈ S) (hy0 : y0 ∈ S) (k : ℕ) :
    let q := Real.sqrt (μΦ / MΦ); let β := (1 - q) / (1 + q); let η := 1 / MΦ
    Φ (dualFGMIter η β grad y0 k).cur - Φ yStar ≤
      (1 - q) ^ k * (Φ y0 - Φ yStar + (μΦ / 2) * ‖y0 - yStar‖ ^ 2) := by
  intro q β η; have hMΦ : 0 < MΦ := hμΦ.trans hμM; have hqIoo := sqrt_div_mem_Ioo hμΦ hμM
  have hq0 : 0 ≤ q := hqIoo.1.le; have hq1 : q ≤ 1 := hqIoo.2.le
  have hq_sq : q ^ 2 = μΦ / MΦ := Real.sq_sqrt (div_nonneg hμΦ.le hMΦ.le)
  have hstep : ∀ n : ℕ, dualFGMPotential Φ yStar q μΦ η β grad y0 (n + 1) ≤
      (1 - q) * dualFGMPotential Φ yStar q μΦ η β grad y0 n := fun n ↦ by
    set sn := dualFGMIter η β grad y0 n; set yn := sn.cur; set wn := dualFGMExtrap β sn
    set vn := dualFGMAux q μΦ η β grad y0 n; set ynext := (dualFGMIter η β grad y0 (n + 1)).cur
    set vnext := dualFGMAux q μΦ η β grad y0 (n + 1)
    have hynS : yn ∈ S := dualFGMIter_cur_mem hgradS hy0 n
    have hwnS : wn ∈ S := dualFGMExtrap_iter_mem hgradS hy0 n
    have hdesc : Φ ynext ≤ Φ wn - (1 / (2 * MΦ)) * ‖grad wn‖ ^ 2 := by
      have h1 := hsmooth.apply_le_add_inner_add_div_norm_sq wn ynext
      have hdiff : ynext - wn = -((1 / MΦ) • grad wn) := by
        change (wn - η • grad wn) - wn = -((1 / MΦ) • grad wn); dsimp only [η]; abel
      rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / MΦ), real_inner_self_eq_norm_sq] at h1
      linarith [show -(1 / MΦ * ‖grad wn‖ ^ 2) + MΦ / 2 * (1 / MΦ * ‖grad wn‖) ^ 2 =
        -(1 / (2 * MΦ)) * ‖grad wn‖ ^ 2 by field_simp [hMΦ.ne']; ring]
    have htan_yn : Φ wn ≤ Φ yn + ⟪grad wn, wn - yn⟫_ℝ := by
      have h1 := hconv.add_add_le_of_hasFDerivWithinAt hwnS hynS
        (hsmooth.hasFDerivAt wn).hasFDerivWithinAt
      simp only [innerSL_apply_apply] at h1
      rw [show yn - wn = -(wn - yn) by abel, inner_neg_right] at h1
      linarith [show 0 ≤ μΦ / 2 * ‖-(wn - yn)‖ ^ 2 by positivity]
    have htan_star : Φ wn ≤ Φ yStar + ⟪grad wn, wn - yStar⟫_ℝ - (μΦ / 2) * ‖wn - yStar‖ ^ 2 := by
      have h1 := hconv.add_add_le_of_hasFDerivWithinAt hwnS hyStar
        (hsmooth.hasFDerivAt wn).hasFDerivWithinAt
      simp only [innerSL_apply_apply] at h1
      rw [show yStar - wn = -(wn - yStar) by abel, inner_neg_right, norm_neg] at h1; linarith
    set un : Y := (1 - q) • (vn - yStar) + q • (wn - yStar)
    have hun_eq : (1 - q) • (wn - yn) + q • (wn - yStar) = q • un := by
      have hcoup := one_add_smul_dualFGMExtrap_iter hμΦ hμM grad y0 n
      change (1 + q) • wn = yn + q • vn at hcoup; dsimp only [un]
      rw [eq_sub_of_add_eq hcoup.symm]; module
    have hcomb_wn : Φ wn - Φ yStar ≤
        (1 - q) * (Φ yn - Φ yStar) + q * ⟪grad wn, un⟫_ℝ - (q * μΦ / 2) * ‖wn - yStar‖ ^ 2 := by
      have hsum := add_le_add
        (mul_le_mul_of_nonneg_left (sub_le_sub_right htan_yn (Φ yStar)) (sub_nonneg.2 hq1))
        (mul_le_mul_of_nonneg_left (sub_le_sub_right htan_star (Φ yStar)) hq0)
      have hin : (1 - q) * ⟪grad wn, wn - yn⟫_ℝ + q * ⟪grad wn, wn - yStar⟫_ℝ =
          q * ⟪grad wn, un⟫_ℝ := by
        rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hun_eq,
          real_inner_smul_right]
      linarith
    have hvnext_sub : vnext - yStar = un - (q / μΦ) • grad wn := by
      change ((1 - q) • vn + q • wn - (q / μΦ) • grad wn) - yStar = un - (q / μΦ) • grad wn
      dsimp only [un]; module
    have hv_exp : (μΦ / 2) * ‖vnext - yStar‖ ^ 2 ≤
        (1 - q) * ((μΦ / 2) * ‖vn - yStar‖ ^ 2) + (q * μΦ / 2) * ‖wn - yStar‖ ^ 2 -
          q * ⟪grad wn, un⟫_ℝ + (1 / (2 * MΦ)) * ‖grad wn‖ ^ 2 := by
      rw [hvnext_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_nonneg hq0 hμΦ.le),
        real_inner_smul_right, real_inner_comm (grad wn) un]
      have hun_bd := mul_le_mul_of_nonneg_left
        (norm_convex_comb_sq_le hq0 hq1 (vn - yStar) (wn - yStar)) (by positivity : 0 ≤ μΦ / 2)
      change (μΦ / 2) * ‖un‖ ^ 2 ≤ _ at hun_bd
      have hcoef1 : (μΦ / 2) * (2 * (q / μΦ * ⟪grad wn, un⟫_ℝ)) = q * ⟪grad wn, un⟫_ℝ := by
        field_simp [hμΦ.ne']
      have hcoef2 : (μΦ / 2) * (q / μΦ * ‖grad wn‖) ^ 2 = (1 / (2 * MΦ)) * ‖grad wn‖ ^ 2 := by
        rw [show (μΦ / 2) * (q / μΦ * ‖grad wn‖) ^ 2 = (q ^ 2 / (2 * μΦ)) * ‖grad wn‖ ^ 2 by
          field_simp [hμΦ.ne'], hq_sq]; field_simp [hμΦ.ne', hMΦ.ne']
      linarith
    change Φ ynext - Φ yStar + (μΦ / 2) * ‖vnext - yStar‖ ^ 2 ≤
      (1 - q) * (Φ yn - Φ yStar + (μΦ / 2) * ‖vn - yStar‖ ^ 2); linarith
  have hpot_le : ∀ n : ℕ, dualFGMPotential Φ yStar q μΦ η β grad y0 n ≤
      (1 - q) ^ n * dualFGMPotential Φ yStar q μΦ η β grad y0 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (hstep n).trans ((mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hq1)).trans_eq ?_)
      rw [← mul_assoc, ← pow_succ']
  have hk := hpot_le k
  dsimp only [dualFGMPotential, dualFGMIter_zero, dualFGMInit_cur, dualFGMAux] at hk
  linarith [show 0 ≤ (μΦ / 2) * ‖dualFGMAux q μΦ η β grad y0 k - yStar‖ ^ 2 by positivity]

/-- **Linear convergence of subspace-invariant Nesterov constant-momentum FGM** (squared-distance
form): `Φ y^k - Φ y^* ≤ (1 - q) ^ k * ((MΦ + μΦ) / 2 * ‖y0 - y^*‖ ^ 2)`. -/
theorem dualFGMIter_sub_le_norm_sq (hμΦ : 0 < μΦ) (hμM : μΦ < MΦ)
    (hsmooth : TauCeti.HasLipschitzGrad MΦ Φ grad) (hconv : StrongConvexOn (S : Set Y) μΦ Φ)
    (hgradS : ∀ y ∈ S, grad y ∈ S) (hyStar : yStar ∈ S) (hgrad0 : grad yStar = 0) (hy0 : y0 ∈ S)
    (k : ℕ) : let q := Real.sqrt (μΦ / MΦ); let β := (1 - q) / (1 + q); let η := 1 / MΦ
    Φ (dualFGMIter η β grad y0 k).cur - Φ yStar ≤
      (1 - q) ^ k * ((MΦ + μΦ) / 2 * ‖y0 - yStar‖ ^ 2) := by
  intro q β η; have hbase := dualFGMIter_sub_le hμΦ hμM hsmooth hconv hgradS hyStar hy0 k
  have hsm0 : Φ y0 - Φ yStar ≤ MΦ / 2 * ‖y0 - yStar‖ ^ 2 := by
    have h := hsmooth.apply_le_add_inner_add_div_norm_sq yStar y0
    rw [hgrad0, inner_zero_left, add_zero] at h; linarith
  have h1q_pow : 0 ≤ (1 - q) ^ k := pow_nonneg (sub_nonneg.2 (sqrt_div_mem_Ioo hμΦ hμM).2.le) k
  exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith) h1q_pow)

/-- Iterate quadratic growth `(μΦ / 2) * ‖y^k - y^*‖ ^ 2 ≤ Φ(y^k) - Φ(y^*)` along `dualFGMIter`. -/
theorem half_mul_norm_dualFGMIter_sub_sq_le (hsmooth : TauCeti.HasLipschitzGrad MΦ Φ grad)
    (hconv : StrongConvexOn (S : Set Y) μΦ Φ) (hgradS : ∀ y ∈ S, grad y ∈ S)
    (hyStar : yStar ∈ S) (hgrad0 : grad yStar = 0) (hy0 : y0 ∈ S) (k : ℕ) :
    (μΦ / 2) * ‖(dualFGMIter η β grad y0 k).cur - yStar‖ ^ 2 ≤
      Φ (dualFGMIter η β grad y0 k).cur - Φ yStar :=
  half_mul_norm_sub_sq_le_sub_of_grad_eq_zero hsmooth hconv hyStar hgrad0
    (dualFGMIter_cur_mem hgradS hy0 k)

/-- Dual-iterate radius bound: `‖yStar‖ ≤ Ry` and `Φ y^k - Φ yStar ≤ (μΦ / 2) * Ry ^ 2` imply
`‖y^k‖ ≤ 2 * Ry`. -/
theorem norm_dualFGMIter_cur_le_two_mul {k : ℕ} (hμΦ : 0 < μΦ)
    (hsmooth : TauCeti.HasLipschitzGrad MΦ Φ grad) (hconv : StrongConvexOn (S : Set Y) μΦ Φ)
    (hgradS : ∀ y ∈ S, grad y ∈ S) (hyStar : yStar ∈ S) (hgrad0 : grad yStar = 0) (hy0 : y0 ∈ S)
    (hRy0 : 0 ≤ Ry) (hyStar_le : ‖yStar‖ ≤ Ry)
    (hgap : Φ (dualFGMIter η β grad y0 k).cur - Φ yStar ≤ (μΦ / 2) * Ry ^ 2) :
    ‖(dualFGMIter η β grad y0 k).cur‖ ≤ 2 * Ry := by
  set yk := (dualFGMIter η β grad y0 k).cur
  have hgrow := (half_mul_norm_dualFGMIter_sub_sq_le hsmooth hconv hgradS hyStar hgrad0 hy0 k).trans
    hgap
  have hsq : ‖yk - yStar‖ ^ 2 ≤ Ry ^ 2 := le_of_mul_le_mul_left hgrow (by positivity : 0 < μΦ / 2)
  have hdist : ‖yk - yStar‖ ≤ Ry := by nlinarith [norm_nonneg (yk - yStar)]
  linarith [show ‖yk‖ ≤ ‖yk - yStar‖ + ‖yStar‖ by
    simpa only [sub_add_cancel] using norm_add_le (yk - yStar) yStar]
end SubspaceNesterovConvergence

section AdjointDualMethod
section AdjointDefs
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
/-- One step of the primal-space adjoint dual fast gradient method. -/
def adjointDualStep (η β : ℝ) (F : X → ℝ) (ATA : X →ₗ[ℝ] X) (s : DualFGMState X) :
    DualFGMState X := let w := dualFGMExtrap β s; ⟨w - η • ATA (dualPrimalMap F w), s.cur⟩

theorem adjointDualStep_def (η β : ℝ) (F : X → ℝ) (ATA : X →ₗ[ℝ] X) (s : DualFGMState X) :
    adjointDualStep η β F ATA s =
      (let w := dualFGMExtrap β s; ⟨w - η • ATA (dualPrimalMap F w), s.cur⟩) := rfl

@[simp, grind =] theorem adjointDualStep_cur (η β : ℝ) (F : X → ℝ) (ATA : X →ₗ[ℝ] X)
    (s : DualFGMState X) : (adjointDualStep η β F ATA s).cur =
      dualFGMExtrap β s - η • ATA (dualPrimalMap F (dualFGMExtrap β s)) := rfl

@[simp, grind =] theorem adjointDualStep_prev (η β : ℝ) (F : X → ℝ) (ATA : X →ₗ[ℝ] X)
    (s : DualFGMState X) : (adjointDualStep η β F ATA s).prev = s.cur := rfl

/-- Iterated primal-space adjoint dual fast gradient sequence initialized at `(p0, p0)`. -/
def adjointDualIter (η β : ℝ) (F : X → ℝ) (ATA : X →ₗ[ℝ] X) (p0 : X) : ℕ → DualFGMState X
  | 0 => dualFGMInit p0
  | k + 1 => adjointDualStep η β F ATA (adjointDualIter η β F ATA p0 k)

@[simp, grind =] theorem adjointDualIter_zero (η β : ℝ) (F : X → ℝ) (ATA : X →ₗ[ℝ] X) (p0 : X) :
    adjointDualIter η β F ATA p0 0 = dualFGMInit p0 := rfl

@[simp, grind =] theorem adjointDualIter_succ (η β : ℝ) (F : X → ℝ) (ATA : X →ₗ[ℝ] X) (p0 : X)
    (k : ℕ) : adjointDualIter η β F ATA p0 (k + 1) =
      adjointDualStep η β F ATA (adjointDualIter η β F ATA p0 k) := rfl
end AdjointDefs

section AdjointIntertwining
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
private lemma adjointDualIter_intertwine (η β : ℝ) (F : X → ℝ) (A : X →L[ℝ] Y) (AT : Y →L[ℝ] X)
    (y0 : Y) : ∀ k : ℕ,
      (adjointDualIter η β F (AT.toLinearMap.comp A.toLinearMap) (AT y0) k).cur =
          AT (dualFGMIter η β (compositeDualGrad F A AT) y0 k).cur ∧
        (adjointDualIter η β F (AT.toLinearMap.comp A.toLinearMap) (AT y0) k).prev =
          AT (dualFGMIter η β (compositeDualGrad F A AT) y0 k).prev
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨hcur, hprev⟩ := adjointDualIter_intertwine η β F A AT y0 k
    have hw : dualFGMExtrap β
        (adjointDualIter η β F (AT.toLinearMap.comp A.toLinearMap) (AT y0) k) =
        AT (dualFGMExtrap β (dualFGMIter η β (compositeDualGrad F A AT) y0 k)) := by
      simp only [dualFGMExtrap_def, hcur, hprev, map_add, map_smul, map_sub]
    refine ⟨?_, hcur⟩
    simp only [adjointDualIter_succ, adjointDualStep_cur, dualFGMIter_succ, dualFGMStep_cur, hw,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, map_sub, map_smul, compositeDualGrad_def]

/-- Exact intertwining between `adjointDualIter` on `X` and `AT ∘ dualFGMIter` on `Y` (`.cur`). -/
theorem adjointDualIter_cur_eq (η β : ℝ) (F : X → ℝ) (A : X →L[ℝ] Y) (AT : Y →L[ℝ] X)
    (y0 : Y) (k : ℕ) : (adjointDualIter η β F (AT.toLinearMap.comp A.toLinearMap) (AT y0) k).cur =
      AT (dualFGMIter η β (compositeDualGrad F A AT) y0 k).cur :=
  (adjointDualIter_intertwine η β F A AT y0 k).1

/-- Exact intertwining between `adjointDualIter` on `X` and `AT ∘ dualFGMIter` on `Y` (`.prev`). -/
theorem adjointDualIter_prev_eq (η β : ℝ) (F : X → ℝ) (A : X →L[ℝ] Y) (AT : Y →L[ℝ] X)
    (y0 : Y) (k : ℕ) : (adjointDualIter η β F (AT.toLinearMap.comp A.toLinearMap) (AT y0) k).prev =
      AT (dualFGMIter η β (compositeDualGrad F A AT) y0 k).prev :=
  (adjointDualIter_intertwine η β F A AT y0 k).2

/-- Range invariance: `(adjointDualIter ... k).cur ∈ LinearMap.range AT.toLinearMap`. -/
theorem adjointDualIter_cur_mem_range (η β : ℝ) (F : X → ℝ) (A : X →L[ℝ] Y) (AT : Y →L[ℝ] X)
    {p0 : X} (hp0 : p0 ∈ LinearMap.range AT.toLinearMap) (k : ℕ) :
    (adjointDualIter η β F (AT.toLinearMap.comp A.toLinearMap) p0 k).cur ∈
      LinearMap.range AT.toLinearMap := by
  obtain ⟨y0, rfl⟩ := hp0; exact ⟨_, (adjointDualIter_cur_eq η β F A AT y0 k).symm⟩

/-- Range invariance: `(adjointDualIter ... k).prev ∈ LinearMap.range AT.toLinearMap`. -/
theorem adjointDualIter_prev_mem_range (η β : ℝ) (F : X → ℝ) (A : X →L[ℝ] Y) (AT : Y →L[ℝ] X)
    {p0 : X} (hp0 : p0 ∈ LinearMap.range AT.toLinearMap) (k : ℕ) :
    (adjointDualIter η β F (AT.toLinearMap.comp A.toLinearMap) p0 k).prev ∈
      LinearMap.range AT.toLinearMap := by
  obtain ⟨y0, rfl⟩ := hp0; exact ⟨_, (adjointDualIter_prev_eq η β F A AT y0 k).symm⟩
end AdjointIntertwining

section AdjointConvergence
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {μ L μA LA : ℝ} {F : X → ℝ} {g : X → X} {A : X →L[ℝ] Y} {AT : Y →L[ℝ] X}
  {S : Submodule ℝ Y} {yStar y0 : Y}
/-- Under `0 < μ ≤ L` and `0 < μA ≤ LA`, `MΦ := 2 * (LA / μ) > μA / L =: μΦ > 0`. -/
theorem adjointDual_rate_bounds (hμ : 0 < μ) (hμL : μ ≤ L) (hμA : 0 < μA) (hμALA : μA ≤ LA) :
    let MΦ := 2 * (LA / μ); let μΦ := μA / L; let q := Real.sqrt (μΦ / MΦ)
    0 < μΦ ∧ μΦ < MΦ ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 - q) / (1 + q) ∈ Set.Ioo (0 : ℝ) 1 := by
  intro MΦ μΦ q; have hL : 0 < L := hμ.trans_le hμL; have hLA : 0 < LA := hμA.trans_le hμALA
  have hμΦ_pos : 0 < μΦ := div_pos hμA hL
  have hle1 : μA / L ≤ LA / L := div_le_div_of_nonneg_right hμALA hL.le
  have hle2 : LA / L ≤ LA / μ := div_le_div_of_nonneg_left hLA.le hμ hμL
  have hLAμ_pos : 0 < LA / μ := div_pos hLA hμ
  have hlt : μΦ < MΦ := by dsimp only [μΦ, MΦ]; linarith
  have hq := sqrt_div_mem_Ioo hμΦ_pos hlt
  exact ⟨hμΦ_pos, hlt, hq, nesterovMomentum_mem_Ioo hq⟩

/-- Linear convergence of the dual objective along `adjointDualIter`. -/
theorem adjointDualIter_dual_sub_le (hμ : 0 < μ) (hμL : μ ≤ L) (hμA_pos : 0 < μA)
    (hμALA : μA ≤ LA) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2) (hrange : LinearMap.range A.toLinearMap ≤ S)
    (hμA : ∀ y ∈ S, μA * ‖y‖ ^ 2 ≤ ‖AT y‖ ^ 2) (hyStar : yStar ∈ S)
    (hgrad0 : compositeDualGrad F A AT yStar = 0) (hy0 : y0 ∈ S) (k : ℕ) :
    let MΦ := 2 * (LA / μ); let μΦ := μA / L; let q := Real.sqrt (μΦ / MΦ)
    let β := (1 - q) / (1 + q); let η := 1 / MΦ
    fenchelConjReal F
        (adjointDualIter η β F (AT.toLinearMap.comp A.toLinearMap) (AT y0) k).cur -
      fenchelConjReal F (AT yStar) ≤ (1 - q) ^ k * ((MΦ + μΦ) / 2 * ‖y0 - yStar‖ ^ 2) := by
  intro MΦ μΦ q β η; obtain ⟨hμΦ_pos, hlt, _, _⟩ := adjointDual_rate_bounds hμ hμL hμA_pos hμALA
  have hLA0 : 0 ≤ LA := hμA_pos.le.trans hμALA
  have hd_sm : TauCeti.HasLipschitzGrad MΦ (compositeDualObj F AT) (compositeDualGrad F A AT) :=
    (hasLipschitzGrad_compositeDualObj hμ hLA0 hconv hsmooth hadj hLA).mono
      (by dsimp only [MΦ]; linarith [div_nonneg hLA0 hμ.le])
  rw [adjointDualIter_cur_eq]
  exact dualFGMIter_sub_le_norm_sq hμΦ_pos hlt hd_sm
    (strongConvexOn_compositeDualObj hμ hμL hconv hsmooth hμA)
    (fun y _ ↦ hrange ⟨dualPrimalMap F (AT y), rfl⟩) hyStar hgrad0 hy0 k

/-- Linear convergence of `x^k := dualPrimalMap F p^k` along `adjointDualIter`. -/
theorem adjointDualIter_primal_norm_sub_sq_le (hμ : 0 < μ) (hμL : μ ≤ L) (hμA_pos : 0 < μA)
    (hμALA : μA ≤ LA) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2) (hrange : LinearMap.range A.toLinearMap ≤ S)
    (hμA : ∀ y ∈ S, μA * ‖y‖ ^ 2 ≤ ‖AT y‖ ^ 2) (hyStar : yStar ∈ S)
    (hgrad0 : compositeDualGrad F A AT yStar = 0) (hy0 : y0 ∈ S) (k : ℕ) :
    let MΦ := 2 * (LA / μ); let μΦ := μA / L; let q := Real.sqrt (μΦ / MΦ)
    let β := (1 - q) / (1 + q); let η := 1 / MΦ
    (μ / 2) * ‖dualPrimalMap F
        (adjointDualIter η β F (AT.toLinearMap.comp A.toLinearMap) (AT y0) k).cur -
      dualPrimalMap F (AT yStar)‖ ^ 2 ≤ (1 - q) ^ k * ((MΦ + μΦ) / 2 * ‖y0 - yStar‖ ^ 2) := by
  intro MΦ μΦ q β η
  obtain ⟨_, _, _, _, _, hpg⟩ := primal_kkt_of_compositeDualGrad_zero hμ hconv hsmooth hadj hgrad0
  have hgrow := hpg (dualFGMIter η β (compositeDualGrad F A AT) y0 k).cur
  rw [compositeDualObj_def, compositeDualObj_def, ← adjointDualIter_cur_eq η β F A AT y0 k] at hgrow
  exact hgrow.trans (adjointDualIter_dual_sub_le hμ hμL hμA_pos hμALA hconv hsmooth hadj hLA hrange
    hμA hyStar hgrad0 hy0 k)
end AdjointConvergence
end AdjointDualMethod

/-! ### 3. Null-Space Isometric Parametrization and Restricted Fenchel Conjugate -/

section NullSpaceParametrization
variable {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
/-- Reduced primal objective `H(t) := F(E t)` along `E : T →L[ℝ] X`. -/
def reducedObj (F : X → ℝ) (E : T →L[ℝ] X) (t : T) : ℝ := F (E t)

theorem reducedObj_def (F : X → ℝ) (E : T →L[ℝ] X) (t : T) : reducedObj F E t = F (E t) := rfl

@[simp, grind =] theorem reducedObj_apply (F : X → ℝ) (E : T →L[ℝ] X) (t : T) :
    reducedObj F E t = F (E t) := rfl

private lemma adjoint_comp_isometry_eq_self {E : T →L[ℝ] X} {ET : X →L[ℝ] T}
    (hisom : ∀ t : T, ‖E t‖ = ‖t‖) (hadj : ∀ t x, ⟪E t, x⟫_ℝ = ⟪t, ET x⟫_ℝ) (s : T) :
    ET (E s) = s := by
  have hpol : ∀ t : T, ⟪E t, E s⟫_ℝ = ⟪t, s⟫_ℝ := fun t ↦ by
    have h1 : ‖E (t + s)‖ ^ 2 = ‖t + s‖ ^ 2 := by rw [hisom]
    have h2 : ‖E (t - s)‖ ^ 2 = ‖t - s‖ ^ 2 := by rw [hisom]
    rw [map_add, norm_add_sq_real, norm_add_sq_real, hisom t, hisom s] at h1
    rw [map_sub, norm_sub_sq_real, norm_sub_sq_real, hisom t, hisom s] at h2; linarith
  have hzero : ⟪ET (E s) - s, ET (E s) - s⟫_ℝ = 0 := by
    rw [inner_sub_right, ← hadj (ET (E s) - s) (E s), hpol (ET (E s) - s), sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hzero)

private lemma norm_adjoint_of_isometry_le {E : T →L[ℝ] X} {ET : X →L[ℝ] T}
    (hisom : ∀ t : T, ‖E t‖ = ‖t‖) (hadj : ∀ t x, ⟪E t, x⟫_ℝ = ⟪t, ET x⟫_ℝ) (x : X) :
    ‖ET x‖ ≤ ‖x‖ := by
  by_cases h0 : ET x = 0
  · rw [h0, norm_zero]; exact norm_nonneg x
  · have hin : ‖ET x‖ * ‖ET x‖ ≤ ‖x‖ * ‖ET x‖ := by
      have hcs := real_inner_le_norm (E (ET x)) x
      rw [hadj (ET x) x, real_inner_self_eq_norm_sq, sq, hisom (ET x), mul_comm ‖ET x‖ ‖x‖] at hcs
      exact hcs
    exact le_of_mul_le_mul_right hin (norm_pos_iff.2 h0)

/-- Preservation of `μ`-strong convexity under an isometric linear parametrization `E`. -/
theorem strongConvexOn_reducedObj {μ : ℝ} {F : X → ℝ} {E : T →L[ℝ] X}
    (hisom : ∀ t : T, ‖E t‖ = ‖t‖) (hconv : StrongConvexOn Set.univ μ F) :
    StrongConvexOn Set.univ μ (reducedObj F E) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have h := hconv.2 (mem_univ (E t₁)) (mem_univ (E t₂)) ha hb hab
  simp only [reducedObj_apply, map_add, map_smul, ← map_sub, hisom (t₁ - t₂)] at h ⊢; exact h

/-- Preservation of `L`-smoothness under an isometric parametrization `E` with adjoint `ET`. -/
theorem hasLipschitzGrad_reducedObj {L : ℝ} {F : X → ℝ} {g : X → X}
    {E : T →L[ℝ] X} {ET : X →L[ℝ] T}
    (hisom : ∀ t : T, ‖E t‖ = ‖t‖) (hadj : ∀ t x, ⟪E t, x⟫_ℝ = ⟪t, ET x⟫_ℝ)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) :
    TauCeti.HasLipschitzGrad L (reducedObj F E) (fun t ↦ ET (g (E t))) := by
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨hsmooth.nonneg, fun t ↦ ?_, fun t₁ t₂ ↦ ?_⟩
  · refine ((hsmooth.hasFDerivAt (E t)).comp t E.hasFDerivAt).congr_fderiv ?_
    ext h; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm (E h) (g (E t)), hadj h (g (E t)), real_inner_comm (ET (g (E t))) h]
  · rw [← map_sub]
    exact (norm_adjoint_of_isometry_le hisom hadj _).trans
      ((hsmooth.lipschitz (E t₁) (E t₂)).trans_eq (by rw [← map_sub, hisom (t₁ - t₂)]))

/-- Constrained-to-reduced conjugate identity `constrainedConjReal F (range E) v = H^*(ET v)`. -/
theorem constrainedConjReal_range_eq_fenchelConjReal_reducedObj (F : X → ℝ)
    {E : T →L[ℝ] X} {ET : X →L[ℝ] T} (hadj : ∀ t x, ⟪E t, x⟫_ℝ = ⟪t, ET x⟫_ℝ) (v : X) :
    constrainedConjReal F (Set.range E) v = fenchelConjReal (reducedObj F E) (ET v) := by
  rw [constrainedConjReal_def, fenchelConjReal_def, ← Set.range_comp]; congr 2; funext t
  simp only [Function.comp_apply, reducedObj_apply]
  rw [real_inner_comm (E t) v, hadj t v, real_inner_comm (ET v) t]

/-- Reduced-to-constrained conjugate identity `H^*(z) = constrainedConjReal F (range E) (E z)`. -/
theorem fenchelConjReal_reducedObj_eq_constrainedConjReal_range (F : X → ℝ)
    {E : T →L[ℝ] X} {ET : X →L[ℝ] T}
    (hisom : ∀ t : T, ‖E t‖ = ‖t‖) (hadj : ∀ t x, ⟪E t, x⟫_ℝ = ⟪t, ET x⟫_ℝ) (z : T) :
    fenchelConjReal (reducedObj F E) z = constrainedConjReal F (Set.range E) (E z) := by
  rw [constrainedConjReal_range_eq_fenchelConjReal_reducedObj F hadj (E z),
    adjoint_comp_isometry_eq_self hisom hadj z]
end NullSpaceParametrization

/-! ### 4. Sharpness Counterexamples and Singular-Subspace Non-Vacuity Witness -/

section SharpnessAndWitnesses
/-- Scalar quadratic `x ↦ x ^ 2 / 2` on `ℝ` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_half_sq_real :
    StrongConvexOn Set.univ (1 : ℝ) (fun x : ℝ ↦ x ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex, show (fun x : ℝ ↦ x ^ 2 / 2 - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ)
    from funext fun x ↦ by rw [Real.norm_eq_abs, sq_abs]; ring]
  exact convexOn_const (0 : ℝ) convex_univ

/-- Scalar quadratic `x ↦ x ^ 2 / 2` on `ℝ` has `1`-Lipschitz gradient `id`. -/
theorem hasLipschitzGrad_half_sq_real :
    TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : ℝ ↦ x ^ 2 / 2) id := by
  have h := TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  rwa [show (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) = fun x : ℝ ↦ x ^ 2 / 2 from
    funext fun x ↦ by rw [Real.norm_eq_abs, sq_abs]] at h

/-- **Smoothness sharpness without isometry**: `E = (2 : ℝ) • id` fails `HasLipschitzGrad 1`. -/
theorem not_hasLipschitzGrad_one_reducedObj_two_mul (gH : ℝ → ℝ) :
    ¬ TauCeti.HasLipschitzGrad (1 : ℝ)
      (reducedObj (fun x : ℝ ↦ x ^ 2 / 2) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) gH := by
  intro h
  have hd_true : ∀ t : ℝ, HasFDerivAt
      (reducedObj (fun x : ℝ ↦ x ^ 2 / 2) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))
      (innerSL ℝ (4 * t)) t := fun t ↦ by
    refine ((hasLipschitzGrad_half_sq_real.hasFDerivAt (2 * t)).comp t
      ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt).congr_fderiv ?_
    ext; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, id_eq, Real.inner_apply, smul_eq_mul]; ring
  have hg_eq : ∀ t : ℝ, gH t = 4 * t := fun t ↦ by
    simpa [Real.inner_apply] using DFunLike.congr_fun ((h.hasFDerivAt t).unique (hd_true t)) 1
  have hlip := h.lipschitz 1 0
  rw [hg_eq 1, hg_eq 0, Real.norm_eq_abs, Real.norm_eq_abs] at hlip; norm_num at hlip

/-- **Strong-convexity sharpness without isometry**: `E = (1 / 2 : ℝ) • id` fails `μ = 1`. -/
theorem not_strongConvexOn_one_reducedObj_half_mul :
    ¬ StrongConvexOn Set.univ (1 : ℝ)
      (reducedObj (fun x : ℝ ↦ x ^ 2 / 2) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) := by
  intro h
  have hmid := h.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [reducedObj_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Real.norm_eq_abs] at hmid; norm_num at hmid

/-- **Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: rank-deficient `A`
(`ker A ≠ {0}`) where `compositeDualObj F A` is `1`-strongly convex on `S` (`¬` on `univ`). -/
theorem exists_singular_compositeDual_subspace_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      StrongConvexOn Set.univ 1 F ∧ TauCeti.HasLipschitzGrad 1 F g ∧
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧ (∀ x, ‖A x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2) ∧
      IsClosed (S : Set (EuclideanSpace ℝ (Fin 2))) ∧ LinearMap.range A.toLinearMap ≤ S ∧
      (∀ y ∈ S, 1 * ‖y‖ ^ 2 ≤ ‖A y‖ ^ 2) ∧ (∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ A v = 0) ∧
      ¬ StrongConvexOn Set.univ 1 (compositeDualObj F A) ∧
      (∃! yStar, yStar ∈ S ∧ IsMinOn (compositeDualObj F A) (S : Set _) yStar) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight e0
      |>.comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hA : ∀ x : EuclideanSpace ℝ (Fin 2), A x = (x 0) • e0 := fun _ ↦ rfl
  have he0 : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, e0]
  have he1 : e1 ≠ 0 := fun h0 ↦ by have h1 : e1 1 = 0 := by simp [h0]
                                   simp [e1] at h1
  have hAe1 : A e1 = 0 := by simp [hA, e1]
  have hadj : ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := fun x y ↦ by
    rw [hA, hA, PiLp.inner_apply, PiLp.inner_apply]; simp [Fin.sum_univ_two, e0, mul_comm]
  have hLA : ∀ x : EuclideanSpace ℝ (Fin 2), ‖A x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 := fun x ↦ by
    rw [hA, norm_smul, mul_pow, he0, mul_one, one_mul, Real.norm_eq_abs, sq_abs,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x 1)]
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.range A.toLinearMap
  have hScl : IsClosed (S : Set (EuclideanSpace ℝ (Fin 2))) := S.isClosed_of_finiteDimensional
  have hμA : ∀ y ∈ S, 1 * ‖y‖ ^ 2 ≤ ‖A y‖ ^ 2 := by
    rintro y ⟨x, rfl⟩; change 1 * ‖A x‖ ^ 2 ≤ ‖A (A x)‖ ^ 2
    rw [show A (A x) = A x by rw [hA, hA]; simp [e0], one_mul]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hFc : StrongConvexOn Set.univ 1 F := by
    rw [strongConvexOn_iff_convex, show (fun x : EuclideanSpace ℝ (Fin 2) ↦ F x - 1 / 2 * ‖x‖ ^ 2) =
      fun _ ↦ (0 : ℝ) from funext fun _ ↦ by dsimp [F]; ring]; exact convexOn_const 0 convex_univ
  have hnsc : ¬ StrongConvexOn Set.univ 1 (compositeDualObj F A) := fun hsc ↦ by
    have h01 := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 2))) (mem_univ e1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hv : ∀ t : ℝ, compositeDualObj F A (t • e1) = fenchelConjReal F 0 := fun t ↦ by
      rw [compositeDualObj_def, map_smul, hAe1, smul_zero]
    rw [show (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • e1 = (1 / 2 : ℝ) • e1
      by simp, hv (1 / 2), show (0 : EuclideanSpace ℝ (Fin 2)) = (0 : ℝ) • e1 by simp, hv 0,
      show e1 = (1 : ℝ) • e1 by simp, hv 1] at h01
    simp only [smul_eq_mul, zero_smul, zero_sub, norm_neg, one_smul] at h01
    linarith [sq_pos_of_pos (norm_pos_iff.2 he1)]
  exact ⟨F, id, A, S, hFc, TauCeti.hasLipschitzGrad_half_norm_sq, hadj, hLA, hScl, le_rfl, hμA,
    ⟨e1, he1, hAe1⟩, hnsc, existsUnique_isMinOn_compositeDualObj zero_lt_one le_rfl zero_lt_one
      le_rfl hFc TauCeti.hasLipschitzGrad_half_norm_sq hadj hLA hScl hμA⟩
end SharpnessAndWitnesses

end Optimization

end
