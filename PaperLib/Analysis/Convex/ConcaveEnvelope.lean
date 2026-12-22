/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConvexEnvelope

/-!
# Concave Envelopes, Negation Duality, and McCormick's Bilinear Envelopes

Coordinate-free API for concave majorants and concave envelopes on real modules, exact negation and
affine-perturbation duality with `Convex.IsConvexMinorantOn` and `Convex.IsConvexEnvelopeOn`, and
McCormick's (1976) convex and concave envelope theorems for the bilinear product `(x, y) ↦ x * y`
on two-dimensional boxes `[Lx, Ux] × [Ly, Uy]`:

1. **General concave majorant & envelope API**: `Convex.IsConcaveMajorantOn` and
   `Convex.IsConcaveEnvelopeOn`, with uniqueness (`eqOn`), self-envelope (`of_concaveOn`),
   nonnegative scaling (`smul`), additive shift (`add_const`), monotonicity (`mono`), infimum
   representation (`eq_sInf`), linear-equivalence transport (`comp_linearEquiv`), Jensen
   convex-combination bound (`sum_le_of_convexComb`), exact negation duality (`neg`,
   `isConcaveMajorantOn_neg_iff`, `isConvexMinorantOn_neg_iff`, `isConcaveEnvelopeOn_neg_iff`,
   `isConvexEnvelopeOn_neg_iff`), and perturbation invariance by simultaneously convex and concave
   functions (`add_of_convexOn_of_concaveOn`, `sub_left_of_convexOn_of_concaveOn`, `add_linearMap`,
   `sub_linearMap`, `linearMap_sub`).
2. **McCormick's bilinear envelopes (1976)**: `Convex.mccormickConvexEnv` and
   `Convex.mccormickConcaveEnv`, pointwise under/overestimator bounds (`mccormickConvexEnv_le_mul`,
   `mul_le_mccormickConcaveEnv`), convexity/concavity (`convexOn_mccormickConvexEnv`,
   `concaveOn_mccormickConcaveEnv`), McCormick's optimality theorems
   (`isConvexEnvelopeOn_mccormickConvexEnv`, `isConcaveEnvelopeOn_mccormickConcaveEnv`), corner
   exactness at all four vertices, piecewise `ite` characterizations across the hinge diagonals for
   `Lx < Ux` (`mccormickConcaveEnv_eq_ite`, `mccormickConvexEnv_eq_ite`), coordinatewise
   monotonicity on nonnegative boxes (`mccormickConcaveEnv_mono`, `mccormickConvexEnv_mono`), and
   unit-square specializations (`mccormickConcaveEnv_zero_one`, `mccormickConvexEnv_zero_one`).
3. **Non-vacuity and strict separation witnesses**: explicit witnesses on `[0, 1] × [0, 1]` showing
   that `(x, y) ↦ x * y` is neither convex nor concave (`not_convexOn_mul_unitSquare`,
   `not_concaveOn_mul_unitSquare`) and exhibits strict gaps `0 < 1 / 4 < 1 / 2` at `(1 / 2, 1 / 2)`
   (`mccormickConvexEnv_lt_mul_half`, `mul_lt_mccormickConcaveEnv_half`).

## Main declarations

* `Convex.IsConcaveMajorantOn`, `Convex.isConcaveMajorantOn_def`,
  `Convex.IsConcaveMajorantOn.of_concaveOn`, `Convex.IsConcaveMajorantOn.smul`,
  `Convex.IsConcaveMajorantOn.add_const`, `Convex.IsConcaveMajorantOn.add`,
  `Convex.IsConcaveMajorantOn.inf`, `Convex.IsConcaveMajorantOn.sum_le_of_convexComb`,
  `Convex.IsConcaveMajorantOn.comp_linearMap`, `Convex.IsConcaveMajorantOn.comp_linearEquiv`,
  `Convex.isConcaveMajorantOn_comp_linearEquiv_iff`, `Convex.isConcaveMajorantOn_neg_iff`,
  `Convex.isConvexMinorantOn_neg_iff`, `Convex.IsConvexMinorantOn.neg`,
  `Convex.IsConcaveMajorantOn.neg`.
* `Convex.IsConcaveEnvelopeOn`, `Convex.isConcaveEnvelopeOn_def`, `Convex.isConcaveEnvelopeOn_iff`,
  `Convex.IsConcaveEnvelopeOn.eqOn`, `Convex.IsConcaveEnvelopeOn.congr`,
  `Convex.IsConcaveEnvelopeOn.of_concaveOn`, `Convex.IsConcaveEnvelopeOn.smul`,
  `Convex.IsConcaveEnvelopeOn.add_const`, `Convex.IsConcaveEnvelopeOn.mono`,
  `Convex.IsConcaveEnvelopeOn.eq_sInf`, `Convex.IsConcaveEnvelopeOn.comp_linearEquiv`,
  `Convex.isConcaveEnvelopeOn_comp_linearEquiv_iff`, `Convex.isConcaveEnvelopeOn_neg_iff`,
  `Convex.isConvexEnvelopeOn_neg_iff`, `Convex.IsConvexEnvelopeOn.neg`,
  `Convex.IsConcaveEnvelopeOn.neg`, `Convex.IsConcaveEnvelopeOn.add_of_convexOn_of_concaveOn`,
  `Convex.IsConvexEnvelopeOn.add_of_convexOn_of_concaveOn`,
  `Convex.IsConvexEnvelopeOn.sub_left_of_convexOn_of_concaveOn`,
  `Convex.IsConcaveEnvelopeOn.sub_left_of_convexOn_of_concaveOn`,
  `Convex.IsConcaveEnvelopeOn.add_linearMap`, `Convex.IsConvexEnvelopeOn.add_linearMap`,
  `Convex.IsConcaveEnvelopeOn.sub_linearMap`, `Convex.IsConvexEnvelopeOn.sub_linearMap`,
  `Convex.IsConvexEnvelopeOn.linearMap_sub`, `Convex.IsConcaveEnvelopeOn.linearMap_sub`.
* `Convex.mccormickConvexEnv`, `Convex.mccormickConcaveEnv`, `Convex.mccormickConvexEnv_mk`,
  `Convex.mccormickConcaveEnv_mk`, `Convex.mccormickConvexEnv_le_mul`,
  `Convex.mul_le_mccormickConcaveEnv`, `Convex.convexOn_mccormickConvexEnv`,
  `Convex.concaveOn_mccormickConcaveEnv`, `Convex.isConvexEnvelopeOn_mccormickConvexEnv`,
  `Convex.isConcaveEnvelopeOn_mccormickConcaveEnv`, `Convex.mccormickConcaveEnv_eq_ite`,
  `Convex.mccormickConvexEnv_eq_ite`, `Convex.mccormickConcaveEnv_mono`,
  `Convex.mccormickConvexEnv_mono`, `Convex.mccormickConcaveEnv_zero_one`,
  `Convex.mccormickConvexEnv_zero_one`.
* `Convex.not_convexOn_mul_unitSquare`, `Convex.not_concaveOn_mul_unitSquare`,
  `Convex.not_isConvexEnvelopeOn_mul_self_unitSquare`,
  `Convex.not_isConcaveEnvelopeOn_mul_self_unitSquare`,
  `Convex.mccormickConvexEnv_lt_mul_half`, `Convex.mul_lt_mccormickConcaveEnv_half`.

## References

* Javiera Barrera, Eduardo Moreno, Gonzalo Muñoz, Pablo Romero, *Exact reliability optimization
  for series-parallel graphs using convex envelopes*, arXiv:2107.13333 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Convex

/-! ### 1. Coordinate-Free Concave Majorants, Concave Envelopes, and Negation/Affine Duality -/

section GeneralAPI

variable {E E' : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid E'] [Module ℝ E']
variable {C C₁ C₂ : Set E} {f f₁ f₂ g g₁ g₂ k : E → ℝ} {c : ℝ}

/-- A function `g : E → ℝ` is a concave majorant of `f : E → ℝ` on `C : Set E` if `g` is concave on
`C` and satisfies `f x ≤ g x` for every `x ∈ C`. -/
def IsConcaveMajorantOn (C : Set E) (f g : E → ℝ) : Prop :=
  ConcaveOn ℝ C g ∧ ∀ x ∈ C, f x ≤ g x

/-- Definitional expansion of `Convex.IsConcaveMajorantOn`. -/
theorem isConcaveMajorantOn_def (C : Set E) (f g : E → ℝ) :
    IsConcaveMajorantOn C f g ↔ ConcaveOn ℝ C g ∧ ∀ x ∈ C, f x ≤ g x := Iff.rfl

/-- The majorant `g` is concave on `C`. -/
theorem IsConcaveMajorantOn.concaveOn (h : IsConcaveMajorantOn C f g) : ConcaveOn ℝ C g := h.1

/-- The domain `C` of a concave majorant is convex. -/
theorem IsConcaveMajorantOn.convex (h : IsConcaveMajorantOn C f g) : Convex ℝ C := h.1.1

/-- Pointwise inequality `f x ≤ g x` for `x ∈ C`. -/
theorem IsConcaveMajorantOn.le_of_mem (h : IsConcaveMajorantOn C f g) {x : E} (hx : x ∈ C) :
    f x ≤ g x := h.2 x hx

/-- Any concave function on `C` is a concave majorant of itself. -/
theorem IsConcaveMajorantOn.of_concaveOn (hf : ConcaveOn ℝ C f) : IsConcaveMajorantOn C f f :=
  ⟨hf, fun _ _ ↦ le_rfl⟩

/-- Every constant upper bound on a convex set `C` is a concave majorant. -/
theorem IsConcaveMajorantOn.const (hC : Convex ℝ C) (hc : ∀ x ∈ C, f x ≤ c) :
    IsConcaveMajorantOn C f (fun _ ↦ c) := ⟨concaveOn_const c hC, hc⟩

/-- Restricting a concave majorant to a convex subset `C₁ ⊆ C₂`. -/
theorem IsConcaveMajorantOn.mono_set (hsub : C₁ ⊆ C₂) (hC₁ : Convex ℝ C₁)
    (h : IsConcaveMajorantOn C₂ f g) : IsConcaveMajorantOn C₁ f g :=
  ⟨h.1.subset hsub hC₁, fun x hx ↦ h.2 x (hsub hx)⟩

/-- Monotonicity of concave majorants in the minorized function. -/
theorem IsConcaveMajorantOn.mono_fun (hle : ∀ x ∈ C, f₁ x ≤ f₂ x)
    (h : IsConcaveMajorantOn C f₂ g) : IsConcaveMajorantOn C f₁ g :=
  ⟨h.1, fun x hx ↦ (hle x hx).trans (h.2 x hx)⟩

/-- Congruence of `IsConcaveMajorantOn` under pointwise equality on `C`. -/
theorem IsConcaveMajorantOn.congr (hf : Set.EqOn f₁ f₂ C) (hg : Set.EqOn g₁ g₂ C)
    (h : IsConcaveMajorantOn C f₁ g₁) : IsConcaveMajorantOn C f₂ g₂ :=
  ⟨h.1.congr hg, fun x hx ↦ by rw [← hf hx, ← hg hx]; exact h.2 x hx⟩

/-- Scaling a concave majorant by a nonnegative scalar `c ≥ 0`. -/
theorem IsConcaveMajorantOn.smul (hc : 0 ≤ c) (h : IsConcaveMajorantOn C f g) :
    IsConcaveMajorantOn C (fun x ↦ c * f x) (fun x ↦ c * g x) :=
  ⟨h.1.smul hc, fun x hx ↦ mul_le_mul_of_nonneg_left (h.2 x hx) hc⟩

/-- Adding a constant preserves concave majorants. -/
theorem IsConcaveMajorantOn.add_const (d : ℝ) (h : IsConcaveMajorantOn C f g) :
    IsConcaveMajorantOn C (fun x ↦ f x + d) (fun x ↦ g x + d) :=
  ⟨h.1.add_const d, fun x hx ↦ add_le_add (h.2 x hx) le_rfl⟩

/-- Sum of two concave majorants is a concave majorant of the sum. -/
theorem IsConcaveMajorantOn.add (h₁ : IsConcaveMajorantOn C f₁ g₁)
    (h₂ : IsConcaveMajorantOn C f₂ g₂) :
    IsConcaveMajorantOn C (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) :=
  ⟨h₁.1.add h₂.1, fun x hx ↦ add_le_add (h₁.2 x hx) (h₂.2 x hx)⟩

/-- Pointwise minimum of two concave majorants of `f` on `C` is a concave majorant of `f` on `C`. -/
theorem IsConcaveMajorantOn.inf (h₁ : IsConcaveMajorantOn C f g₁)
    (h₂ : IsConcaveMajorantOn C f g₂) : IsConcaveMajorantOn C f (fun x ↦ min (g₁ x) (g₂ x)) :=
  ⟨h₁.1.inf h₂.1, fun x hx ↦ le_min (h₁.2 x hx) (h₂.2 x hx)⟩

/-- Pulling back a concave majorant along a linear map `T : E' →ₗ[ℝ] E`. -/
theorem IsConcaveMajorantOn.comp_linearMap (T : E' →ₗ[ℝ] E) (h : IsConcaveMajorantOn C f g) :
    IsConcaveMajorantOn (T ⁻¹' C) (f ∘ T) (g ∘ T) :=
  ⟨h.1.comp_linearMap T, fun x hx ↦ h.2 (T x) hx⟩

/-- Pulling back a concave majorant along a linear equivalence `e : E' ≃ₗ[ℝ] E`. -/
theorem IsConcaveMajorantOn.comp_linearEquiv (e : E' ≃ₗ[ℝ] E) (h : IsConcaveMajorantOn C f g) :
    IsConcaveMajorantOn (e ⁻¹' C) (f ∘ e) (g ∘ e) :=
  h.comp_linearMap e.toLinearMap

/-- Invariance of `IsConcaveMajorantOn` under a linear equivalence `e : E' ≃ₗ[ℝ] E`. -/
@[simp, grind =]
theorem isConcaveMajorantOn_comp_linearEquiv_iff (e : E' ≃ₗ[ℝ] E) :
    IsConcaveMajorantOn (e ⁻¹' C) (f ∘ e) (g ∘ e) ↔ IsConcaveMajorantOn C f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearEquiv e⟩
  have h' := h.comp_linearEquiv e.symm
  rw [show e.symm ⁻¹' (e ⁻¹' C) = C by ext x; simp] at h'
  exact h'.congr (fun x _ ↦ by simp) (fun x _ ↦ by simp)

/-- Negating a convex minorant yields a concave majorant of the negated function. -/
theorem IsConvexMinorantOn.neg (h : IsConvexMinorantOn C f g) :
    IsConcaveMajorantOn C (fun x ↦ -f x) (fun x ↦ -g x) :=
  ⟨h.convexOn.neg, fun _ hx ↦ neg_le_neg (h.le_of_mem hx)⟩

/-- Negating a concave majorant yields a convex minorant of the negated function. -/
theorem IsConcaveMajorantOn.neg (h : IsConcaveMajorantOn C f g) :
    IsConvexMinorantOn C (fun x ↦ -f x) (fun x ↦ -g x) :=
  (isConvexMinorantOn_def C _ _).mpr ⟨h.concaveOn.neg, fun _ hx ↦ neg_le_neg (h.le_of_mem hx)⟩

@[simp, grind =]
theorem isConcaveMajorantOn_neg_iff :
    IsConcaveMajorantOn C (-f) (-g) ↔ IsConvexMinorantOn C f g :=
  ⟨fun h ↦ by simpa only [Pi.neg_def, neg_neg] using h.neg, fun h ↦ h.neg⟩

@[simp, grind =]
theorem isConvexMinorantOn_neg_iff :
    IsConvexMinorantOn C (-f) (-g) ↔ IsConcaveMajorantOn C f g :=
  ⟨fun h ↦ by simpa only [Pi.neg_def, neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- A function `g : E → ℝ` is the concave envelope (least concave majorant) of `f : E → ℝ` on
`C : Set E` if `g` is a concave majorant of `f` on `C` and is dominated pointwise on `C` by every
other concave majorant `h` of `f` on `C`. -/
def IsConcaveEnvelopeOn (C : Set E) (f g : E → ℝ) : Prop :=
  IsConcaveMajorantOn C f g ∧ ∀ h, IsConcaveMajorantOn C f h → ∀ x ∈ C, g x ≤ h x

/-- Definitional expansion of `Convex.IsConcaveEnvelopeOn`. -/
theorem isConcaveEnvelopeOn_def (C : Set E) (f g : E → ℝ) :
    IsConcaveEnvelopeOn C f g ↔
      IsConcaveMajorantOn C f g ∧ ∀ h, IsConcaveMajorantOn C f h → ∀ x ∈ C, g x ≤ h x := Iff.rfl

/-- Explicit characterization of `Convex.IsConcaveEnvelopeOn` expanding `IsConcaveMajorantOn`. -/
@[grind =]
theorem isConcaveEnvelopeOn_iff (C : Set E) (f g : E → ℝ) :
    IsConcaveEnvelopeOn C f g ↔
      (ConcaveOn ℝ C g ∧ ∀ x ∈ C, f x ≤ g x) ∧
        ∀ h, ConcaveOn ℝ C h → (∀ x ∈ C, f x ≤ h x) → ∀ x ∈ C, g x ≤ h x := by
  simp only [isConcaveEnvelopeOn_def, isConcaveMajorantOn_def, and_imp]

/-- A concave envelope of `f` on `C` is a concave majorant of `f` on `C`. -/
theorem IsConcaveEnvelopeOn.isConcaveMajorantOn (h : IsConcaveEnvelopeOn C f g) :
    IsConcaveMajorantOn C f g := h.1

/-- A concave envelope of `f` on `C` is concave on `C`. -/
theorem IsConcaveEnvelopeOn.concaveOn (h : IsConcaveEnvelopeOn C f g) : ConcaveOn ℝ C g := h.1.1

/-- Pointwise majorant bound `f x ≤ g x` for `x ∈ C`. -/
theorem IsConcaveEnvelopeOn.le_of_mem (h : IsConcaveEnvelopeOn C f g) {x : E} (hx : x ∈ C) :
    f x ≤ g x := h.1.2 x hx

/-- Minimality of the concave envelope against any concave majorant `k` of `f` on `C`. -/
theorem IsConcaveEnvelopeOn.le_of_isConcaveMajorantOn (hg : IsConcaveEnvelopeOn C f g)
    (hk : IsConcaveMajorantOn C f k) {x : E} (hx : x ∈ C) : g x ≤ k x := hg.2 k hk x hx

/-- Uniqueness of the concave envelope on `C`: any two concave envelopes agree on `C`. -/
theorem IsConcaveEnvelopeOn.eqOn (h₁ : IsConcaveEnvelopeOn C f g₁)
    (h₂ : IsConcaveEnvelopeOn C f g₂) : Set.EqOn g₁ g₂ C :=
  fun x hx ↦ le_antisymm (h₁.2 g₂ h₂.1 x hx) (h₂.2 g₁ h₁.1 x hx)

/-- Congruence of `IsConcaveEnvelopeOn` under pointwise equality on `C`. -/
theorem IsConcaveEnvelopeOn.congr (hf : Set.EqOn f₁ f₂ C) (hg : Set.EqOn g₁ g₂ C)
    (h : IsConcaveEnvelopeOn C f₁ g₁) : IsConcaveEnvelopeOn C f₂ g₂ := by
  refine ⟨h.1.congr hf hg, fun k hk x hx ↦ ?_⟩
  rw [← hg hx]
  exact h.2 k (hk.congr hf.symm (Set.eqOn_refl k C)) x hx

/-- Every concave function on `C` is its own concave envelope on `C`. -/
theorem IsConcaveEnvelopeOn.of_concaveOn (hf : ConcaveOn ℝ C f) : IsConcaveEnvelopeOn C f f :=
  ⟨.of_concaveOn hf, fun _ hk x hx ↦ hk.2 x hx⟩

/-- Nonnegative homogeneity of concave envelopes: for `0 ≤ c`, if `g` is the concave envelope of
`f` on `C`, then `c * g` is the concave envelope of `c * f` on `C`. -/
theorem IsConcaveEnvelopeOn.smul (hc : 0 ≤ c) (h : IsConcaveEnvelopeOn C f g) :
    IsConcaveEnvelopeOn C (fun x ↦ c * f x) (fun x ↦ c * g x) := by
  refine ⟨h.1.smul hc, fun k hk x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa using hk.2 x hx
  · have hk' : IsConcaveMajorantOn C f (fun y ↦ c⁻¹ * k y) :=
      (hk.smul (inv_nonneg.mpr hcpos.le)).congr
        (fun y _ ↦ by field_simp [hcpos.ne']) (Set.eqOn_refl _ C)
    simpa [mul_inv_cancel_left₀ hcpos.ne'] using
      mul_le_mul_of_nonneg_left (h.2 _ hk' x hx) hcpos.le

/-- Additive translation invariance of concave envelopes. -/
theorem IsConcaveEnvelopeOn.add_const (d : ℝ) (h : IsConcaveEnvelopeOn C f g) :
    IsConcaveEnvelopeOn C (fun x ↦ f x + d) (fun x ↦ g x + d) := by
  refine ⟨h.1.add_const d, fun k hk x hx ↦ ?_⟩
  have hk' : IsConcaveMajorantOn C f (fun y ↦ k y + -d) :=
    (hk.add_const (-d)).congr (fun y _ ↦ by ring) (Set.eqOn_refl _ C)
  linarith [h.2 _ hk' x hx]

/-- Monotonicity of concave envelopes: if `f₁ ≤ f₂` on `C`, then `g₁ ≤ g₂` on `C`. -/
theorem IsConcaveEnvelopeOn.mono (h₁ : IsConcaveEnvelopeOn C f₁ g₁)
    (h₂ : IsConcaveEnvelopeOn C f₂ g₂) (hle : ∀ x ∈ C, f₁ x ≤ f₂ x) : ∀ x ∈ C, g₁ x ≤ g₂ x :=
  h₁.2 g₂ (h₂.1.mono_fun hle)

/-- Infimum representation of the concave envelope: at every `x ∈ C`, `g x` equals the real infimum
of `{y : ℝ | ∃ k, IsConcaveMajorantOn C f k ∧ k x = y}`, attained at `g`. -/
theorem IsConcaveEnvelopeOn.eq_sInf (h : IsConcaveEnvelopeOn C f g) {x : E} (hx : x ∈ C) :
    g x = sInf {y : ℝ | ∃ k, IsConcaveMajorantOn C f k ∧ k x = y} := by
  have hmin : IsLeast {y : ℝ | ∃ k, IsConcaveMajorantOn C f k ∧ k x = y} (g x) :=
    ⟨⟨g, h.1, rfl⟩, fun _ ⟨k, hk, heq⟩ ↦ heq ▸ h.2 k hk x hx⟩
  exact hmin.csInf_eq.symm

/-- Transport of concave envelopes along a linear equivalence `e : E' ≃ₗ[ℝ] E`. -/
theorem IsConcaveEnvelopeOn.comp_linearEquiv (e : E' ≃ₗ[ℝ] E) (h : IsConcaveEnvelopeOn C f g) :
    IsConcaveEnvelopeOn (e ⁻¹' C) (f ∘ e) (g ∘ e) := by
  refine ⟨h.1.comp_linearEquiv e, fun k hk x hx ↦ ?_⟩
  have hpull := hk.comp_linearEquiv e.symm
  rw [show e.symm ⁻¹' (e ⁻¹' C) = C by ext y; simp] at hpull
  simpa using h.2 (k ∘ e.symm) (hpull.congr (fun y _ ↦ by simp) (Set.eqOn_refl _ C)) (e x) hx

/-- Invariance of `IsConcaveEnvelopeOn` under a linear equivalence `e : E' ≃ₗ[ℝ] E`. -/
@[simp, grind =]
theorem isConcaveEnvelopeOn_comp_linearEquiv_iff (e : E' ≃ₗ[ℝ] E) :
    IsConcaveEnvelopeOn (e ⁻¹' C) (f ∘ e) (g ∘ e) ↔ IsConcaveEnvelopeOn C f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearEquiv e⟩
  have h' := h.comp_linearEquiv e.symm
  rw [show e.symm ⁻¹' (e ⁻¹' C) = C by ext x; simp] at h'
  exact h'.congr (fun x _ ↦ by simp) (fun x _ ↦ by simp)

/-- Exact negation duality: negating a convex envelope yields the concave envelope of `-f`. -/
theorem IsConvexEnvelopeOn.neg (h : IsConvexEnvelopeOn C f g) :
    IsConcaveEnvelopeOn C (fun x ↦ -f x) (fun x ↦ -g x) := by
  refine ⟨h.isConvexMinorantOn.neg, fun k hk x hx ↦ ?_⟩
  have hk' : IsConvexMinorantOn C f (fun y ↦ -k y) := by
    simpa only [neg_neg] using hk.neg
  linarith [h.le_of_isConvexMinorantOn hk' hx]

/-- Exact negation duality: negating a concave envelope yields the convex envelope of `-f`. -/
theorem IsConcaveEnvelopeOn.neg (h : IsConcaveEnvelopeOn C f g) :
    IsConvexEnvelopeOn C (fun x ↦ -f x) (fun x ↦ -g x) := by
  rw [isConvexEnvelopeOn_def]
  refine ⟨h.isConcaveMajorantOn.neg, fun k hk x hx ↦ ?_⟩
  have hk' : IsConcaveMajorantOn C f (fun y ↦ -k y) := by
    simpa only [neg_neg] using hk.neg
  linarith [h.le_of_isConcaveMajorantOn hk' hx]

@[simp, grind =]
theorem isConcaveEnvelopeOn_neg_iff :
    IsConcaveEnvelopeOn C (-f) (-g) ↔ IsConvexEnvelopeOn C f g :=
  ⟨fun h ↦ by simpa only [Pi.neg_def, neg_neg] using h.neg, fun h ↦ h.neg⟩

@[simp, grind =]
theorem isConvexEnvelopeOn_neg_iff :
    IsConvexEnvelopeOn C (-f) (-g) ↔ IsConcaveEnvelopeOn C f g :=
  ⟨fun h ↦ by simpa only [Pi.neg_def, neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Perturbation invariance of concave envelopes under adding a function `a : E → ℝ` that is both
convex and concave on `C` (e.g. an affine function). -/
theorem IsConcaveEnvelopeOn.add_of_convexOn_of_concaveOn {a : E → ℝ}
    (ha_conv : ConvexOn ℝ C a) (ha_conc : ConcaveOn ℝ C a) (h : IsConcaveEnvelopeOn C f g) :
    IsConcaveEnvelopeOn C (fun x ↦ f x + a x) (fun x ↦ g x + a x) := by
  refine ⟨⟨h.concaveOn.add ha_conc, fun x hx ↦ add_le_add (h.le_of_mem hx) le_rfl⟩,
    fun k hk x hx ↦ ?_⟩
  have hk' : IsConcaveMajorantOn C f (fun y ↦ k y - a y) :=
    ⟨hk.concaveOn.sub ha_conv, fun y hy ↦ le_sub_iff_add_le.mpr (hk.le_of_mem hy)⟩
  linarith [h.le_of_isConcaveMajorantOn hk' hx]

/-- Perturbation invariance of convex envelopes under adding a function `a : E → ℝ` that is both
convex and concave on `C` (e.g. an affine function). -/
theorem IsConvexEnvelopeOn.add_of_convexOn_of_concaveOn {a : E → ℝ}
    (ha_conv : ConvexOn ℝ C a) (ha_conc : ConcaveOn ℝ C a) (h : IsConvexEnvelopeOn C f g) :
    IsConvexEnvelopeOn C (fun x ↦ f x + a x) (fun x ↦ g x + a x) := by
  have hneg := h.neg.add_of_convexOn_of_concaveOn ha_conc.neg ha_conv.neg
  exact hneg.neg.congr (fun _ _ ↦ by simp only [Pi.neg_apply]; ring)
    (fun _ _ ↦ by simp only [Pi.neg_apply]; ring)

/-- Subtracting a function `f` with convex envelope `g` from a function `a` that is both convex and
concave on `C` produces the concave envelope `a - g` of `a - f` on `C`. -/
theorem IsConvexEnvelopeOn.sub_left_of_convexOn_of_concaveOn {a : E → ℝ}
    (ha_conv : ConvexOn ℝ C a) (ha_conc : ConcaveOn ℝ C a) (h : IsConvexEnvelopeOn C f g) :
    IsConcaveEnvelopeOn C (fun x ↦ a x - f x) (fun x ↦ a x - g x) :=
  (h.neg.add_of_convexOn_of_concaveOn ha_conv ha_conc).congr
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

/-- Subtracting a function `f` with concave envelope `g` from a function `a` that is both convex and
concave on `C` produces the convex envelope `a - g` of `a - f` on `C`. -/
theorem IsConcaveEnvelopeOn.sub_left_of_convexOn_of_concaveOn {a : E → ℝ}
    (ha_conv : ConvexOn ℝ C a) (ha_conc : ConcaveOn ℝ C a) (h : IsConcaveEnvelopeOn C f g) :
    IsConvexEnvelopeOn C (fun x ↦ a x - f x) (fun x ↦ a x - g x) :=
  (h.neg.add_of_convexOn_of_concaveOn ha_conv ha_conc).congr
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

/-- Adding a linear functional `L : E →ₗ[ℝ] ℝ` commutes with taking the concave envelope on `C`. -/
theorem IsConcaveEnvelopeOn.add_linearMap (L : E →ₗ[ℝ] ℝ) (h : IsConcaveEnvelopeOn C f g) :
    IsConcaveEnvelopeOn C (fun x ↦ f x + L x) (fun x ↦ g x + L x) :=
  h.add_of_convexOn_of_concaveOn (L.convexOn h.1.convex) (L.concaveOn h.1.convex)

/-- Adding a linear functional `L : E →ₗ[ℝ] ℝ` commutes with taking the convex envelope on `C`. -/
theorem IsConvexEnvelopeOn.add_linearMap (L : E →ₗ[ℝ] ℝ) (h : IsConvexEnvelopeOn C f g) :
    IsConvexEnvelopeOn C (fun x ↦ f x + L x) (fun x ↦ g x + L x) :=
  h.add_of_convexOn_of_concaveOn (L.convexOn h.1.convex) (L.concaveOn h.1.convex)

/-- Subtracting a linear functional `L : E →ₗ[ℝ] ℝ` commutes with taking the concave envelope. -/
theorem IsConcaveEnvelopeOn.sub_linearMap (L : E →ₗ[ℝ] ℝ) (h : IsConcaveEnvelopeOn C f g) :
    IsConcaveEnvelopeOn C (fun x ↦ f x - L x) (fun x ↦ g x - L x) :=
  (h.add_linearMap (-L)).congr (fun _ _ ↦ by simp [sub_eq_add_neg])
    (fun _ _ ↦ by simp [sub_eq_add_neg])

/-- Subtracting a linear functional `L : E →ₗ[ℝ] ℝ` commutes with taking the convex envelope. -/
theorem IsConvexEnvelopeOn.sub_linearMap (L : E →ₗ[ℝ] ℝ) (h : IsConvexEnvelopeOn C f g) :
    IsConvexEnvelopeOn C (fun x ↦ f x - L x) (fun x ↦ g x - L x) :=
  (h.add_linearMap (-L)).congr (fun _ _ ↦ by simp [sub_eq_add_neg])
    (fun _ _ ↦ by simp [sub_eq_add_neg])

/-- Subtracting `f` from a linear functional `L : E →ₗ[ℝ] ℝ` sends its convex envelope `g` to the
concave envelope `L - g` of `L - f` on `C`. -/
theorem IsConvexEnvelopeOn.linearMap_sub (L : E →ₗ[ℝ] ℝ) (h : IsConvexEnvelopeOn C f g) :
    IsConcaveEnvelopeOn C (fun x ↦ L x - f x) (fun x ↦ L x - g x) :=
  h.sub_left_of_convexOn_of_concaveOn (L.convexOn h.1.convex) (L.concaveOn h.1.convex)

/-- Subtracting `f` from a linear functional `L : E →ₗ[ℝ] ℝ` sends its concave envelope `g` to the
convex envelope `L - g` of `L - f` on `C`. -/
theorem IsConcaveEnvelopeOn.linearMap_sub (L : E →ₗ[ℝ] ℝ) (h : IsConcaveEnvelopeOn C f g) :
    IsConvexEnvelopeOn C (fun x ↦ L x - f x) (fun x ↦ L x - g x) :=
  h.sub_left_of_convexOn_of_concaveOn (L.convexOn h.1.convex) (L.concaveOn h.1.convex)

end GeneralAPI

section JensenBound

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Jensen convex-combination bound for a concave majorant: at any finite convex combination
`∑ i ∈ t, w i • p i` of points `p i ∈ C`, every concave majorant `g` of `f` on `C` satisfies
`∑ i ∈ t, w i * f (p i) ≤ g (∑ i ∈ t, w i • p i)`. -/
theorem IsConcaveMajorantOn.sum_le_of_convexComb {ι : Type*} {C : Set E} {f g : E → ℝ}
    (hg : IsConcaveMajorantOn C f g) {t : Finset ι} {w : ι → ℝ} {p : ι → E}
    (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ C) :
    ∑ i ∈ t, w i * f (p i) ≤ g (∑ i ∈ t, w i • p i) :=
  (Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (hg.2 (p i) (hp i hi)) (hw i hi)).trans
    (hg.1.le_map_sum hw hsum hp)

end JensenBound

/-! ### 2. McCormick's Bilinear Convex and Concave Envelopes (1976) on 2D Boxes -/

section McCormick

/-- McCormick's convex underestimator (1976) for `(x, y) ↦ x * y` on `[Lx, Ux] × [Ly, Uy]`:
`max (Lx * y + Ly * x - Lx * Ly) (Ux * y + Uy * x - Ux * Uy)`. -/
def mccormickConvexEnv (Lx Ux Ly Uy : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (Lx * p.2 + Ly * p.1 - Lx * Ly) (Ux * p.2 + Uy * p.1 - Ux * Uy)

/-- McCormick's concave overestimator (1976) for `(x, y) ↦ x * y` on `[Lx, Ux] × [Ly, Uy]`:
`min (Ux * y + Ly * x - Ux * Ly) (Lx * y + Uy * x - Lx * Uy)`. -/
def mccormickConcaveEnv (Lx Ux Ly Uy : ℝ) (p : ℝ × ℝ) : ℝ :=
  min (Ux * p.2 + Ly * p.1 - Ux * Ly) (Lx * p.2 + Uy * p.1 - Lx * Uy)

/-- Definitional expansion of `Convex.mccormickConvexEnv`. -/
theorem mccormickConvexEnv_def (Lx Ux Ly Uy : ℝ) (p : ℝ × ℝ) :
    mccormickConvexEnv Lx Ux Ly Uy p =
      max (Lx * p.2 + Ly * p.1 - Lx * Ly) (Ux * p.2 + Uy * p.1 - Ux * Uy) := rfl

/-- Definitional expansion of `Convex.mccormickConcaveEnv`. -/
theorem mccormickConcaveEnv_def (Lx Ux Ly Uy : ℝ) (p : ℝ × ℝ) :
    mccormickConcaveEnv Lx Ux Ly Uy p =
      min (Ux * p.2 + Ly * p.1 - Ux * Ly) (Lx * p.2 + Uy * p.1 - Lx * Uy) := rfl

@[simp, grind =]
theorem mccormickConvexEnv_mk (Lx Ux Ly Uy x y : ℝ) :
    mccormickConvexEnv Lx Ux Ly Uy (x, y) =
      max (Lx * y + Ly * x - Lx * Ly) (Ux * y + Uy * x - Ux * Uy) := rfl

@[simp, grind =]
theorem mccormickConcaveEnv_mk (Lx Ux Ly Uy x y : ℝ) :
    mccormickConcaveEnv Lx Ux Ly Uy (x, y) =
      min (Ux * y + Ly * x - Ux * Ly) (Lx * y + Uy * x - Lx * Uy) := rfl

/-- Coordinate-reflection and negation duality between McCormick's concave and convex envelopes. -/
theorem mccormickConcaveEnv_neg_bounds_fst (Lx Ux Ly Uy : ℝ) (p : ℝ × ℝ) :
    mccormickConcaveEnv (-Ux) (-Lx) Ly Uy (-p.1, p.2) =
      -mccormickConvexEnv Lx Ux Ly Uy p := by
  rw [mccormickConcaveEnv_mk, mccormickConvexEnv_def, min_def, max_def]
  split_ifs <;> linarith

/-- McCormick's lower envelope underestimates `p.1 * p.2` at every `p` in `[Lx, Ux] × [Ly, Uy]`. -/
theorem mccormickConvexEnv_le_mul {Lx Ux Ly Uy : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy) :
    mccormickConvexEnv Lx Ux Ly Uy p ≤ p.1 * p.2 := by
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  rw [mccormickConvexEnv_def]
  exact max_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)])
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy2)])

/-- McCormick's upper envelope overestimates `p.1 * p.2` at every `p` in `[Lx, Ux] × [Ly, Uy]`. -/
theorem mul_le_mccormickConcaveEnv {Lx Ux Ly Uy : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy) :
    p.1 * p.2 ≤ mccormickConcaveEnv Lx Ux Ly Uy p := by
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  rw [mccormickConcaveEnv_def]
  exact le_min (by nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy1)])
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy2)])

private lemma convexOn_affine_plane (a b c : ℝ) :
    ConvexOn ℝ (Set.univ : Set (ℝ × ℝ)) (fun p : ℝ × ℝ ↦ a * p.2 + b * p.1 - c) := by
  refine ⟨convex_univ, fun p _ q _ u v _ _ huv ↦ ?_⟩
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  exact le_of_eq (by linear_combination c * huv)

private lemma concaveOn_affine_plane (a b c : ℝ) :
    ConcaveOn ℝ (Set.univ : Set (ℝ × ℝ)) (fun p : ℝ × ℝ ↦ a * p.2 + b * p.1 - c) := by
  refine ⟨convex_univ, fun p _ q _ u v _ _ huv ↦ ?_⟩
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  exact le_of_eq (by linear_combination -c * huv)

/-- `mccormickConvexEnv Lx Ux Ly Uy` is convex on `Set.univ`. -/
theorem convexOn_mccormickConvexEnv_univ (Lx Ux Ly Uy : ℝ) :
    ConvexOn ℝ (Set.univ : Set (ℝ × ℝ)) (mccormickConvexEnv Lx Ux Ly Uy) :=
  (convexOn_affine_plane Lx Ly (Lx * Ly)).sup (convexOn_affine_plane Ux Uy (Ux * Uy))

/-- `mccormickConvexEnv Lx Ux Ly Uy` is convex on any convex set `C ⊆ ℝ × ℝ`. -/
theorem convexOn_mccormickConvexEnv (Lx Ux Ly Uy : ℝ) {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) :
    ConvexOn ℝ C (mccormickConvexEnv Lx Ux Ly Uy) :=
  (convexOn_mccormickConvexEnv_univ Lx Ux Ly Uy).subset (Set.subset_univ _) hC

/-- `mccormickConcaveEnv Lx Ux Ly Uy` is concave on `Set.univ`. -/
theorem concaveOn_mccormickConcaveEnv_univ (Lx Ux Ly Uy : ℝ) :
    ConcaveOn ℝ (Set.univ : Set (ℝ × ℝ)) (mccormickConcaveEnv Lx Ux Ly Uy) :=
  (concaveOn_affine_plane Ux Ly (Ux * Ly)).inf (concaveOn_affine_plane Lx Uy (Lx * Uy))

/-- `mccormickConcaveEnv Lx Ux Ly Uy` is concave on any convex set `C ⊆ ℝ × ℝ`. -/
theorem concaveOn_mccormickConcaveEnv (Lx Ux Ly Uy : ℝ) {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) :
    ConcaveOn ℝ C (mccormickConcaveEnv Lx Ux Ly Uy) :=
  (concaveOn_mccormickConcaveEnv_univ Lx Ux Ly Uy).subset (Set.subset_univ _) hC

/-- `mccormickConvexEnv Lx Ux Ly Uy` is a convex minorant of `(x, y) ↦ x * y` on
`[Lx, Ux] × [Ly, Uy]`. -/
theorem isConvexMinorantOn_mccormickConvexEnv (Lx Ux Ly Uy : ℝ) :
    IsConvexMinorantOn (Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy)
      (fun p ↦ p.1 * p.2) (mccormickConvexEnv Lx Ux Ly Uy) :=
  (isConvexMinorantOn_def _ _ _).mpr
    ⟨convexOn_mccormickConvexEnv Lx Ux Ly Uy ((convex_Icc Lx Ux).prod (convex_Icc Ly Uy)),
      fun _ hp ↦ mccormickConvexEnv_le_mul hp⟩

/-- `mccormickConcaveEnv Lx Ux Ly Uy` is a concave majorant of `(x, y) ↦ x * y` on
`[Lx, Ux] × [Ly, Uy]`. -/
theorem isConcaveMajorantOn_mccormickConcaveEnv (Lx Ux Ly Uy : ℝ) :
    IsConcaveMajorantOn (Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy)
      (fun p ↦ p.1 * p.2) (mccormickConcaveEnv Lx Ux Ly Uy) :=
  ⟨concaveOn_mccormickConcaveEnv Lx Ux Ly Uy ((convex_Icc Lx Ux).prod (convex_Icc Ly Uy)),
    fun _ hp ↦ mul_le_mccormickConcaveEnv hp⟩

private lemma exists_unit_interp {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hlt
  · exact ⟨0, le_rfl, zero_le_one, by linarith [hx.1, hx.2]⟩
  · refine ⟨(x - a) / (b - a), div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le,
      (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hx.2 a), ?_⟩
    have hne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hne]
    ring

private lemma concaveMajorant_three_point_le {C : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ}
    (hh : IsConcaveMajorantOn C (fun q ↦ q.1 * q.2) h) (p : ℝ × ℝ)
    {v₀ v₁ v₂ : ℝ × ℝ} (hv₀ : v₀ ∈ C) (hv₁ : v₁ ∈ C) (hv₂ : v₂ ∈ C)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hp : w₀ • v₀ + w₁ • v₁ + w₂ • v₂ = p) :
    w₀ * (v₀.1 * v₀.2) + w₁ * (v₁.1 * v₁.2) + w₂ * (v₂.1 * v₂.2) ≤ h p := by
  let w : Fin 3 → ℝ := ![w₀, w₁, w₂]
  let v : Fin 3 → ℝ × ℝ := ![v₀, v₁, v₂]
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> assumption
  have hw_sum : ∑ i : Fin 3, w i = 1 := by simpa [Fin.sum_univ_three, add_assoc, w] using hsum
  have hv_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), v i ∈ C := fun i _ ↦ by
    fin_cases i <;> assumption
  have hcomb := hh.sum_le_of_convexComb hw_nn hw_sum hv_mem
  have hp_eq : ∑ i : Fin 3, w i • v i = p := by
    simpa [Fin.sum_univ_three, add_assoc, w, v] using hp
  simpa [Fin.sum_univ_three, ← add_assoc, w, v, hp_eq] using hcomb

/-- **McCormick's Concave Envelope Theorem (1976)**: for `Lx ≤ Ux` and `Ly ≤ Uy`,
`mccormickConcaveEnv Lx Ux Ly Uy` is the concave envelope of `(x, y) ↦ x * y` on the rectangle
`[Lx, Ux] × [Ly, Uy]`. -/
theorem isConcaveEnvelopeOn_mccormickConcaveEnv {Lx Ux Ly Uy : ℝ}
    (hLx : Lx ≤ Ux) (hLy : Ly ≤ Uy) :
    IsConcaveEnvelopeOn (Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy)
      (fun p ↦ p.1 * p.2) (mccormickConcaveEnv Lx Ux Ly Uy) := by
  let B : Set (ℝ × ℝ) := Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy
  have hc00 : (Lx, Ly) ∈ B := ⟨⟨le_rfl, hLx⟩, ⟨le_rfl, hLy⟩⟩
  have hc10 : (Ux, Ly) ∈ B := ⟨⟨hLx, le_rfl⟩, ⟨le_rfl, hLy⟩⟩
  have hc01 : (Lx, Uy) ∈ B := ⟨⟨le_rfl, hLx⟩, ⟨hLy, le_rfl⟩⟩
  have hc11 : (Ux, Uy) ∈ B := ⟨⟨hLx, le_rfl⟩, ⟨hLy, le_rfl⟩⟩
  refine ⟨isConcaveMajorantOn_mccormickConcaveEnv Lx Ux Ly Uy, fun h hh p hp ↦ ?_⟩
  obtain ⟨tx, htx0, htx1, hpx⟩ := exists_unit_interp hp.1
  obtain ⟨ty, hty0, hty1, hpy⟩ := exists_unit_interp hp.2
  rw [mccormickConcaveEnv_def]
  rcases le_total ty tx with hle | hle
  · refine (min_le_left _ _).trans ?_
    have htri := concaveMajorant_three_point_le hh p hc00 hc10 hc11
      (sub_nonneg.mpr htx1) (sub_nonneg.mpr hle) hty0 (by ring)
      (Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith)
        (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith))
    dsimp only at htri
    linarith [show (1 - tx) * (Lx * Ly) + (tx - ty) * (Ux * Ly) + ty * (Ux * Uy) =
      Ux * p.2 + Ly * p.1 - Ux * Ly by rw [hpx, hpy]; ring]
  · refine (min_le_right _ _).trans ?_
    have htri := concaveMajorant_three_point_le hh p hc00 hc01 hc11
      (sub_nonneg.mpr hty1) (sub_nonneg.mpr hle) htx0 (by ring)
      (Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith)
        (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith))
    dsimp only at htri
    linarith [show (1 - ty) * (Lx * Ly) + (ty - tx) * (Lx * Uy) + tx * (Ux * Uy) =
      Lx * p.2 + Uy * p.1 - Lx * Uy by rw [hpx, hpy]; ring]

/-- **McCormick's Convex Envelope Theorem (1976)**: for `Lx ≤ Ux` and `Ly ≤ Uy`,
`mccormickConvexEnv Lx Ux Ly Uy` is the convex envelope of `(x, y) ↦ x * y` on the rectangle
`[Lx, Ux] × [Ly, Uy]`. -/
theorem isConvexEnvelopeOn_mccormickConvexEnv {Lx Ux Ly Uy : ℝ}
    (hLx : Lx ≤ Ux) (hLy : Ly ≤ Uy) :
    IsConvexEnvelopeOn (Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy)
      (fun p ↦ p.1 * p.2) (mccormickConvexEnv Lx Ux Ly Uy) := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)
  have hconc :=
    (isConcaveEnvelopeOn_mccormickConcaveEnv (neg_le_neg hLx) hLy).comp_linearEquiv e
  have hpre : e ⁻¹' (Set.Icc (-Ux) (-Lx) ×ˢ Set.Icc Ly Uy) =
      Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, e, LinearEquiv.prodCongr_apply,
      LinearEquiv.neg_apply, LinearEquiv.refl_apply, neg_le_neg_iff, and_comm (b := x ≤ Ux)]
  rw [hpre] at hconc
  refine hconc.neg.congr (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · simp [e]
  · change -mccormickConcaveEnv (-Ux) (-Lx) Ly Uy (-p.1, p.2) = mccormickConvexEnv Lx Ux Ly Uy p
    rw [mccormickConcaveEnv_neg_bounds_fst, neg_neg]

/-! #### Corner exactness, piecewise `ite` characterizations, monotonicity, and `[0, 1]²` -/

/-- Exactness of `mccormickConvexEnv` at the lower-left corner `(Lx, Ly)` when `Lx ≤ Ux` and
`Ly ≤ Uy`. -/
theorem mccormickConvexEnv_lower_lower {Lx Ux Ly Uy : ℝ} (hLx : Lx ≤ Ux) (hLy : Ly ≤ Uy) :
    mccormickConvexEnv Lx Ux Ly Uy (Lx, Ly) = Lx * Ly := by
  rw [mccormickConvexEnv_mk, show Lx * Ly + Ly * Lx - Lx * Ly = Lx * Ly by ring, max_eq_left_iff]
  nlinarith [mul_nonneg (sub_nonneg.mpr hLx) (sub_nonneg.mpr hLy)]

/-- Exactness of `mccormickConvexEnv` at the upper-left corner `(Lx, Uy)`. -/
theorem mccormickConvexEnv_lower_upper (Lx Ux Ly Uy : ℝ) :
    mccormickConvexEnv Lx Ux Ly Uy (Lx, Uy) = Lx * Uy := by
  rw [mccormickConvexEnv_mk]
  convert max_self (Lx * Uy) using 2 <;> ring

/-- Exactness of `mccormickConvexEnv` at the lower-right corner `(Ux, Ly)`. -/
theorem mccormickConvexEnv_upper_lower (Lx Ux Ly Uy : ℝ) :
    mccormickConvexEnv Lx Ux Ly Uy (Ux, Ly) = Ux * Ly := by
  rw [mccormickConvexEnv_mk]
  convert max_self (Ux * Ly) using 2 <;> ring

/-- Exactness of `mccormickConvexEnv` at the upper-right corner `(Ux, Uy)` when `Lx ≤ Ux` and
`Ly ≤ Uy`. -/
theorem mccormickConvexEnv_upper_upper {Lx Ux Ly Uy : ℝ} (hLx : Lx ≤ Ux) (hLy : Ly ≤ Uy) :
    mccormickConvexEnv Lx Ux Ly Uy (Ux, Uy) = Ux * Uy := by
  rw [mccormickConvexEnv_mk, show Ux * Uy + Uy * Ux - Ux * Uy = Ux * Uy by ring, max_eq_right_iff]
  nlinarith [mul_nonneg (sub_nonneg.mpr hLx) (sub_nonneg.mpr hLy)]

/-- Exactness of `mccormickConcaveEnv` at the lower-left corner `(Lx, Ly)`. -/
theorem mccormickConcaveEnv_lower_lower (Lx Ux Ly Uy : ℝ) :
    mccormickConcaveEnv Lx Ux Ly Uy (Lx, Ly) = Lx * Ly := by
  rw [mccormickConcaveEnv_mk]
  convert min_self (Lx * Ly) using 2 <;> ring

/-- Exactness of `mccormickConcaveEnv` at the upper-left corner `(Lx, Uy)` when `Lx ≤ Ux` and
`Ly ≤ Uy`. -/
theorem mccormickConcaveEnv_lower_upper {Lx Ux Ly Uy : ℝ} (hLx : Lx ≤ Ux) (hLy : Ly ≤ Uy) :
    mccormickConcaveEnv Lx Ux Ly Uy (Lx, Uy) = Lx * Uy := by
  rw [mccormickConcaveEnv_mk, show Lx * Uy + Uy * Lx - Lx * Uy = Lx * Uy by ring, min_eq_right_iff]
  nlinarith [mul_nonneg (sub_nonneg.mpr hLx) (sub_nonneg.mpr hLy)]

/-- Exactness of `mccormickConcaveEnv` at the lower-right corner `(Ux, Ly)` when `Lx ≤ Ux` and
`Ly ≤ Uy`. -/
theorem mccormickConcaveEnv_upper_lower {Lx Ux Ly Uy : ℝ} (hLx : Lx ≤ Ux) (hLy : Ly ≤ Uy) :
    mccormickConcaveEnv Lx Ux Ly Uy (Ux, Ly) = Ux * Ly := by
  rw [mccormickConcaveEnv_mk, show Ux * Ly + Ly * Ux - Ux * Ly = Ux * Ly by ring, min_eq_left_iff]
  nlinarith [mul_nonneg (sub_nonneg.mpr hLx) (sub_nonneg.mpr hLy)]

/-- Exactness of `mccormickConcaveEnv` at the upper-right corner `(Ux, Uy)`. -/
theorem mccormickConcaveEnv_upper_upper (Lx Ux Ly Uy : ℝ) :
    mccormickConcaveEnv Lx Ux Ly Uy (Ux, Uy) = Ux * Uy := by
  rw [mccormickConcaveEnv_mk]
  convert min_self (Ux * Uy) using 2 <;> ring

/-- Piecewise `ite` characterization of `mccormickConcaveEnv` across the main diagonal when
`Lx < Ux`. -/
theorem mccormickConcaveEnv_eq_ite {Lx Ux : ℝ} (hLx : Lx < Ux) (Ly Uy : ℝ) (p : ℝ × ℝ) :
    mccormickConcaveEnv Lx Ux Ly Uy p =
      if p.2 - Ly ≤ (Uy - Ly) / (Ux - Lx) * (p.1 - Lx) then
        Ux * p.2 + Ly * p.1 - Ux * Ly
      else
        Lx * p.2 + Uy * p.1 - Lx * Uy := by
  have hd : 0 < Ux - Lx := sub_pos.mpr hLx
  rw [mccormickConcaveEnv_def]
  split_ifs with hcond
  · rw [min_eq_left_iff]
    have hmul := mul_le_mul_of_nonneg_left hcond hd.le
    rw [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at hmul
    linarith
  · rw [min_eq_right_iff]
    have hlt : (Uy - Ly) / (Ux - Lx) * (p.1 - Lx) < p.2 - Ly := lt_of_not_ge hcond
    have hmul := (mul_lt_mul_of_pos_left hlt hd).le
    rw [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at hmul
    linarith

/-- Piecewise `ite` characterization of `mccormickConvexEnv` across the anti-diagonal when
`Lx < Ux`. -/
theorem mccormickConvexEnv_eq_ite {Lx Ux : ℝ} (hLx : Lx < Ux) (Ly Uy : ℝ) (p : ℝ × ℝ) :
    mccormickConvexEnv Lx Ux Ly Uy p =
      if (Uy - Ly) / (Ux - Lx) * (p.1 - Lx) ≤ Uy - p.2 then
        Lx * p.2 + Ly * p.1 - Lx * Ly
      else
        Ux * p.2 + Uy * p.1 - Ux * Uy := by
  have hd : 0 < Ux - Lx := sub_pos.mpr hLx
  rw [mccormickConvexEnv_def]
  split_ifs with hcond
  · rw [max_eq_left_iff]
    have hmul := mul_le_mul_of_nonneg_left hcond hd.le
    rw [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at hmul
    linarith
  · rw [max_eq_right_iff]
    have hlt : Uy - p.2 < (Uy - Ly) / (Ux - Lx) * (p.1 - Lx) := lt_of_not_ge hcond
    have hmul := (mul_lt_mul_of_pos_left hlt hd).le
    rw [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at hmul
    linarith

/-- Coordinatewise monotonicity of `mccormickConcaveEnv` when the box bounds satisfy `0 ≤ Lx ≤ Ux`
and `0 ≤ Ly ≤ Uy`. -/
theorem mccormickConcaveEnv_mono {Lx Ux Ly Uy : ℝ}
    (hLx0 : 0 ≤ Lx) (hLx : Lx ≤ Ux) (hLy0 : 0 ≤ Ly) (hLy : Ly ≤ Uy)
    {p q : ℝ × ℝ} (hp1 : p.1 ≤ q.1) (hp2 : p.2 ≤ q.2) :
    mccormickConcaveEnv Lx Ux Ly Uy p ≤ mccormickConcaveEnv Lx Ux Ly Uy q := by
  rw [mccormickConcaveEnv_def, mccormickConcaveEnv_def]
  refine min_le_min ?_ ?_
  · linarith [mul_le_mul_of_nonneg_left hp2 (hLx0.trans hLx),
      mul_le_mul_of_nonneg_left hp1 hLy0]
  · linarith [mul_le_mul_of_nonneg_left hp2 hLx0,
      mul_le_mul_of_nonneg_left hp1 (hLy0.trans hLy)]

/-- Coordinatewise monotonicity of `mccormickConvexEnv` when the box bounds satisfy `0 ≤ Lx ≤ Ux`
and `0 ≤ Ly ≤ Uy`. -/
theorem mccormickConvexEnv_mono {Lx Ux Ly Uy : ℝ}
    (hLx0 : 0 ≤ Lx) (hLx : Lx ≤ Ux) (hLy0 : 0 ≤ Ly) (hLy : Ly ≤ Uy)
    {p q : ℝ × ℝ} (hp1 : p.1 ≤ q.1) (hp2 : p.2 ≤ q.2) :
    mccormickConvexEnv Lx Ux Ly Uy p ≤ mccormickConvexEnv Lx Ux Ly Uy q := by
  rw [mccormickConvexEnv_def, mccormickConvexEnv_def]
  refine max_le_max ?_ ?_
  · linarith [mul_le_mul_of_nonneg_left hp2 hLx0, mul_le_mul_of_nonneg_left hp1 hLy0]
  · linarith [mul_le_mul_of_nonneg_left hp2 (hLx0.trans hLx),
      mul_le_mul_of_nonneg_left hp1 (hLy0.trans hLy)]

/-- On the unit square `[0, 1] × [0, 1]`, McCormick's concave envelope reduces to `min p.1 p.2`. -/
theorem mccormickConcaveEnv_zero_one (p : ℝ × ℝ) :
    mccormickConcaveEnv 0 1 0 1 p = min p.1 p.2 := by
  rw [mccormickConcaveEnv_def]
  convert min_comm p.2 p.1 using 2 <;> ring

/-- On the unit square `[0, 1] × [0, 1]`, McCormick's convex envelope reduces to
`max 0 (p.1 + p.2 - 1)`. -/
theorem mccormickConvexEnv_zero_one (p : ℝ × ℝ) :
    mccormickConvexEnv 0 1 0 1 p = max 0 (p.1 + p.2 - 1) := by
  rw [mccormickConvexEnv_def]
  congr 1 <;> ring

end McCormick

/-! ### 3. Non-Vacuity and Strict Separation Witnesses on `[0, 1] × [0, 1]` -/

section Witnesses

/-- The bilinear product `(x, y) ↦ x * y` is not convex on the unit square `[0, 1] × [0, 1]`:
the midpoint `(1 / 2, 1 / 2)` of `(1, 0)` and `(0, 1)` evaluates to `1 / 4 > 0`. -/
theorem not_convexOn_mul_unitSquare :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun p ↦ p.1 * p.2) := by
  intro hconv
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have hq : ((0 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have hineq := hconv.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  norm_num at hineq

/-- The bilinear product `(x, y) ↦ x * y` is not concave on the unit square `[0, 1] × [0, 1]`:
the midpoint `(1 / 2, 1 / 2)` of `(0, 0)` and `(1, 1)` evaluates to `1 / 4 < 1 / 2`. -/
theorem not_concaveOn_mul_unitSquare :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun p ↦ p.1 * p.2) := by
  intro hconc
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have hq : ((1 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have hineq := hconc.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  norm_num at hineq

/-- Non-tautology witness: `(x, y) ↦ x * y` is not its own convex envelope on `[0, 1] × [0, 1]`. -/
theorem not_isConvexEnvelopeOn_mul_self_unitSquare :
    ¬ IsConvexEnvelopeOn (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun p ↦ p.1 * p.2) (fun p ↦ p.1 * p.2) :=
  fun h ↦ not_convexOn_mul_unitSquare h.convexOn

/-- Non-tautology witness: `(x, y) ↦ x * y` is not its own concave envelope on `[0, 1] × [0, 1]`. -/
theorem not_isConcaveEnvelopeOn_mul_self_unitSquare :
    ¬ IsConcaveEnvelopeOn (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun p ↦ p.1 * p.2) (fun p ↦ p.1 * p.2) :=
  fun h ↦ not_concaveOn_mul_unitSquare h.concaveOn

/-- Strict lower-envelope gap at the center `(1 / 2, 1 / 2)` of the unit square:
`mccormickConvexEnv 0 1 0 1 (1 / 2, 1 / 2) = 0 < 1 / 4`. -/
theorem mccormickConvexEnv_lt_mul_half :
    mccormickConvexEnv 0 1 0 1 (1 / 2, 1 / 2) < (1 / 2 : ℝ) * (1 / 2) := by
  rw [mccormickConvexEnv_mk]
  norm_num

/-- Strict upper-envelope gap at the center `(1 / 2, 1 / 2)` of the unit square:
`1 / 4 < 1 / 2 = mccormickConcaveEnv 0 1 0 1 (1 / 2, 1 / 2)`. -/
theorem mul_lt_mccormickConcaveEnv_half :
    (1 / 2 : ℝ) * (1 / 2) < mccormickConcaveEnv 0 1 0 1 (1 / 2, 1 / 2) := by
  rw [mccormickConcaveEnv_mk]
  norm_num

end Witnesses

end Convex
