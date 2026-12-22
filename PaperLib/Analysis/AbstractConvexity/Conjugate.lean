/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AbstractConvexity.Basic
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Data.EReal.Operations

import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Abstract $\Phi$-Conjugation, $(\varepsilon, \Phi)$-Subdifferentials, and the Intersection Property

Foundations for abstract convexity with respect to a class $\Phi \subseteq \mathbb{R}^X$ of
real-valued elementary functions, following Rubinov (2000/2013), Pallaschke--Rolewicz (1997/2013),
Singer (1997), and Syga (2018):

1. **Elementary-function supports and $\Phi$-convexity**: `Convex.IsClosedUnderAddConst`,
   `Convex.phiSupport`, `Convex.IsPhiConvexAt`, and `Convex.IsPhiConvex`, together with exact
   bridges to `Convex.lowerSupport` and `Convex.IsAbstractConvex` on the coerced family
   `(fun φ x ↦ (φ x : EReal)) '' Φ`.
2. **$\Phi$-conjugation, $\Phi$-biconjugation, and the Generalized Moreau Theorem**:
   `Convex.phiConjugate` ($f^*_\Phi(\phi) = \sup_{x \in X} (\phi(x) - f(x))$),
   `Convex.phiBiconjugate` ($f^{**}_\Phi(x) = \sup_{\phi \in \Phi} (\phi(x) - f^*_\Phi(\phi))$),
   Fenchel--Young inequality (`Convex.le_add_phiConjugate`), convexity of `phiConjugate` in the
   elementary function (`Convex.phiConjugate_convexComb_le`), and the Generalized Moreau Theorem
   (`Convex.isPhiConvexAt_iff_phiBiconjugate_eq`, `Convex.isPhiConvex_iff_phiBiconjugate_eq`) for
   classes $\Phi$ closed under addition of constants.
3. **$\Phi$-subdifferentials and $(\varepsilon, \Phi)$-subdifferentials**: `Convex.phiSubdiff`,
   `Convex.phiEpsSubdiff`, `Convex.phiEpsSubdiffImage`, the Fenchel--Young characterization
   (`Convex.mem_phiEpsSubdiff_iff_add_phiConjugate_le`), and the domain intersection identity
   `Convex.effectiveDomain_phiConjugate_inter_eq_iInter_phiEpsSubdiffImage`.
4. **The intersection property**: `Convex.HasIntersectionProperty` for pairs of real-valued
   functions at a level $\alpha \in \mathbb{R}$, and its equivalence with the existence of a convex
   combination bounded below by $\alpha$
   (`Convex.hasIntersectionProperty_iff_exists_convexComb_ge`), proved via connectedness of
   $[0, 1]$.
5. **Concrete witnesses on $\mathbb{R}$**: non-degenerate positive and negative witnesses for
   $\Phi$-convexity, $(\varepsilon, \Phi)$-subdifferentials, and the intersection property.

## Main declarations

* `Convex.IsClosedUnderAddConst`, `Convex.phiSupport`, `Convex.IsPhiConvexAt`,
  `Convex.IsPhiConvex`, `Convex.isPhiConvex_iff_isAbstractConvex`.
* `Convex.phiConjugate`, `Convex.phiBiconjugate`, `Convex.le_add_phiConjugate`,
  `Convex.phiConjugate_convexComb_le`, `Convex.phiBiconjugate_le`,
  `Convex.phiBiconjugate_eq_iSup_phiSupport`, `Convex.isPhiConvexAt_iff_phiBiconjugate_eq`,
  `Convex.isPhiConvex_iff_phiBiconjugate_eq`.
* `Convex.phiSubdiff`, `Convex.phiEpsSubdiff`, `Convex.phiEpsSubdiffImage`,
  `Convex.mem_phiEpsSubdiff_iff_add_phiConjugate_le`,
  `Convex.effectiveDomain_phiConjugate_inter_eq_iInter_phiEpsSubdiffImage`.
* `Convex.HasIntersectionProperty`, `Convex.hasIntersectionProperty_iff_exists_convexComb_ge`.

## References

* The Hung Tran, Ewa Bednarczuk, *Duality for Composite Optimization Problem within the
  Framework of Abstract Convexity*, arXiv:2209.02177 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set

namespace Convex

/-! ### 1. Elementary-Function Supports and $\Phi$-Convexity -/

section PhiConvexity

variable {X : Type*}

/-- A class `Φ` of real-valued functions on `X` is closed under addition of constants if shifting
any `φ ∈ Φ` by any real constant `c` remains in `Φ`. -/
def IsClosedUnderAddConst (Φ : Set (X → ℝ)) : Prop :=
  ∀ φ ∈ Φ, ∀ c : ℝ, (fun x ↦ φ x + c) ∈ Φ

/-- Definitional expansion of `Convex.IsClosedUnderAddConst`. -/
theorem isClosedUnderAddConst_def (Φ : Set (X → ℝ)) :
    IsClosedUnderAddConst Φ ↔ ∀ φ ∈ Φ, ∀ c : ℝ, (fun x ↦ φ x + c) ∈ Φ := Iff.rfl

/-- Shifting by `-c` preserves membership in a constant-shift-closed class `Φ`. -/
theorem IsClosedUnderAddConst.sub_const {Φ : Set (X → ℝ)} (hΦ : IsClosedUnderAddConst Φ)
    {φ : X → ℝ} (hφ : φ ∈ Φ) (c : ℝ) : (fun x ↦ φ x - c) ∈ Φ := by
  simpa [sub_eq_add_neg] using hΦ φ hφ (-c)

/-- If `0 ∈ Φ` and `Φ` is closed under addition of constants, then every constant function
`fun _ ↦ c` belongs to `Φ`. -/
theorem IsClosedUnderAddConst.const_mem {Φ : Set (X → ℝ)} (hΦ : IsClosedUnderAddConst Φ)
    (h0 : (0 : X → ℝ) ∈ Φ) (c : ℝ) : (fun _ : X ↦ c) ∈ Φ := by
  simpa using hΦ 0 h0 c

/-- The support set `supp_Φ f = {φ ∈ Φ | ∀ x, (φ x : EReal) ≤ f x}` of an extended-real function
`f : X → EReal` with respect to a class `Φ` of real-valued elementary functions. -/
def phiSupport (Φ : Set (X → ℝ)) (f : X → EReal) : Set (X → ℝ) :=
  {φ ∈ Φ | ∀ x, (φ x : EReal) ≤ f x}

/-- Definitional expansion of `Convex.phiSupport`. -/
theorem phiSupport_def (Φ : Set (X → ℝ)) (f : X → EReal) :
    phiSupport Φ f = {φ ∈ Φ | ∀ x, (φ x : EReal) ≤ f x} := by
  unfold phiSupport; rfl

@[simp, grind =]
theorem mem_phiSupport_iff {Φ : Set (X → ℝ)} {f : X → EReal} {φ : X → ℝ} :
    φ ∈ phiSupport Φ f ↔ φ ∈ Φ ∧ ∀ x, (φ x : EReal) ≤ f x := by
  rw [phiSupport_def]; rfl

/-- Every element of `phiSupport Φ f` belongs to `Φ`. -/
theorem phiSupport_subset (Φ : Set (X → ℝ)) (f : X → EReal) : phiSupport Φ f ⊆ Φ :=
  fun _ h ↦ h.1

/-- `phiSupport` is monotone in the function `f`. -/
theorem phiSupport_mono {Φ : Set (X → ℝ)} {f g : X → EReal} (hfg : f ≤ g) :
    phiSupport Φ f ⊆ phiSupport Φ g :=
  fun _ hφ ↦ ⟨hφ.1, fun x ↦ (hφ.2 x).trans (hfg x)⟩

/-- Bridge between `phiSupport Φ f` and `Convex.lowerSupport` on the `EReal`-coerced image of
`Φ`. -/
theorem image_coe_phiSupport (Φ : Set (X → ℝ)) (f : X → EReal) :
    (fun φ : X → ℝ ↦ fun x ↦ (φ x : EReal)) '' phiSupport Φ f =
      lowerSupport ((fun φ : X → ℝ ↦ fun x ↦ (φ x : EReal)) '' Φ) f := by
  ext h
  simp only [mem_image, mem_phiSupport_iff, mem_lowerSupport_iff]
  constructor
  · rintro ⟨φ, ⟨hφΦ, hφle⟩, rfl⟩
    exact ⟨⟨φ, hφΦ, rfl⟩, hφle⟩
  · rintro ⟨⟨φ, hφΦ, rfl⟩, hle⟩
    exact ⟨φ, ⟨hφΦ, hle⟩, rfl⟩

/-- `f : X → EReal` is `Φ`-convex at `x₀` if `f x₀` equals the pointwise supremum at `x₀` of its
`Φ`-minorants. -/
def IsPhiConvexAt (Φ : Set (X → ℝ)) (f : X → EReal) (x₀ : X) : Prop :=
  f x₀ = ⨆ φ ∈ phiSupport Φ f, (φ x₀ : EReal)

/-- Definitional expansion of `Convex.IsPhiConvexAt`. -/
theorem isPhiConvexAt_def (Φ : Set (X → ℝ)) (f : X → EReal) (x₀ : X) :
    IsPhiConvexAt Φ f x₀ ↔ f x₀ = ⨆ φ ∈ phiSupport Φ f, (φ x₀ : EReal) := Iff.rfl

/-- `f : X → EReal` is `Φ`-convex if it is `Φ`-convex at every point `x : X`. -/
def IsPhiConvex (Φ : Set (X → ℝ)) (f : X → EReal) : Prop :=
  ∀ x, IsPhiConvexAt Φ f x

/-- Definitional expansion of `Convex.IsPhiConvex`. -/
theorem isPhiConvex_def (Φ : Set (X → ℝ)) (f : X → EReal) :
    IsPhiConvex Φ f ↔ ∀ x, f x = ⨆ φ ∈ phiSupport Φ f, (φ x : EReal) := Iff.rfl

/-- Pointwise evaluation of `IsPhiConvex`. -/
theorem IsPhiConvex.at {Φ : Set (X → ℝ)} {f : X → EReal} (hf : IsPhiConvex Φ f) (x : X) :
    IsPhiConvexAt Φ f x := hf x

/-- If `f` never takes `⊥` and `X` is nonempty, then any `Φ`-convex function has nonempty
`Φ`-support. -/
theorem IsPhiConvex.phiSupport_nonempty [Nonempty X] {Φ : Set (X → ℝ)} {f : X → EReal}
    (hf : IsPhiConvex Φ f) (hbot : ∀ x, f x ≠ ⊥) : (phiSupport Φ f).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := hf x
  rw [isPhiConvexAt_def, hemp] at h
  simp only [mem_empty_iff_false, iSup_false, iSup_bot] at h
  exact hbot x h

/-- Bridge between `IsPhiConvex Φ f` and `Convex.IsAbstractConvex` on the coerced elementary class
`(fun φ x ↦ (φ x : EReal)) '' Φ`, for functions `f : X → EReal` with `∀ x, f x ≠ ⊥` on a
nonempty type `X`. -/
theorem isPhiConvex_iff_isAbstractConvex [Nonempty X] {Φ : Set (X → ℝ)} {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) :
    IsPhiConvex Φ f ↔
      IsAbstractConvex ((fun φ : X → ℝ ↦ fun x ↦ (φ x : EReal)) '' Φ) f := by
  rw [isAbstractConvex_def, ← image_coe_phiSupport]
  constructor
  · intro hf
    refine ⟨(hf.phiSupport_nonempty hbot).image _, fun x ↦ ?_⟩
    rw [hf x, iSup_image]
  · rintro ⟨_, hsup⟩ x
    rw [isPhiConvexAt_def, hsup x, iSup_image]

end PhiConvexity

/-! ### 2. $\Phi$-Conjugate, $\Phi$-Biconjugate, and the Generalized Moreau Theorem -/

section PhiConjugate

variable {X : Type*}

/-- The abstract conjugate `f^* (φ) = ⨆ x, ((φ x : EReal) - f x)` of `f : X → EReal` at a
real-valued elementary function `φ : X → ℝ`. -/
def phiConjugate (f : X → EReal) (φ : X → ℝ) : EReal :=
  ⨆ x : X, ((φ x : EReal) - f x)

/-- Definitional expansion of `Convex.phiConjugate`. -/
theorem phiConjugate_def (f : X → EReal) (φ : X → ℝ) :
    phiConjugate f φ = ⨆ x : X, ((φ x : EReal) - f x) := by
  unfold phiConjugate; rfl

/-- Fundamental lower bound for `phiConjugate`. -/
theorem sub_le_phiConjugate (f : X → EReal) (φ : X → ℝ) (x : X) :
    (φ x : EReal) - f x ≤ phiConjugate f φ := by
  rw [phiConjugate_def]
  exact le_iSup (fun y : X ↦ (φ y : EReal) - f y) x

/-- Upper-bound characterization of `phiConjugate`. -/
theorem phiConjugate_le_iff {f : X → EReal} {φ : X → ℝ} {a : EReal} :
    phiConjugate f φ ≤ a ↔ ∀ x, (φ x : EReal) - f x ≤ a := by
  rw [phiConjugate_def]
  exact iSup_le_iff

/-- `phiConjugate f φ = ⊥` if and only if `f x = ⊤` for all `x`. -/
theorem phiConjugate_eq_bot_iff {f : X → EReal} {φ : X → ℝ} :
    phiConjugate f φ = ⊥ ↔ ∀ x, f x = ⊤ := by
  rw [phiConjugate_def, iSup_eq_bot]
  constructor
  · intro h x
    specialize h x
    cases hfx : f x with
    | bot => simp [hfx] at h
    | coe r =>
      rw [hfx, ← EReal.coe_sub] at h
      exact absurd h (EReal.coe_ne_bot _)
    | top => rfl
  · intro h x
    simp [h x]

/-- If `f x ≠ ⊤` for some `x`, then `phiConjugate f φ ≠ ⊥`. -/
theorem phiConjugate_ne_bot_of_ne_top {f : X → EReal} {x : X} (hx : f x ≠ ⊤) (φ : X → ℝ) :
    phiConjugate f φ ≠ ⊥ := by
  intro hbot
  exact hx (phiConjugate_eq_bot_iff.1 hbot x)

/-- If `f` is proper, then `phiConjugate f φ ≠ ⊥` for every `φ`. -/
theorem IsProper.phiConjugate_ne_bot {f : X → EReal} (hf : IsProper f) (φ : X → ℝ) :
    phiConjugate f φ ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hf
  exact phiConjugate_ne_bot_of_ne_top hx.2 φ

/-- The abstract conjugate at `0` equals `- ⨅ x, f x`. -/
theorem phiConjugate_zero (f : X → EReal) :
    phiConjugate f 0 = -(⨅ x : X, f x) := by
  rw [phiConjugate_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ ?_
    simp only [Pi.zero_apply, EReal.coe_zero, zero_sub]
    exact EReal.neg_le_neg_iff.2 (iInf_le f x)
  · rw [EReal.neg_le]
    refine le_iInf fun x ↦ ?_
    rw [EReal.neg_le]
    have hx := le_iSup (fun y : X ↦ ((0 : X → ℝ) y : EReal) - f y) x
    simpa [Pi.zero_apply, zero_sub] using hx

/-- `phiConjugate` is antitone in `f`. -/
theorem phiConjugate_antitone {f g : X → EReal} (hfg : f ≤ g) (φ : X → ℝ) :
    phiConjugate g φ ≤ phiConjugate f φ :=
  phiConjugate_le_iff.2 fun x ↦
    (EReal.sub_le_sub (le_refl _) (hfg x)).trans (sub_le_phiConjugate f φ x)

/-- `phiConjugate` is monotone in the elementary function `φ`. -/
theorem phiConjugate_mono_elem (f : X → EReal) {φ₁ φ₂ : X → ℝ} (hφ : φ₁ ≤ φ₂) :
    phiConjugate f φ₁ ≤ phiConjugate f φ₂ :=
  phiConjugate_le_iff.2 fun x ↦
    (EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (hφ x)) (le_refl _)).trans
      (sub_le_phiConjugate f φ₂ x)

/-- Shifting `φ` by a constant `c : ℝ` shifts `phiConjugate f` by `c`. -/
theorem phiConjugate_add_const (f : X → EReal) (φ : X → ℝ) (c : ℝ) :
    phiConjugate f (fun x ↦ φ x + c) = phiConjugate f φ + (c : EReal) := by
  rw [phiConjugate_def, phiConjugate_def]
  have hsub : ∀ x : X, ((φ x + c : ℝ) : EReal) - f x = ((φ x : EReal) - f x) + (c : EReal) :=
    fun x ↦ by
      cases hfx : f x with
      | bot => simp [sub_eq_add_neg]
      | top => simp [sub_eq_add_neg]
      | coe r =>
        norm_cast
        ring
  simp_rw [hsub]
  refine le_antisymm ?_ ?_
  · exact iSup_le fun x ↦ add_le_add_left (le_iSup (fun y ↦ (φ y : EReal) - f y) x) _
  · exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c))
      (Or.inl (EReal.coe_ne_top c))).1 <|
      iSup_le fun x ↦ (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c))
        (Or.inl (EReal.coe_ne_top c))).2
        (le_iSup (fun y ↦ ((φ y : EReal) - f y) + (c : EReal)) x)

/-- Shifting `f` by a real-valued function `ψ` shifts the conjugate argument by `-ψ`. -/
theorem phiConjugate_add_coe (f : X → EReal) (ψ φ : X → ℝ) :
    phiConjugate (fun x ↦ f x + (ψ x : EReal)) φ = phiConjugate f (fun x ↦ φ x - ψ x) := by
  rw [phiConjugate_def, phiConjugate_def]
  congr 1
  ext x
  rw [EReal.coe_sub_add_coe, EReal.coe_sub]
  cases hfx : f x with
  | bot => simp [sub_eq_add_neg]
  | top => simp [sub_eq_add_neg]
  | coe r =>
    norm_cast
    ring

/-- Fenchel--Young inequality for `phiConjugate`. -/
theorem le_add_phiConjugate {f : X → EReal} {φ : X → ℝ} {x : X}
    (hx : f x ≠ ⊥) (hφ : phiConjugate f φ ≠ ⊥) :
    (φ x : EReal) ≤ f x + phiConjugate f φ := by
  have h := sub_le_phiConjugate f φ x
  cases hfx : f x with
  | bot => exact absurd hfx hx
  | top =>
    rw [EReal.top_add_of_ne_bot hφ]
    exact le_top
  | coe r =>
    rw [hfx] at h
    cases hconj : phiConjugate f φ with
    | bot => exact absurd hconj hφ
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)]
      exact le_top
    | coe s =>
      rw [hconj] at h
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Nonnegativity of `f x + phiConjugate f φ - φ x` when `f x ≠ ⊥` and `phiConjugate f φ ≠ ⊥`. -/
theorem zero_le_add_phiConjugate_sub {f : X → EReal} {φ : X → ℝ} {x : X}
    (hx : f x ≠ ⊥) (hφ : phiConjugate f φ ≠ ⊥) :
    (0 : EReal) ≤ f x + phiConjugate f φ - (φ x : EReal) := by
  have h := le_add_phiConjugate hx hφ
  cases hsum : f x + phiConjugate f φ with
  | bot =>
    rw [hsum] at h
    exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
  | top => simp [sub_eq_add_neg]
  | coe s =>
    rw [hsum] at h
    rw [EReal.coe_le_coe_iff] at h
    rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith

/-- `phiConjugate f φ ≤ 0` if and only if `φ ≤ f` pointwise. -/
theorem phiConjugate_le_zero_iff {f : X → EReal} {φ : X → ℝ} (hbot : ∀ x, f x ≠ ⊥) :
    phiConjugate f φ ≤ 0 ↔ ∀ x, (φ x : EReal) ≤ f x := by
  rw [phiConjugate_le_iff]
  refine forall_congr' fun x ↦ ?_
  cases hfx : f x with
  | bot => exact absurd hfx (hbot x)
  | top => simp
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_nonpos

/-- `φ ∈ phiSupport Φ f` if and only if `φ ∈ Φ` and `phiConjugate f φ ≤ 0`. -/
theorem mem_phiSupport_iff_phiConjugate_le_zero {Φ : Set (X → ℝ)} {f : X → EReal} {φ : X → ℝ}
    (hbot : ∀ x, f x ≠ ⊥) :
    φ ∈ phiSupport Φ f ↔ φ ∈ Φ ∧ phiConjugate f φ ≤ 0 := by
  rw [mem_phiSupport_iff, phiConjugate_le_zero_iff hbot]

/-- Convexity of `phiConjugate f` with respect to convex combinations of elementary functions. -/
theorem phiConjugate_convexComb_le (f : X → EReal) (φ₁ φ₂ : X → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    phiConjugate f (fun x ↦ t * φ₁ x + (1 - t) * φ₂ x) ≤
      (t : EReal) * phiConjugate f φ₁ + ((1 - t : ℝ) : EReal) * phiConjugate f φ₂ := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp
  have h1t : 0 < 1 - t := sub_pos.2 ht1'
  refine phiConjugate_le_iff.2 fun x ↦ ?_
  have h1 := sub_le_phiConjugate f φ₁ x
  have h2 := sub_le_phiConjugate f φ₂ x
  have hmul1 : (t : EReal) * ((φ₁ x : EReal) - f x) ≤ (t : EReal) * phiConjugate f φ₁ :=
    (EReal.coe_mul_le_coe_mul_iff ht0' _ _).2 h1
  have hmul2 : ((1 - t : ℝ) : EReal) * ((φ₂ x : EReal) - f x) ≤
      ((1 - t : ℝ) : EReal) * phiConjugate f φ₂ :=
    (EReal.coe_mul_le_coe_mul_iff h1t _ _).2 h2
  have hsplit : ((t * φ₁ x + (1 - t) * φ₂ x : ℝ) : EReal) - f x =
      (t : EReal) * ((φ₁ x : EReal) - f x) + ((1 - t : ℝ) : EReal) * ((φ₂ x : EReal) - f x) := by
    cases hfx : f x with
    | bot =>
      have hsub (a : ℝ) : (a : EReal) - ⊥ = ⊤ := by simp [sub_eq_add_neg]
      rw [hsub, hsub, hsub, EReal.coe_mul_top_of_pos ht0', EReal.coe_mul_top_of_pos h1t,
        EReal.top_add_top]
    | top =>
      have hsub (a : ℝ) : (a : EReal) - ⊤ = ⊥ := by simp [sub_eq_add_neg]
      rw [hsub, hsub, hsub, EReal.coe_mul_bot_of_pos ht0', EReal.coe_mul_bot_of_pos h1t,
        EReal.bot_add]
    | coe r =>
      norm_cast
      ring
  rw [hsplit]
  exact add_le_add hmul1 hmul2

/-- The `Φ`-biconjugate `f^{**}_Φ (x) = ⨆ φ ∈ Φ, ((φ x : EReal) - f^* (φ))` of `f : X → EReal`. -/
def phiBiconjugate (Φ : Set (X → ℝ)) (f : X → EReal) (x : X) : EReal :=
  ⨆ φ ∈ Φ, ((φ x : EReal) - phiConjugate f φ)

/-- Definitional expansion of `Convex.phiBiconjugate`. -/
theorem phiBiconjugate_def (Φ : Set (X → ℝ)) (f : X → EReal) (x : X) :
    phiBiconjugate Φ f x = ⨆ φ ∈ Φ, ((φ x : EReal) - phiConjugate f φ) := by
  unfold phiBiconjugate; rfl

/-- The `Φ`-biconjugate always minorizes `f` when `f` never takes `⊥`. -/
theorem phiBiconjugate_le (Φ : Set (X → ℝ)) {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) (x : X) :
    phiBiconjugate Φ f x ≤ f x := by
  rw [phiBiconjugate_def]
  refine iSup₂_le fun φ _ ↦ ?_
  have hle := sub_le_phiConjugate f φ x
  cases hfx : f x with
  | bot => exact absurd hfx (hbot x)
  | top => exact le_top
  | coe r =>
    rw [hfx] at hle
    cases hconj : phiConjugate f φ with
    | bot =>
      rw [hconj] at hle
      rw [← EReal.coe_sub] at hle
      exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
    | top => simp
    | coe s =>
      rw [hconj] at hle
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hle ⊢
      linarith

/-- The supremum of `Φ`-minorants is always bounded above by the `Φ`-biconjugate. -/
theorem iSup_phiSupport_le_phiBiconjugate (Φ : Set (X → ℝ)) {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (x : X) :
    (⨆ φ ∈ phiSupport Φ f, (φ x : EReal)) ≤ phiBiconjugate Φ f x := by
  rw [phiBiconjugate_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  have hle0 : phiConjugate f φ ≤ 0 := (mem_phiSupport_iff_phiConjugate_le_zero hbot).1 hφ |>.2
  have h1 : (φ x : EReal) ≤ (φ x : EReal) - phiConjugate f φ := by
    cases hconj : phiConjugate f φ with
    | bot => simp
    | top => rw [hconj] at hle0; exact absurd hle0 (by simp)
    | coe s =>
      rw [hconj] at hle0
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle0
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  exact h1.trans (le_biSup (fun ψ : X → ℝ ↦ (ψ x : EReal) - phiConjugate f ψ) hφ.1)

/-- When `Φ` is closed under addition of constants and `f` never takes `⊥`, the `Φ`-biconjugate
equals the pointwise supremum of `phiSupport Φ f`. -/
theorem phiBiconjugate_eq_iSup_phiSupport {Φ : Set (X → ℝ)} (hΦ : IsClosedUnderAddConst Φ)
    {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) (x : X) :
    phiBiconjugate Φ f x = ⨆ φ ∈ phiSupport Φ f, (φ x : EReal) := by
  refine le_antisymm ?_ (iSup_phiSupport_le_phiBiconjugate Φ hbot x)
  rw [phiBiconjugate_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  cases hconj : phiConjugate f φ with
  | top => simp
  | coe s =>
    have hmem : (fun y ↦ φ y - s) ∈ phiSupport Φ f := by
      refine ⟨hΦ.sub_const hφ s, fun y ↦ ?_⟩
      have hy := sub_le_phiConjugate f φ y
      rw [hconj] at hy
      cases hfy : f y with
      | bot => exact absurd hfy (hbot y)
      | top => exact le_top
      | coe r =>
        rw [hfy, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hy
        rw [EReal.coe_le_coe_iff]
        linarith
    have hle := le_biSup (fun ψ : X → ℝ ↦ (ψ x : EReal)) hmem
    simpa [EReal.coe_sub] using hle
  | bot =>
    have htop : ∀ y, f y = ⊤ := phiConjugate_eq_bot_iff.1 hconj
    rw [sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [top_le_iff, EReal.eq_top_iff_forall_lt]
    intro r
    have hmem : (fun y ↦ φ y + (r + 1 - φ x)) ∈ phiSupport Φ f :=
      ⟨hΦ φ hφ (r + 1 - φ x), fun y ↦ by rw [htop y]; exact le_top⟩
    have hlt : (r : EReal) < ((φ x + (r + 1 - φ x) : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]; linarith
    exact hlt.trans_le (le_biSup (fun ψ : X → ℝ ↦ (ψ x : EReal)) hmem)

/-- **Generalized Moreau Theorem (pointwise form)**: for a class `Φ` closed under addition of
constants and `f : X → EReal` never taking `⊥`, `f` is `Φ`-convex at `x₀` if and only if
`f x₀ = f^{**}_Φ x₀`. -/
theorem isPhiConvexAt_iff_phiBiconjugate_eq {Φ : Set (X → ℝ)} (hΦ : IsClosedUnderAddConst Φ)
    {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) (x₀ : X) :
    IsPhiConvexAt Φ f x₀ ↔ f x₀ = phiBiconjugate Φ f x₀ := by
  rw [isPhiConvexAt_def, phiBiconjugate_eq_iSup_phiSupport hΦ hbot x₀]

/-- **Generalized Moreau Theorem**: for a class `Φ` closed under addition of constants and
`f : X → EReal` never taking `⊥`, `f` is `Φ`-convex if and only if `f = f^{**}_Φ`. -/
theorem isPhiConvex_iff_phiBiconjugate_eq {Φ : Set (X → ℝ)} (hΦ : IsClosedUnderAddConst Φ)
    {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsPhiConvex Φ f ↔ ∀ x, f x = phiBiconjugate Φ f x :=
  forall_congr' fun x ↦ isPhiConvexAt_iff_phiBiconjugate_eq hΦ hbot x

end PhiConjugate

/-! ### 3. $\Phi$-Subdifferentials and $(\varepsilon, \Phi)$-Subdifferentials -/

section PhiSubdiff

variable {X : Type*}

/-- The `(ε, Φ)`-subdifferential of `f : X → EReal` at `x : X`: elements `φ ∈ Φ` with
`x ∈ effectiveDomain f` satisfying `f y - f x ≥ φ y - φ x - ε` for all `y : X`. -/
def phiEpsSubdiff (Φ : Set (X → ℝ)) (f : X → EReal) (ε : ℝ) (x : X) : Set (X → ℝ) :=
  {φ ∈ Φ | x ∈ effectiveDomain f ∧ ∀ y, f x + ((φ y - φ x - ε : ℝ) : EReal) ≤ f y}

/-- Definitional expansion of `Convex.phiEpsSubdiff`. -/
theorem phiEpsSubdiff_def (Φ : Set (X → ℝ)) (f : X → EReal) (ε : ℝ) (x : X) :
    phiEpsSubdiff Φ f ε x =
      {φ ∈ Φ | x ∈ effectiveDomain f ∧ ∀ y, f x + ((φ y - φ x - ε : ℝ) : EReal) ≤ f y} := by
  unfold phiEpsSubdiff; rfl

@[simp, grind =]
theorem mem_phiEpsSubdiff_iff {Φ : Set (X → ℝ)} {f : X → EReal} {ε : ℝ} {x : X} {φ : X → ℝ} :
    φ ∈ phiEpsSubdiff Φ f ε x ↔
      φ ∈ Φ ∧ x ∈ effectiveDomain f ∧ ∀ y, f x + ((φ y - φ x - ε : ℝ) : EReal) ≤ f y := by
  rw [phiEpsSubdiff_def]; rfl

/-- The exact `Φ`-subdifferential of `f` at `x`, equal to `phiEpsSubdiff Φ f 0 x`. -/
def phiSubdiff (Φ : Set (X → ℝ)) (f : X → EReal) (x : X) : Set (X → ℝ) :=
  phiEpsSubdiff Φ f 0 x

/-- Definitional expansion of `Convex.phiSubdiff`. -/
theorem phiSubdiff_def (Φ : Set (X → ℝ)) (f : X → EReal) (x : X) :
    phiSubdiff Φ f x = phiEpsSubdiff Φ f 0 x := by
  unfold phiSubdiff; rfl

@[simp, grind =]
theorem mem_phiSubdiff_iff {Φ : Set (X → ℝ)} {f : X → EReal} {x : X} {φ : X → ℝ} :
    φ ∈ phiSubdiff Φ f x ↔
      φ ∈ Φ ∧ x ∈ effectiveDomain f ∧ ∀ y, f x + ((φ y - φ x : ℝ) : EReal) ≤ f y := by
  simp [phiSubdiff_def]

/-- `phiEpsSubdiff` is monotone in `ε`. -/
theorem phiEpsSubdiff_mono {Φ : Set (X → ℝ)} {f : X → EReal} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    phiEpsSubdiff Φ f ε₁ x ⊆ phiEpsSubdiff Φ f ε₂ x := by
  intro φ hφ
  rw [mem_phiEpsSubdiff_iff] at hφ ⊢
  refine ⟨hφ.1, hφ.2.1, fun y ↦ le_trans ?_ (hφ.2.2 y)⟩
  exact add_le_add (le_refl _) (EReal.coe_le_coe_iff.2 (by linarith))

/-- Outside `effectiveDomain f`, `phiEpsSubdiff Φ f ε x` is empty. -/
theorem phiEpsSubdiff_eq_empty_of_notMem {Φ : Set (X → ℝ)} {f : X → EReal} {ε : ℝ} {x : X}
    (hx : x ∉ effectiveDomain f) : phiEpsSubdiff Φ f ε x = ∅ :=
  eq_empty_of_forall_notMem fun _ hφ ↦ hx ((mem_phiEpsSubdiff_iff.1 hφ).2.1)

/-- **Fenchel--Young characterization of `(ε, Φ)`-subgradients**: for `x ∈ effectiveDomain f` and
`φ ∈ Φ`, `φ ∈ phiEpsSubdiff Φ f ε x` if and only if `f x + f^* (φ) ≤ φ x + ε`. -/
theorem mem_phiEpsSubdiff_iff_add_phiConjugate_le {Φ : Set (X → ℝ)} {f : X → EReal} {ε : ℝ}
    {x : X} {φ : X → ℝ} (hx : x ∈ effectiveDomain f) (hφ : φ ∈ Φ) :
    φ ∈ phiEpsSubdiff Φ f ε x ↔ f x + phiConjugate f φ ≤ (φ x : EReal) + (ε : EReal) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = (r : EReal) := ⟨(f x).toReal, (EReal.coe_toReal hx.2 hx.1).symm⟩
  rw [mem_phiEpsSubdiff_iff, hr]
  simp only [hφ, hx, true_and]
  have hr_iff : (r : EReal) + phiConjugate f φ ≤ (φ x : EReal) + (ε : EReal) ↔
      phiConjugate f φ ≤ ((φ x + ε - r : ℝ) : EReal) := by
    cases hconj : phiConjugate f φ with
    | bot => simp [← EReal.coe_add]
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r), ← EReal.coe_add]
      exact iff_of_false (not_le_of_gt (EReal.coe_lt_top _)) (not_le_of_gt (EReal.coe_lt_top _))
    | coe s =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
  rw [hr_iff, phiConjugate_le_iff]
  refine forall_congr' fun y ↦ ?_
  cases hfy : f y with
  | bot =>
    have hsub : (φ y : EReal) - ⊥ = ⊤ := by simp [sub_eq_add_neg]
    rw [hsub, ← EReal.coe_add]
    exact iff_of_false (not_le_of_gt (EReal.bot_lt_coe _)) (not_le_of_gt (EReal.coe_lt_top _))
  | top => simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- The image `∂_{ε, Φ} f(X) = ⋃ x : X, phiEpsSubdiff Φ f ε x` of the `(ε, Φ)`-subdifferential. -/
def phiEpsSubdiffImage (Φ : Set (X → ℝ)) (f : X → EReal) (ε : ℝ) : Set (X → ℝ) :=
  ⋃ x : X, phiEpsSubdiff Φ f ε x

/-- Definitional expansion of `Convex.phiEpsSubdiffImage`. -/
theorem phiEpsSubdiffImage_def (Φ : Set (X → ℝ)) (f : X → EReal) (ε : ℝ) :
    phiEpsSubdiffImage Φ f ε = ⋃ x : X, phiEpsSubdiff Φ f ε x := by
  unfold phiEpsSubdiffImage; rfl

@[simp, grind =]
theorem mem_phiEpsSubdiffImage_iff {Φ : Set (X → ℝ)} {f : X → EReal} {ε : ℝ} {φ : X → ℝ} :
    φ ∈ phiEpsSubdiffImage Φ f ε ↔ ∃ x : X, φ ∈ phiEpsSubdiff Φ f ε x := by
  simp [phiEpsSubdiffImage_def]

/-- Characterization of the effective domain of `phiConjugate f` inside `Φ` as the intersection
over `ε > 0` of `phiEpsSubdiffImage Φ f ε`. -/
theorem effectiveDomain_phiConjugate_inter_eq_iInter_phiEpsSubdiffImage (Φ : Set (X → ℝ))
    {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    {φ ∈ Φ | φ ∈ effectiveDomain (phiConjugate f)} =
      ⋂ (ε : ℝ) (_ : 0 < ε), phiEpsSubdiffImage Φ f ε := by
  ext φ
  simp only [mem_ofPred_eq, mem_effectiveDomain_iff, mem_iInter, mem_phiEpsSubdiffImage_iff]
  constructor
  · rintro ⟨hφ, hnebot, hnetop⟩ ε hε
    obtain ⟨s, hs⟩ : ∃ s : ℝ, phiConjugate f φ = (s : EReal) :=
      ⟨(phiConjugate f φ).toReal, (EReal.coe_toReal hnetop hnebot).symm⟩
    have hlt : ((s - ε : ℝ) : EReal) < phiConjugate f φ := by
      rw [hs, EReal.coe_lt_coe_iff]; linarith
    rw [phiConjugate_def, lt_iSup_iff] at hlt
    obtain ⟨x, hxlt⟩ := hlt
    have hxtop : f x ≠ ⊤ := by
      intro htop
      rw [htop] at hxlt
      have hsub : (φ x : EReal) - ⊤ = ⊥ := by simp [sub_eq_add_neg]
      rw [hsub] at hxlt
      exact not_lt_bot hxlt
    have hxdom : x ∈ effectiveDomain f := ⟨hbot x, hxtop⟩
    refine ⟨x, (mem_phiEpsSubdiff_iff_add_phiConjugate_le hxdom hφ).2 ?_⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = (r : EReal) :=
      ⟨(f x).toReal, (EReal.coe_toReal hxtop (hbot x)).symm⟩
    rw [hr] at hxlt ⊢
    rw [hs]
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hxlt
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · intro h
    obtain ⟨x, hx⟩ := h 1 zero_lt_one
    have hx' := mem_phiEpsSubdiff_iff.1 hx
    have hφ : φ ∈ Φ := hx'.1
    have hxdom : x ∈ effectiveDomain f := hx'.2.1
    have hle := (mem_phiEpsSubdiff_iff_add_phiConjugate_le hxdom hφ).1 hx
    refine ⟨hφ, phiConjugate_ne_bot_of_ne_top hxdom.2 φ, ?_⟩
    intro htop
    rw [htop, EReal.add_top_of_ne_bot hxdom.1, ← EReal.coe_add] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))

end PhiSubdiff

/-! ### 4. The Intersection Property -/

section IntersectionProperty

variable {X : Type*}

/-- Two real-valued functions `φ₁, φ₂ : X → ℝ` have the *intersection property* at level `α : ℝ`
if for every `t ∈ [0, 1]`, the strict sublevel set `{x | t * φ₁ x + (1 - t) * φ₂ x < α}` is
disjoint from `{x | φ₁ x < α}` or from `{x | φ₂ x < α}`. -/
def HasIntersectionProperty (φ₁ φ₂ : X → ℝ) (α : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ({x | t * φ₁ x + (1 - t) * φ₂ x < α} ∩ {x | φ₁ x < α} = ∅) ∨
      ({x | t * φ₁ x + (1 - t) * φ₂ x < α} ∩ {x | φ₂ x < α} = ∅)

/-- Definitional expansion of `Convex.HasIntersectionProperty`. -/
theorem hasIntersectionProperty_def (φ₁ φ₂ : X → ℝ) (α : ℝ) :
    HasIntersectionProperty φ₁ φ₂ α ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ({x | t * φ₁ x + (1 - t) * φ₂ x < α} ∩ {x | φ₁ x < α} = ∅) ∨
          ({x | t * φ₁ x + (1 - t) * φ₂ x < α} ∩ {x | φ₂ x < α} = ∅) := Iff.rfl

/-- `HasIntersectionProperty` is symmetric in `φ₁` and `φ₂`. -/
theorem HasIntersectionProperty.symm {φ₁ φ₂ : X → ℝ} {α : ℝ}
    (h : HasIntersectionProperty φ₁ φ₂ α) : HasIntersectionProperty φ₂ φ₁ α := by
  intro t ht
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcomb : ∀ x, (1 - t) * φ₁ x + (1 - (1 - t)) * φ₂ x = t * φ₂ x + (1 - t) * φ₁ x :=
    fun x ↦ by ring
  simpa only [hcomb] using (h (1 - t) ht').symm

/-- If `φ₁ x ≥ α` for all `x`, then `φ₁` and `φ₂` have the intersection property at level `α`. -/
theorem hasIntersectionProperty_of_ge {φ₁ φ₂ : X → ℝ} {α : ℝ} (h : ∀ x, α ≤ φ₁ x) :
    HasIntersectionProperty φ₁ φ₂ α := by
  intro t _
  left
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro _
  exact h x

/-- **Characterization of the intersection property** (Syga 2018; Bednarczuk--Syga 2021):
`φ₁` and `φ₂` have the intersection property at level `α` if and only if there exists
`t₀ ∈ [0, 1]` such that `t₀ * φ₁ x + (1 - t₀) * φ₂ x ≥ α` for all `x : X`. -/
theorem hasIntersectionProperty_iff_exists_convexComb_ge (φ₁ φ₂ : X → ℝ) (α : ℝ) :
    HasIntersectionProperty φ₁ φ₂ α ↔
      ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, ∀ x, α ≤ t₀ * φ₁ x + (1 - t₀) * φ₂ x := by
  constructor
  · intro h
    have hdisj : ∀ x, ¬ (φ₁ x < α ∧ φ₂ x < α) := by
      intro x ⟨h1, h2⟩
      rcases h 0 ⟨le_refl 0, zero_le_one⟩ with hL | hR
      · have hx : x ∈ {y | (0 : ℝ) * φ₁ y + (1 - 0) * φ₂ y < α} ∩ {y | φ₁ y < α} := by
          simpa using And.intro h2 h1
        rw [hL] at hx
        exact hx
      · have hx : x ∈ {y | (0 : ℝ) * φ₁ y + (1 - 0) * φ₂ y < α} ∩ {y | φ₂ y < α} := by
          simpa using And.intro h2 h2
        rw [hR] at hx
        exact hx
    let A₁ : Set ℝ := ⋂ (x : X) (_ : φ₁ x < α), {t : ℝ | α ≤ t * φ₁ x + (1 - t) * φ₂ x}
    let A₂ : Set ℝ := ⋂ (x : X) (_ : φ₂ x < α), {t : ℝ | α ≤ t * φ₁ x + (1 - t) * φ₂ x}
    have hA₁_closed : IsClosed A₁ := by
      refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_le continuous_const
        ((continuous_id.mul continuous_const).add
          ((continuous_const.sub continuous_id).mul continuous_const))
    have hA₂_closed : IsClosed A₂ := by
      refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_le continuous_const
        ((continuous_id.mul continuous_const).add
          ((continuous_const.sub continuous_id).mul continuous_const))
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ A₁ := by
      refine ⟨⟨le_refl 0, zero_le_one⟩, ?_⟩
      simp only [A₁, mem_iInter, mem_ofPred_eq, zero_mul, sub_zero, one_mul, zero_add]
      intro x hx1
      by_contra hlt
      exact hdisj x ⟨hx1, not_le.1 hlt⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ A₂ := by
      refine ⟨⟨zero_le_one, le_refl 1⟩, ?_⟩
      simp only [A₂, mem_iInter, mem_ofPred_eq, one_mul, sub_self, zero_mul, add_zero]
      intro x hx2
      by_contra hlt
      exact hdisj x ⟨not_le.1 hlt, hx2⟩
    have hcover : Set.Icc (0 : ℝ) 1 ⊆ A₁ ∪ A₂ := by
      intro t ht
      rcases h t ht with hL | hR
      · left
        simp only [A₁, mem_iInter, mem_ofPred_eq]
        intro x hx1
        by_contra hlt
        have hx : x ∈ {y | t * φ₁ y + (1 - t) * φ₂ y < α} ∩ {y | φ₁ y < α} :=
          ⟨not_le.1 hlt, hx1⟩
        rw [hL] at hx
        exact hx
      · right
        simp only [A₂, mem_iInter, mem_ofPred_eq]
        intro x hx2
        by_contra hlt
        have hx : x ∈ {y | t * φ₁ y + (1 - t) * φ₂ y < α} ∩ {y | φ₂ y < α} :=
          ⟨not_le.1 hlt, hx2⟩
        rw [hR] at hx
        exact hx
    have hconn : IsConnected (Set.Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
    have hne : ((Set.Icc (0 : ℝ) 1 ∩ A₁) ∩ (Set.Icc (0 : ℝ) 1 ∩ A₂)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub_compl : Set.Icc (0 : ℝ) 1 ⊆ A₁ᶜ ∪ A₂ᶜ := by
        intro s hs
        by_contra hnot
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
        have hmem : s ∈ (Set.Icc (0 : ℝ) 1 ∩ A₁) ∩ (Set.Icc (0 : ℝ) 1 ∩ A₂) :=
          ⟨⟨hs, hnot.1⟩, ⟨hs, hnot.2⟩⟩
        rw [hemp] at hmem
        exact hmem
      have h0_nA2 : (0 : ℝ) ∉ A₂ := by
        intro h0A2
        have hmem : (0 : ℝ) ∈ (Set.Icc (0 : ℝ) 1 ∩ A₁) ∩ (Set.Icc (0 : ℝ) 1 ∩ A₂) :=
          ⟨h0_mem, ⟨h0_mem.1, h0A2⟩⟩
        rw [hemp] at hmem
        exact hmem
      have h1_nA1 : (1 : ℝ) ∉ A₁ := by
        intro h1A1
        have hmem : (1 : ℝ) ∈ (Set.Icc (0 : ℝ) 1 ∩ A₁) ∩ (Set.Icc (0 : ℝ) 1 ∩ A₂) :=
          ⟨⟨h1_mem.1, h1A1⟩, h1_mem⟩
        rw [hemp] at hmem
        exact hmem
      obtain ⟨s, hs, hs1, hs2⟩ := hconn.isPreconnected A₁ᶜ A₂ᶜ
        hA₁_closed.isOpen_compl hA₂_closed.isOpen_compl hsub_compl
        ⟨1, h1_mem.1, h1_nA1⟩ ⟨0, h0_mem.1, h0_nA2⟩
      rcases hcover hs with hsA1 | hsA2
      · exact hs1 hsA1
      · exact hs2 hsA2
    obtain ⟨t₀, ⟨ht₀, ht₀1⟩, ⟨_, ht₀2⟩⟩ := hne
    refine ⟨t₀, ht₀, fun x ↦ ?_⟩
    by_cases h1 : φ₁ x < α
    · exact (mem_iInter.1 (mem_iInter.1 ht₀1 x) h1)
    · by_cases h2 : φ₂ x < α
      · exact (mem_iInter.1 (mem_iInter.1 ht₀2 x) h2)
      · push Not at h1 h2
        nlinarith [ht₀.1, ht₀.2]
  · rintro ⟨t₀, ht₀, hge⟩ t ht
    rcases le_total t t₀ with hle | hle
    · left
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hlt
      by_contra h1
      have h1' : φ₁ x < α := not_le.1 h1
      have h2' : φ₁ x ≤ φ₂ x := by
        by_contra hlt2
        push Not at hlt2
        have : t₀ * φ₁ x + (1 - t₀) * φ₂ x < α := by nlinarith [ht₀.1, ht₀.2]
        linarith [hge x]
      have : t₀ * φ₁ x + (1 - t₀) * φ₂ x ≤ t * φ₁ x + (1 - t) * φ₂ x := by nlinarith
      linarith [hge x]
    · right
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hlt
      by_contra h2
      have h2' : φ₂ x < α := not_le.1 h2
      have h1' : φ₂ x ≤ φ₁ x := by
        by_contra hlt1
        push Not at hlt1
        have : t₀ * φ₁ x + (1 - t₀) * φ₂ x < α := by nlinarith [ht₀.1, ht₀.2]
        linarith [hge x]
      have : t₀ * φ₁ x + (1 - t₀) * φ₂ x ≤ t * φ₁ x + (1 - t) * φ₂ x := by nlinarith
      linarith [hge x]

end IntersectionProperty

/-! ### 5. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete witness: the function `x ↦ x ^ 2` on `ℝ` is `Φ`-convex for the class of affine
functions `{fun x ↦ a * x + c | a c : ℝ}`, with `0` as an exact `Φ`-subgradient at `0`. -/
theorem exists_affine_phiConvex_sq_witness :
    let Φ : Set (ℝ → ℝ) := {φ | ∃ a c : ℝ, φ = fun x ↦ a * x + c}
    let f : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    IsClosedUnderAddConst Φ ∧ IsPhiConvex Φ f ∧ (0 : ℝ → ℝ) ∈ phiSubdiff Φ f 0 := by
  intro Φ f
  have hcl : IsClosedUnderAddConst Φ := by
    rintro _ ⟨a, c, rfl⟩ d
    exact ⟨a, c + d, by ext x; ring⟩
  have hbot : ∀ x : ℝ, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hconv : IsPhiConvex Φ f := by
    rw [isPhiConvex_iff_phiBiconjugate_eq hcl hbot]
    intro x
    refine le_antisymm ?_ (phiBiconjugate_le Φ hbot x)
    have hmem : (fun y : ℝ ↦ (2 * x) * y + (-x ^ 2)) ∈ Φ := ⟨2 * x, -x ^ 2, rfl⟩
    have hconj : phiConjugate f (fun y : ℝ ↦ (2 * x) * y + (-x ^ 2)) ≤ 0 := by
      refine phiConjugate_le_iff.2 fun y ↦ ?_
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (y - x)]
    have h1 : (f x : EReal) ≤
        (((2 * x) * x + (-x ^ 2) : ℝ) : EReal) -
          phiConjugate f (fun y : ℝ ↦ (2 * x) * y + (-x ^ 2)) := by
      have hx_eq : (2 * x) * x + (-x ^ 2) = x ^ 2 := by ring
      rw [hx_eq]
      cases hc : phiConjugate f (fun y : ℝ ↦ (2 * x) * y + (-x ^ 2)) with
      | bot => rw [EReal.coe_sub_bot]; exact le_top
      | top => rw [hc] at hconj; exact absurd hconj (by simp)
      | coe s =>
        rw [hc] at hconj
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hconj
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    exact h1.trans (le_biSup (fun φ : ℝ → ℝ ↦ (φ x : EReal) - phiConjugate f φ) hmem)
  have hsub : (0 : ℝ → ℝ) ∈ phiSubdiff Φ f 0 := by
    rw [mem_phiSubdiff_iff]
    refine ⟨⟨0, 0, by ext x; simp⟩, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, fun y ↦ ?_⟩
    simp only [f, Pi.zero_apply, sub_self, EReal.coe_zero, add_zero, zero_pow two_ne_zero]
    exact EReal.coe_le_coe_iff.2 (sq_nonneg y)
  exact ⟨hcl, hconv, hsub⟩

/-- Concrete positive and negative witnesses for `HasIntersectionProperty`: `x ↦ x` and `x ↦ -x`
have the intersection property at level `0`, whereas `x ↦ x - 1` and `x ↦ -x - 1` do not. -/
theorem hasIntersectionProperty_witnesses :
    HasIntersectionProperty (fun x : ℝ ↦ x) (fun x : ℝ ↦ -x) 0 ∧
      ¬ HasIntersectionProperty (fun x : ℝ ↦ x - 1) (fun x : ℝ ↦ -x - 1) 0 := by
  constructor
  · rw [hasIntersectionProperty_iff_exists_convexComb_ge]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun x ↦ by linarith⟩
  · rw [hasIntersectionProperty_iff_exists_convexComb_ge]
    rintro ⟨t₀, _, hge⟩
    have := hge 0
    linarith

end Witnesses

end Convex

end
