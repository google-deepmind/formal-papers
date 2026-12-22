/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Convex Envelopes: $\ell_1/\ell_0$ and Fazel's Nuclear-Norm/Rank Theorem

Coordinate-free API for convex minorants and convex envelopes on real vector spaces, followed by
two foundational convex relaxation theorems proved via a unified Abel-summation argument:

1. **General API**: `Convex.IsConvexMinorantOn` and `Convex.IsConvexEnvelopeOn`, with uniqueness
   (`eqOn`), self-envelope (`of_convexOn`), scaling (`smul`), additive shift (`add_const`),
   monotonicity (`mono`), supremum representation (`eq_sSup`), linear-equivalence transport
   (`comp_linearEquiv`), and Jensen convex-combination bound (`le_sum_of_convexComb`).
2. **Vector $\ell_1/\ell_0$**: `Convex.l0Card`, `Convex.l1Norm`, `Convex.linfUnitCube`, and
   `Convex.isConvexEnvelopeOn_l1Norm_l0Card` for arbitrary `[Fintype n]`.
3. **Fazel's theorem (2002)**: `Convex.spectralUnitBall` and
   `Convex.isConvexEnvelopeOn_nuclear_rank` showing that
   `TauCeti.UnitarilyInvariantSeminorm.nuclear` is the convex envelope of `Matrix.rank` on the
   spectral unit ball for arbitrary `[Fintype m] [Fintype n] [DecidableEq n]`.
4. **Non-vacuity and strict separation witnesses**: explicit `Fin 2` witnesses showing that
   `l0Card` and `Matrix.rank` are not convex on their unit balls and satisfy `1 < 2` at
   `fun _ ↦ 1 / 2` and `(1 / 2 : ℝ) • 1`.

## Main declarations

* `Convex.IsConvexMinorantOn`, `Convex.isConvexMinorantOn_def`,
  `Convex.IsConvexMinorantOn.of_convexOn`, `Convex.IsConvexMinorantOn.smul`,
  `Convex.IsConvexMinorantOn.add_const`, `Convex.IsConvexMinorantOn.add`,
  `Convex.IsConvexMinorantOn.sup`, `Convex.IsConvexMinorantOn.le_sum_of_convexComb`,
  `Convex.IsConvexMinorantOn.comp_linearMap`, `Convex.IsConvexMinorantOn.comp_linearEquiv`.
* `Convex.IsConvexEnvelopeOn`, `Convex.isConvexEnvelopeOn_def`, `Convex.isConvexEnvelopeOn_iff`,
  `Convex.IsConvexEnvelopeOn.eqOn`, `Convex.IsConvexEnvelopeOn.congr`,
  `Convex.IsConvexEnvelopeOn.of_convexOn`, `Convex.IsConvexEnvelopeOn.smul`,
  `Convex.IsConvexEnvelopeOn.add_const`, `Convex.IsConvexEnvelopeOn.mono`,
  `Convex.IsConvexEnvelopeOn.eq_sSup`, `Convex.IsConvexEnvelopeOn.comp_linearEquiv`,
  `Convex.isConvexEnvelopeOn_comp_linearEquiv_iff`.
* `Convex.l0Card`, `Convex.l0Card_def`, `Convex.l0Card_zero`, `Convex.l0Card_le_card`,
  `Convex.l0Card_eq_card_filter`, `Convex.l1Norm`, `Convex.l1Norm_def`, `Convex.linfUnitCube`,
  `Convex.convex_linfUnitCube`, `Convex.convexOn_l1Norm`, `Convex.l1Norm_le_l0Card`,
  `Convex.isConvexEnvelopeOn_l1Norm_l0Card`.
* `Convex.spectralUnitBall`, `Convex.spectralUnitBall_def`, `Convex.mem_spectralUnitBall`,
  `Convex.mem_spectralUnitBall_iff_opNorm`, `Convex.mem_spectralUnitBall_iff_l2_opNorm`,
  `Convex.convex_spectralUnitBall`, `Convex.convexOn_nuclear_on_spectralUnitBall`,
  `Convex.nuclear_le_rank_mul_opNorm`, `Convex.nuclear_le_rank_on_spectralUnitBall`,
  `Convex.isConvexEnvelopeOn_nuclear_rank`.
* `Convex.not_convexOn_l0Card_fin_two`, `Convex.not_isConvexEnvelopeOn_l0Card_self_fin_two`,
  `Convex.l1Norm_lt_l0Card_half_ones_fin_two`, `Convex.not_convexOn_rank_fin_two`,
  `Convex.not_isConvexEnvelopeOn_rank_self_fin_two`, `Convex.nuclear_lt_rank_half_one_fin_two`.
-/

@[expose] public section

namespace Convex

open TauCeti.UnitarilyInvariantSeminorm (nuclear opNorm)

/-! ### 1. General Convex Minorant and Convex Envelope API -/

section GeneralAPI

variable {E E' : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid E'] [Module ℝ E']
variable {C C₁ C₂ : Set E} {f f₁ f₂ g g₁ g₂ k : E → ℝ} {c a : ℝ}

/-- A function `g : E → ℝ` is a convex minorant of `f : E → ℝ` on `C : Set E` if `g` is convex on
`C` and satisfies `g x ≤ f x` for every `x ∈ C`. -/
def IsConvexMinorantOn (C : Set E) (f g : E → ℝ) : Prop :=
  ConvexOn ℝ C g ∧ ∀ x ∈ C, g x ≤ f x

/-- Definitional expansion of `Convex.IsConvexMinorantOn`. -/
theorem isConvexMinorantOn_def (C : Set E) (f g : E → ℝ) :
    IsConvexMinorantOn C f g ↔ ConvexOn ℝ C g ∧ ∀ x ∈ C, g x ≤ f x := Iff.rfl

/-- The minorant `g` is convex on `C`. -/
theorem IsConvexMinorantOn.convexOn (h : IsConvexMinorantOn C f g) : ConvexOn ℝ C g := h.1

/-- The domain `C` of a convex minorant is convex. -/
theorem IsConvexMinorantOn.convex (h : IsConvexMinorantOn C f g) : Convex ℝ C := h.1.1

/-- Pointwise inequality `g x ≤ f x` for `x ∈ C`. -/
theorem IsConvexMinorantOn.le_of_mem (h : IsConvexMinorantOn C f g) {x : E} (hx : x ∈ C) :
    g x ≤ f x := h.2 x hx

/-- Any convex function on `C` is a convex minorant of itself. -/
theorem IsConvexMinorantOn.of_convexOn (hf : ConvexOn ℝ C f) : IsConvexMinorantOn C f f :=
  ⟨hf, fun _ _ ↦ le_rfl⟩

/-- Every constant lower bound on a convex set `C` is a convex minorant. -/
theorem IsConvexMinorantOn.const (hC : Convex ℝ C) (hc : ∀ x ∈ C, c ≤ f x) :
    IsConvexMinorantOn C f (fun _ ↦ c) := ⟨convexOn_const c hC, hc⟩

/-- Restricting a convex minorant to a convex subset `C₁ ⊆ C₂`. -/
theorem IsConvexMinorantOn.mono_set (hsub : C₁ ⊆ C₂) (hC₁ : Convex ℝ C₁)
    (h : IsConvexMinorantOn C₂ f g) : IsConvexMinorantOn C₁ f g :=
  ⟨h.1.subset hsub hC₁, fun x hx ↦ h.2 x (hsub hx)⟩

/-- Monotonicity of convex minorants in the majorized function. -/
theorem IsConvexMinorantOn.mono_fun (hle : ∀ x ∈ C, f₁ x ≤ f₂ x)
    (h : IsConvexMinorantOn C f₁ g) : IsConvexMinorantOn C f₂ g :=
  ⟨h.1, fun x hx ↦ (h.2 x hx).trans (hle x hx)⟩

/-- Congruence of `IsConvexMinorantOn` under pointwise equality on `C`. -/
theorem IsConvexMinorantOn.congr (hf : Set.EqOn f₁ f₂ C) (hg : Set.EqOn g₁ g₂ C)
    (h : IsConvexMinorantOn C f₁ g₁) : IsConvexMinorantOn C f₂ g₂ :=
  ⟨h.1.congr hg, fun x hx ↦ by rw [← hg hx, ← hf hx]; exact h.2 x hx⟩

/-- Scaling a convex minorant by a nonnegative scalar `c ≥ 0`. -/
theorem IsConvexMinorantOn.smul (hc : 0 ≤ c) (h : IsConvexMinorantOn C f g) :
    IsConvexMinorantOn C (fun x ↦ c * f x) (fun x ↦ c * g x) :=
  ⟨h.1.smul hc, fun x hx ↦ mul_le_mul_of_nonneg_left (h.2 x hx) hc⟩

/-- Adding a constant preserves convex minorants. -/
theorem IsConvexMinorantOn.add_const (a : ℝ) (h : IsConvexMinorantOn C f g) :
    IsConvexMinorantOn C (fun x ↦ f x + a) (fun x ↦ g x + a) :=
  ⟨h.1.add_const a, fun x hx ↦ add_le_add (h.2 x hx) le_rfl⟩

/-- Sum of two convex minorants is a convex minorant of the sum. -/
theorem IsConvexMinorantOn.add (h₁ : IsConvexMinorantOn C f₁ g₁)
    (h₂ : IsConvexMinorantOn C f₂ g₂) :
    IsConvexMinorantOn C (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) :=
  ⟨h₁.1.add h₂.1, fun x hx ↦ add_le_add (h₁.2 x hx) (h₂.2 x hx)⟩

/-- Pointwise maximum of two convex minorants of `f` on `C` is a convex minorant of `f` on `C`. -/
theorem IsConvexMinorantOn.sup (h₁ : IsConvexMinorantOn C f g₁)
    (h₂ : IsConvexMinorantOn C f g₂) : IsConvexMinorantOn C f (fun x ↦ max (g₁ x) (g₂ x)) :=
  ⟨h₁.1.sup h₂.1, fun x hx ↦ max_le (h₁.2 x hx) (h₂.2 x hx)⟩

/-- Pulling back a convex minorant along a linear map `T : E' →ₗ[ℝ] E`. -/
theorem IsConvexMinorantOn.comp_linearMap (T : E' →ₗ[ℝ] E) (h : IsConvexMinorantOn C f g) :
    IsConvexMinorantOn (T ⁻¹' C) (f ∘ T) (g ∘ T) :=
  ⟨h.1.comp_linearMap T, fun x hx ↦ h.2 (T x) hx⟩

/-- Pulling back a convex minorant along a linear equivalence `e : E' ≃ₗ[ℝ] E`. -/
theorem IsConvexMinorantOn.comp_linearEquiv (e : E' ≃ₗ[ℝ] E) (h : IsConvexMinorantOn C f g) :
    IsConvexMinorantOn (e ⁻¹' C) (f ∘ e) (g ∘ e) :=
  h.comp_linearMap e.toLinearMap

/-- Invariance of `IsConvexMinorantOn` under a linear equivalence `e : E' ≃ₗ[ℝ] E`. -/
theorem isConvexMinorantOn_comp_linearEquiv_iff (e : E' ≃ₗ[ℝ] E) :
    IsConvexMinorantOn (e ⁻¹' C) (f ∘ e) (g ∘ e) ↔ IsConvexMinorantOn C f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearEquiv e⟩
  have h' := h.comp_linearEquiv e.symm
  rw [show e.symm ⁻¹' (e ⁻¹' C) = C by ext x; simp] at h'
  exact h'.congr (fun x _ ↦ by simp) (fun x _ ↦ by simp)

/-- A function `g : E → ℝ` is the convex envelope (greatest convex minorant) of `f : E → ℝ` on
`C : Set E` if `g` is a convex minorant of `f` on `C` and dominates every other convex minorant
`h` of `f` on `C` pointwise on `C`. -/
def IsConvexEnvelopeOn (C : Set E) (f g : E → ℝ) : Prop :=
  IsConvexMinorantOn C f g ∧ ∀ h, IsConvexMinorantOn C f h → ∀ x ∈ C, h x ≤ g x

/-- Definitional expansion of `Convex.IsConvexEnvelopeOn`. -/
theorem isConvexEnvelopeOn_def (C : Set E) (f g : E → ℝ) :
    IsConvexEnvelopeOn C f g ↔
      IsConvexMinorantOn C f g ∧ ∀ h, IsConvexMinorantOn C f h → ∀ x ∈ C, h x ≤ g x := Iff.rfl

/-- Explicit characterization of `Convex.IsConvexEnvelopeOn` expanding `IsConvexMinorantOn`. -/
theorem isConvexEnvelopeOn_iff (C : Set E) (f g : E → ℝ) :
    IsConvexEnvelopeOn C f g ↔
      (ConvexOn ℝ C g ∧ ∀ x ∈ C, g x ≤ f x) ∧
        ∀ h, ConvexOn ℝ C h → (∀ x ∈ C, h x ≤ f x) → ∀ x ∈ C, h x ≤ g x := by
  simp only [isConvexEnvelopeOn_def, isConvexMinorantOn_def, and_imp]

/-- A convex envelope of `f` on `C` is a convex minorant of `f` on `C`. -/
theorem IsConvexEnvelopeOn.isConvexMinorantOn (h : IsConvexEnvelopeOn C f g) :
    IsConvexMinorantOn C f g := h.1

/-- A convex envelope of `f` on `C` is convex on `C`. -/
theorem IsConvexEnvelopeOn.convexOn (h : IsConvexEnvelopeOn C f g) : ConvexOn ℝ C g := h.1.1

/-- Pointwise minorant bound `g x ≤ f x` for `x ∈ C`. -/
theorem IsConvexEnvelopeOn.le_of_mem (h : IsConvexEnvelopeOn C f g) {x : E} (hx : x ∈ C) :
    g x ≤ f x := h.1.2 x hx

/-- Maximality of the convex envelope against any convex minorant `k` of `f` on `C`. -/
theorem IsConvexEnvelopeOn.le_of_isConvexMinorantOn (hg : IsConvexEnvelopeOn C f g)
    (hk : IsConvexMinorantOn C f k) {x : E} (hx : x ∈ C) : k x ≤ g x := hg.2 k hk x hx

/-- Uniqueness of the convex envelope on `C`: any two convex envelopes agree on `C`. -/
theorem IsConvexEnvelopeOn.eqOn (h₁ : IsConvexEnvelopeOn C f g₁) (h₂ : IsConvexEnvelopeOn C f g₂) :
    Set.EqOn g₁ g₂ C :=
  fun x hx ↦ le_antisymm (h₂.2 g₁ h₁.1 x hx) (h₁.2 g₂ h₂.1 x hx)

/-- Congruence of `IsConvexEnvelopeOn` under pointwise equality on `C`. -/
theorem IsConvexEnvelopeOn.congr (hf : Set.EqOn f₁ f₂ C) (hg : Set.EqOn g₁ g₂ C)
    (h : IsConvexEnvelopeOn C f₁ g₁) : IsConvexEnvelopeOn C f₂ g₂ := by
  refine ⟨h.1.congr hf hg, fun k hk x hx ↦ ?_⟩
  rw [← hg hx]
  exact h.2 k (hk.congr hf.symm (Set.eqOn_refl k C)) x hx

/-- Every convex function on `C` is its own convex envelope on `C`. -/
theorem IsConvexEnvelopeOn.of_convexOn (hf : ConvexOn ℝ C f) : IsConvexEnvelopeOn C f f :=
  ⟨.of_convexOn hf, fun _ hk x hx ↦ hk.2 x hx⟩

/-- Nonnegative homogeneity of convex envelopes: for `0 ≤ c`, if `g` is the convex envelope of
`f` on `C`, then `c * g` is the convex envelope of `c * f` on `C`. -/
theorem IsConvexEnvelopeOn.smul (hc : 0 ≤ c) (h : IsConvexEnvelopeOn C f g) :
    IsConvexEnvelopeOn C (fun x ↦ c * f x) (fun x ↦ c * g x) := by
  refine ⟨h.1.smul hc, fun k hk x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa using hk.2 x hx
  · have hk' : IsConvexMinorantOn C f (fun y ↦ c⁻¹ * k y) :=
      (hk.smul (inv_nonneg.mpr hcpos.le)).congr
        (fun y _ ↦ by field_simp [hcpos.ne']) (Set.eqOn_refl _ C)
    simpa [mul_inv_cancel_left₀ hcpos.ne'] using
      mul_le_mul_of_nonneg_left (h.2 _ hk' x hx) hcpos.le

/-- Additive translation invariance of convex envelopes. -/
theorem IsConvexEnvelopeOn.add_const (a : ℝ) (h : IsConvexEnvelopeOn C f g) :
    IsConvexEnvelopeOn C (fun x ↦ f x + a) (fun x ↦ g x + a) := by
  refine ⟨h.1.add_const a, fun k hk x hx ↦ ?_⟩
  have hk' : IsConvexMinorantOn C f (fun y ↦ k y + -a) :=
    (hk.add_const (-a)).congr (fun y _ ↦ by ring) (Set.eqOn_refl _ C)
  linarith [h.2 _ hk' x hx]

/-- Monotonicity of convex envelopes: if `f₁ ≤ f₂` on `C`, then `g₁ ≤ g₂` on `C`. -/
theorem IsConvexEnvelopeOn.mono (h₁ : IsConvexEnvelopeOn C f₁ g₁) (h₂ : IsConvexEnvelopeOn C f₂ g₂)
    (hle : ∀ x ∈ C, f₁ x ≤ f₂ x) : ∀ x ∈ C, g₁ x ≤ g₂ x :=
  h₂.2 g₁ (h₁.1.mono_fun hle)

/-- Supremum representation of the convex envelope: at every `x ∈ C`, `g x` equals the real
supremum of `{y : ℝ | ∃ k, IsConvexMinorantOn C f k ∧ k x = y}`, attained at `g`. -/
theorem IsConvexEnvelopeOn.eq_sSup (h : IsConvexEnvelopeOn C f g) {x : E} (hx : x ∈ C) :
    g x = sSup {y : ℝ | ∃ k, IsConvexMinorantOn C f k ∧ k x = y} := by
  have hmax : IsGreatest {y : ℝ | ∃ k, IsConvexMinorantOn C f k ∧ k x = y} (g x) :=
    ⟨⟨g, h.1, rfl⟩, fun _ ⟨k, hk, heq⟩ ↦ heq ▸ h.2 k hk x hx⟩
  exact hmax.csSup_eq.symm

/-- Transport of convex envelopes along a linear equivalence `e : E' ≃ₗ[ℝ] E`. -/
theorem IsConvexEnvelopeOn.comp_linearEquiv (e : E' ≃ₗ[ℝ] E) (h : IsConvexEnvelopeOn C f g) :
    IsConvexEnvelopeOn (e ⁻¹' C) (f ∘ e) (g ∘ e) := by
  refine ⟨h.1.comp_linearEquiv e, fun k hk x hx ↦ ?_⟩
  have hpull := hk.comp_linearEquiv e.symm
  rw [show e.symm ⁻¹' (e ⁻¹' C) = C by ext y; simp] at hpull
  simpa using h.2 (k ∘ e.symm) (hpull.congr (fun y _ ↦ by simp) (Set.eqOn_refl _ C)) (e x) hx

/-- Invariance of `IsConvexEnvelopeOn` under a linear equivalence `e : E' ≃ₗ[ℝ] E`. -/
theorem isConvexEnvelopeOn_comp_linearEquiv_iff (e : E' ≃ₗ[ℝ] E) :
    IsConvexEnvelopeOn (e ⁻¹' C) (f ∘ e) (g ∘ e) ↔ IsConvexEnvelopeOn C f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearEquiv e⟩
  have h' := h.comp_linearEquiv e.symm
  rw [show e.symm ⁻¹' (e ⁻¹' C) = C by ext x; simp] at h'
  exact h'.congr (fun x _ ↦ by simp) (fun x _ ↦ by simp)

end GeneralAPI

section JensenBound

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Jensen upper bound for a convex minorant: at any finite convex combination `∑ i ∈ s, w i • p i`
of points `p i ∈ C`, every convex minorant `h` of `f` on `C` satisfies
`h (∑ i ∈ s, w i • p i) ≤ ∑ i ∈ s, w i * f (p i)`. -/
theorem IsConvexMinorantOn.le_sum_of_convexComb {ι : Type*} {C : Set E} {f h : E → ℝ}
    (hh : IsConvexMinorantOn C f h) {s : Finset ι} {w : ι → ℝ} {p : ι → E}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hp : ∀ i ∈ s, p i ∈ C) :
    h (∑ i ∈ s, w i • p i) ≤ ∑ i ∈ s, w i * f (p i) :=
  (hh.1.map_sum_le hw hsum hp).trans <|
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hh.2 (p i) (hp i hi)) (hw i hi)

end JensenBound

/-! ### 2. Shared Abel-Summation Convex-Combination Engine -/

section AbelSummation

private def abelTail {r : ℕ} (a : Fin r → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if h : k < r then a ⟨k, h⟩ else 0

private def abelWeight {r : ℕ} (a : Fin r → ℝ) (k : Fin (r + 1)) : ℝ :=
  abelTail a k - abelTail a (k + 1)

private lemma abelTail_succ_lt {r : ℕ} (a : Fin r → ℝ) {k : ℕ} (hk : k < r) :
    abelTail a (k + 1) = a ⟨k, hk⟩ := by simp [abelTail, hk]

private lemma abelTail_succ_ge {r : ℕ} (a : Fin r → ℝ) {k : ℕ} (hk : r ≤ k) :
    abelTail a (k + 1) = 0 := by simp [abelTail, not_lt.mpr hk]

private lemma abelWeight_nonneg {r : ℕ} {a : Fin r → ℝ} (hanti : Antitone a)
    (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) (k : Fin (r + 1)) : 0 ≤ abelWeight a k := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    change 0 ≤ 1 - abelTail a 1
    by_cases hr : 0 < r
    · rw [abelTail_succ_lt a hr]; exact sub_nonneg.mpr (h1 ⟨0, hr⟩)
    · rw [abelTail_succ_ge a (not_lt.mp hr)]; linarith
  | succ m =>
    have hm : m < r := Nat.lt_of_succ_lt_succ hk
    change 0 ≤ abelTail a (m + 1) - abelTail a (m + 2)
    rw [abelTail_succ_lt a hm]
    by_cases hm1 : m + 1 < r
    · rw [abelTail_succ_lt a hm1]; exact sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ m)))
    · rw [abelTail_succ_ge a (not_lt.mp hm1)]; simpa using h0 ⟨m, hm⟩

private lemma sum_abelWeight {r : ℕ} (a : Fin r → ℝ) :
    ∑ k : Fin (r + 1), abelWeight a k = 1 := by
  simp only [abelWeight]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ abelTail a k - abelTail a (k + 1)),
    Finset.sum_range_sub' (abelTail a) (r + 1), abelTail_succ_ge a le_rfl]
  change 1 - 0 = 1; ring

private lemma sum_abelWeight_gt {r : ℕ} (a : Fin r → ℝ) (j : Fin r) :
    ∑ k : Fin (r + 1), (if (j : ℕ) < k then abelWeight a k else 0) = a j := by
  simp only [abelWeight]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ if (j : ℕ) < k then abelTail a k - abelTail a (k + 1) else 0), ← Finset.sum_filter]
  have hset : (Finset.range (r + 1)).filter (fun k ↦ (j : ℕ) < k) =
      Finset.Ico ((j : ℕ) + 1) (r + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_Ico_eq_sum_range, show r + 1 - ((j : ℕ) + 1) = r - j by omega]
  have hshift : ∑ t ∈ Finset.range (r - j), (abelTail a ((j : ℕ) + 1 + t) -
      abelTail a ((j : ℕ) + 1 + t + 1)) =
      ∑ t ∈ Finset.range (r - j), (abelTail a ((j : ℕ) + 1 + t) -
      abelTail a ((j : ℕ) + 1 + (t + 1))) :=
    Finset.sum_congr rfl fun t _ ↦ by congr 2
  rw [hshift, Finset.sum_range_sub' (fun t ↦ abelTail a ((j : ℕ) + 1 + t)) (r - j),
    show (j : ℕ) + 1 + (r - j) = r + 1 by omega, add_zero, abelTail_succ_ge a le_rfl, sub_zero]
  exact abelTail_succ_lt a j.isLt

private lemma sum_abelWeight_mul_natCast {r : ℕ} (a : Fin r → ℝ) :
    ∑ k : Fin (r + 1), abelWeight a k * (k : ℝ) = ∑ j : Fin r, a j := by
  have hk_eq : ∀ k : Fin (r + 1),
      (k : ℝ) = ∑ j : Fin r, if (j : ℕ) < k then (1 : ℝ) else 0 := fun k ↦ by
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ k.isLt)]
  calc
    ∑ k : Fin (r + 1), abelWeight a k * (k : ℝ)
        = ∑ k : Fin (r + 1), ∑ j : Fin r, if (j : ℕ) < k then abelWeight a k else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [hk_eq k, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    _ = ∑ j : Fin r, ∑ k : Fin (r + 1), if (j : ℕ) < k then abelWeight a k else 0 := Finset.sum_comm
    _ = ∑ j : Fin r, a j := Finset.sum_congr rfl fun j _ ↦ sum_abelWeight_gt a j

private lemma sum_abelWeight_smul_partialSum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {r : ℕ} (a : Fin r → ℝ) (v : Fin r → E) :
    ∑ k : Fin (r + 1), abelWeight a k • (∑ j : Fin r, if (j : ℕ) < k then v j else 0) =
      ∑ j : Fin r, a j • v j := by
  calc
    ∑ k : Fin (r + 1), abelWeight a k • (∑ j : Fin r, if (j : ℕ) < k then v j else 0)
        = ∑ k : Fin (r + 1), ∑ j : Fin r, (if (j : ℕ) < k then abelWeight a k else 0) • v j :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ = ∑ j : Fin r, ∑ k : Fin (r + 1), (if (j : ℕ) < k then abelWeight a k else 0) • v j :=
        Finset.sum_comm
    _ = ∑ j : Fin r, (∑ k : Fin (r + 1), if (j : ℕ) < k then abelWeight a k else 0) • v j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_smul]
    _ = ∑ j : Fin r, a j • v j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [sum_abelWeight_gt a j]

end AbelSummation

/-! ### 3. Vector `ℓ₁` Norm as Convex Envelope of `ℓ₀` Cardinality on `[-1, 1]^n` -/

section VectorL1L0

/-- The `ℓ₀` cardinality (number of nonzero entries) of a vector `x : n → ℝ`, defined via
`Set.ncard` of `Function.support x` to avoid decidability parameters. -/
noncomputable def l0Card {n : Type*} (x : n → ℝ) : ℕ := (Function.support x).ncard

/-- Definitional expansion of `Convex.l0Card`. -/
theorem l0Card_def {n : Type*} (x : n → ℝ) : l0Card x = (Function.support x).ncard := rfl

@[simp, grind =] theorem l0Card_zero (n : Type*) : l0Card (0 : n → ℝ) = 0 := by simp [l0Card]

@[simp, grind =] theorem l0Card_neg {n : Type*} (x : n → ℝ) : l0Card (-x) = l0Card x := by
  simp [l0Card, Function.support_neg]

/-- Nonzero scalar multiplication preserves `l0Card`. -/
theorem l0Card_smul_of_ne_zero {n : Type*} {c : ℝ} (hc : c ≠ 0) (x : n → ℝ) :
    l0Card (c • x) = l0Card x := by
  have hsupp : Function.support (c • x) = Function.support x := by
    ext i; simp [Function.mem_support, hc]
  rw [l0Card_def, l0Card_def, hsupp]

/-- Reindexing along a bijection preserves `l0Card`. -/
theorem l0Card_comp_equiv {m n : Type*} (e : m ≃ n) (x : n → ℝ) : l0Card (x ∘ e) = l0Card x := by
  rw [l0Card_def, l0Card_def, ← Set.ncard_image_of_injective _ e.injective]
  congr 1; ext y; simp [Function.mem_support]

/-- For a finite index type `n`, `l0Card x` equals the cardinality of the filtered `Finset` of
nonzero indices. -/
theorem l0Card_eq_card_filter {n : Type*} [Fintype n] (x : n → ℝ)
    [DecidablePred fun i : n ↦ x i ≠ 0] :
    l0Card x = (Finset.univ.filter fun i : n ↦ x i ≠ 0).card := by
  rw [l0Card_def, ← Set.ncard_coe_finset]; congr 1; ext i; simp [Function.mem_support]

/-- On a finite index type `n`, `l0Card x ≤ Fintype.card n`. -/
theorem l0Card_le_card {n : Type*} [Fintype n] (x : n → ℝ) : l0Card x ≤ Fintype.card n := by
  classical rw [l0Card_eq_card_filter]; exact Finset.card_le_univ _

/-- Monotonicity of `l0Card` under support inclusion on finite types. -/
theorem l0Card_le_of_support_subset {n : Type*} [Finite n] {x : n → ℝ} {s : Set n}
    (hs : Function.support x ⊆ s) : l0Card x ≤ s.ncard :=
  Set.ncard_le_ncard hs (Set.toFinite s)

/-- The `ℓ₁` norm `∑ i, |x i|` on `n → ℝ` for `[Fintype n]`. -/
def l1Norm {n : Type*} [Fintype n] (x : n → ℝ) : ℝ := ∑ i : n, |x i|

/-- Definitional expansion of `Convex.l1Norm`. -/
theorem l1Norm_def {n : Type*} [Fintype n] (x : n → ℝ) : l1Norm x = ∑ i : n, |x i| := rfl

@[simp, grind =] theorem l1Norm_zero (n : Type*) [Fintype n] : l1Norm (0 : n → ℝ) = 0 := by
  simp [l1Norm]

/-- Nonnegativity of `Convex.l1Norm`. -/
theorem l1Norm_nonneg {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =] theorem l1Norm_neg {n : Type*} [Fintype n] (x : n → ℝ) :
    l1Norm (-x) = l1Norm x := by simp [l1Norm]

@[simp, grind =] theorem l1Norm_smul {n : Type*} [Fintype n] (c : ℝ) (x : n → ℝ) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `Convex.l1Norm`. -/
theorem l1Norm_add_le {n : Type*} [Fintype n] (x y : n → ℝ) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Reindexing invariance of `l1Norm`. -/
theorem l1Norm_comp_equiv {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) (x : n → ℝ) :
    l1Norm (x ∘ e) = l1Norm x :=
  Fintype.sum_equiv e (fun i ↦ |x (e i)|) (fun j ↦ |x j|) fun _ ↦ rfl

/-- The `ℓ_∞` unit cube `[-1, 1]^n` in `n → ℝ`. -/
def linfUnitCube (n : Type*) : Set (n → ℝ) := {x | ∀ i, |x i| ≤ 1}

/-- Definitional expansion of `Convex.linfUnitCube`. -/
theorem linfUnitCube_def (n : Type*) : linfUnitCube n = {x | ∀ i, |x i| ≤ 1} := rfl

@[simp, grind =] theorem mem_linfUnitCube {n : Type*} {x : n → ℝ} :
    x ∈ linfUnitCube n ↔ ∀ i, |x i| ≤ 1 := Iff.rfl

/-- Zero belongs to `linfUnitCube n`. -/
theorem zero_mem_linfUnitCube (n : Type*) : (0 : n → ℝ) ∈ linfUnitCube n := by
  simp [linfUnitCube]

/-- The `ℓ_∞` unit cube `[-1, 1]^n` is convex. -/
theorem convex_linfUnitCube (n : Type*) : Convex ℝ (linfUnitCube n) := by
  intro x hx y hy a b ha hb hab i
  calc
    |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = 1 := by linarith

/-- The `ℓ₁` norm is convex on all of `n → ℝ`. -/
theorem convexOn_l1Norm_univ (n : Type*) [Fintype n] :
    ConvexOn ℝ (Set.univ : Set (n → ℝ)) l1Norm := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (l1Norm_add_le _ _).trans_eq ?_⟩
  rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]; rfl

/-- The `ℓ₁` norm is convex on `linfUnitCube n`. -/
theorem convexOn_l1Norm (n : Type*) [Fintype n] : ConvexOn ℝ (linfUnitCube n) l1Norm :=
  (convexOn_l1Norm_univ n).subset (Set.subset_univ _) (convex_linfUnitCube n)

/-- On the `ℓ_∞` unit cube, `l1Norm x ≤ (l0Card x : ℝ)`. -/
theorem l1Norm_le_l0Card {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ∈ linfUnitCube n) :
    l1Norm x ≤ (l0Card x : ℝ) := by
  classical
  rw [l1Norm_def, l0Card_eq_card_filter]
  have hsum : ∑ i : n, |x i| = ∑ i ∈ Finset.univ.filter (fun i : n ↦ x i ≠ 0), |x i| := by
    rw [Finset.sum_filter_of_ne]
    intro i _ hne; simpa [abs_eq_zero] using hne
  rw [hsum]
  calc
    ∑ i ∈ Finset.univ.filter (fun i : n ↦ x i ≠ 0), |x i|
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : n ↦ x i ≠ 0), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hx i
    _ = ((Finset.univ.filter fun i : n ↦ x i ≠ 0).card : ℝ) := by simp

/-- `l1Norm` is a convex minorant of `l0Card` on `linfUnitCube n`. -/
theorem isConvexMinorantOn_l1Norm_l0Card (n : Type*) [Fintype n] :
    IsConvexMinorantOn (linfUnitCube n) (fun x ↦ (l0Card x : ℝ)) l1Norm :=
  ⟨convexOn_l1Norm n, fun _ hx ↦ l1Norm_le_l0Card hx⟩

/-- **Convex envelope of `ℓ₀` cardinality on the `ℓ_∞` unit cube**: for any finite index type `n`,
`l1Norm` is the convex envelope of `fun x ↦ (l0Card x : ℝ)` on `linfUnitCube n`. -/
theorem isConvexEnvelopeOn_l1Norm_l0Card (n : Type*) [Fintype n] :
    IsConvexEnvelopeOn (linfUnitCube n) (fun x ↦ (l0Card x : ℝ)) l1Norm := by
  classical
  refine ⟨isConvexMinorantOn_l1Norm_l0Card n, fun h hh x hx ↦ ?_⟩
  let r : ℕ := Fintype.card n
  let e₀ : n ≃ Fin r := Fintype.equivFin n
  let e : Fin r ≃ n := (Tuple.sortDesc fun j : Fin r ↦ |x (e₀.symm j)|).trans e₀.symm
  let a : Fin r → ℝ := fun j ↦ |x (e j)|
  have ha_anti : Antitone a := Tuple.antitone_sortDesc (fun j : Fin r ↦ |x (e₀.symm j)|)
  let sgn : Fin r → ℝ := fun j ↦ if 0 ≤ x (e j) then 1 else -1
  have hsgn_abs : ∀ j : Fin r, |sgn j| = 1 := fun j ↦ by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ j : Fin r, a j * sgn j = x (e j) := fun j ↦ by
    dsimp only [a, sgn]
    split_ifs with h0
    · rw [abs_of_nonneg h0, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h0)]; ring
  let basis : Fin r → (n → ℝ) := fun j ↦ Pi.single (e j) (sgn j)
  let v : Fin (r + 1) → (n → ℝ) := fun k ↦ ∑ j : Fin r, if (j : ℕ) < k then basis j else 0
  have hv_apply : ∀ (k : Fin (r + 1)) (l : Fin r),
      v k (e l) = if (l : ℕ) < k then sgn l else 0 := fun k l ↦ by
    simp only [v, Finset.sum_apply]
    rw [Finset.sum_eq_single l]
    · split_ifs <;> simp [basis]
    · intro j _ hjl; split_ifs <;> simp [basis, Pi.single_eq_of_ne (e.injective.ne hjl.symm)]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hv_mem : ∀ k : Fin (r + 1), v k ∈ linfUnitCube n := fun k i ↦ by
    rw [← e.apply_symm_apply i, hv_apply k (e.symm i)]; split_ifs
    · rw [hsgn_abs]
    · norm_num
  have hv_card : ∀ k : Fin (r + 1), l0Card (v k) ≤ (k : ℕ) := fun k ↦ by
    let S : Finset n := (Finset.univ.filter fun j : Fin r ↦ (j : ℕ) < k).image e
    have hsub : Function.support (v k) ⊆ (S : Set n) := by
      intro i hi
      have hi_eq : v k i = if ((e.symm i : Fin r) : ℕ) < k then sgn (e.symm i) else 0 := by
        simpa using hv_apply k (e.symm i)
      have hlt : ((e.symm i : Fin r) : ℕ) < k := by
        by_contra hnot; simp only [hnot, ↓reduceIte] at hi_eq; exact hi hi_eq
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, e.apply_symm_apply i⟩)
    calc
      l0Card (v k) ≤ (S : Set n).ncard := l0Card_le_of_support_subset hsub
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ (Finset.univ.filter fun j : Fin r ↦ (j : ℕ) < k).card := Finset.card_image_le
      _ = min r (k : ℕ) := Fin.card_filter_val_lt
      _ = (k : ℕ) := min_eq_right (Nat.le_of_lt_succ k.isLt)
  have hx_eq : ∑ k : Fin (r + 1), abelWeight a k • v k = x := by
    rw [sum_abelWeight_smul_partialSum a basis]
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (e.symm i)]
    · rw [show basis (e.symm i) i = sgn (e.symm i) by simp [basis], hsgn_mul, e.apply_symm_apply]
    · intro j _ hji
      exact mul_eq_zero_of_right _ (Pi.single_eq_of_ne
        (fun heq ↦ hji (e.symm_apply_eq.mpr heq).symm) _)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (r + 1))), 0 ≤ abelWeight a k :=
    fun k _ ↦ abelWeight_nonneg ha_anti (fun _ ↦ abs_nonneg _) (fun j ↦ hx (e j)) k
  calc
    h x = h (∑ k : Fin (r + 1), abelWeight a k • v k) := by rw [hx_eq]
    _ ≤ ∑ k : Fin (r + 1), abelWeight a k * (l0Card (v k) : ℝ) :=
        hh.le_sum_of_convexComb hw_nonneg (sum_abelWeight a) (fun k _ ↦ hv_mem k)
    _ ≤ ∑ k : Fin (r + 1), abelWeight a k * (k : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast hv_card k) (hw_nonneg k (Finset.mem_univ _))
    _ = ∑ j : Fin r, a j := sum_abelWeight_mul_natCast a
    _ = l1Norm x := Fintype.sum_equiv e a (fun i ↦ |x i|) fun _ ↦ rfl

end VectorL1L0

/-! ### 4. Fazel's Theorem: Nuclear Norm as Convex Envelope of Matrix Rank -/

section FazelTheorem

/-- The spectral-norm (Euclidean `ℓ²` operator-norm) unit ball of real `m × n` matrices:
`{X : Matrix m n ℝ | ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ≤ 1}`. -/
def spectralUnitBall (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    Set (Matrix m n ℝ) :=
  {X | ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ≤ 1}

/-- Definitional expansion of `Convex.spectralUnitBall`. -/
theorem spectralUnitBall_def (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    spectralUnitBall m n = {X | ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ≤ 1} := rfl

@[simp, grind =]
theorem mem_spectralUnitBall {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {X : Matrix m n ℝ} :
    X ∈ spectralUnitBall m n ↔ ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ≤ 1 := Iff.rfl

/-- The zero matrix belongs to `spectralUnitBall m n`. -/
theorem zero_mem_spectralUnitBall (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    (0 : Matrix m n ℝ) ∈ spectralUnitBall m n := by simp [spectralUnitBall]

/-- Characterization of `spectralUnitBall` via `TauCeti.UnitarilyInvariantSeminorm.opNorm`. -/
theorem mem_spectralUnitBall_iff_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {X : Matrix m n ℝ} :
    X ∈ spectralUnitBall m n ↔
      opNorm ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X) ≤ 1 := by
  simp [spectralUnitBall]

open scoped Matrix.Norms.L2Operator in
/-- Characterization of `spectralUnitBall` via Mathlib's scoped `Matrix.Norms.L2Operator` norm. -/
theorem mem_spectralUnitBall_iff_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {X : Matrix m n ℝ} : X ∈ spectralUnitBall m n ↔ ‖X‖ ≤ 1 := by
  rw [mem_spectralUnitBall, Matrix.l2_opNorm_def]; rfl

/-- The identity matrix lies in `spectralUnitBall n n` (including when `n` is empty). -/
theorem one_mem_spectralUnitBall (n : Type*) [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℝ) ∈ spectralUnitBall n n := by
  open scoped Matrix.Norms.L2Operator in
  rw [mem_spectralUnitBall_iff_l2_opNorm]; exact Matrix.l2_opNorm_one_le

/-- The spectral-norm unit ball `spectralUnitBall m n` is convex. -/
theorem convex_spectralUnitBall (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    Convex ℝ (spectralUnitBall m n) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_spectralUnitBall] at hX hY ⊢
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  calc
    ‖a • (Matrix.toEuclideanLin X).toContinuousLinearMap +
        b • (Matrix.toEuclideanLin Y).toContinuousLinearMap‖
        ≤ ‖a • (Matrix.toEuclideanLin X).toContinuousLinearMap‖ +
          ‖b • (Matrix.toEuclideanLin Y).toContinuousLinearMap‖ := norm_add_le _ _
    _ = a * ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ +
        b * ‖(Matrix.toEuclideanLin Y).toContinuousLinearMap‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hb)
    _ = 1 := by linarith

/-- The matrix nuclear norm is convex on all of `Matrix m n ℝ`. -/
theorem convexOn_nuclear_univ (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    ConvexOn ℝ (Set.univ : Set (Matrix m n ℝ))
      (fun X ↦ nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X)) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb _ ↦ ?_⟩
  dsimp only
  let N := nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
  rw [map_add, map_smul, map_smul]
  calc
    N (a • Matrix.toEuclideanLin X + b • Matrix.toEuclideanLin Y)
        ≤ N (a • Matrix.toEuclideanLin X) + N (b • Matrix.toEuclideanLin Y) := map_add_le_add N _ _
    _ = a * N (Matrix.toEuclideanLin X) + b * N (Matrix.toEuclideanLin Y) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- The matrix nuclear norm is convex on `spectralUnitBall m n`. -/
theorem convexOn_nuclear_on_spectralUnitBall (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq n] :
    ConvexOn ℝ (spectralUnitBall m n)
      (fun X ↦ nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X)) :=
  (convexOn_nuclear_univ m n).subset (Set.subset_univ _) (convex_spectralUnitBall m n)

/-- General upper bound: the nuclear norm of `X` is at most `X.rank * ‖X‖₂`. -/
theorem nuclear_le_rank_mul_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) :
    nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X) ≤
      (X.rank : ℝ) * ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ := by
  rw [TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, Finsupp.sum,
    LinearMap.support_singularValues, ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  calc
    ∑ i ∈ Finset.range X.rank, (Matrix.toEuclideanLin X).singularValues i
        ≤ ∑ _i ∈ Finset.range X.rank, ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
          exact (Matrix.toEuclideanLin X).singularValues_antitone (Nat.zero_le i)
    _ = (X.rank : ℝ) * ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- On `spectralUnitBall m n`, the nuclear norm is at most the matrix rank. -/
theorem nuclear_le_rank_on_spectralUnitBall {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {X : Matrix m n ℝ} (hX : X ∈ spectralUnitBall m n) :
    nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X) ≤ (X.rank : ℝ) :=
  (nuclear_le_rank_mul_opNorm X).trans
    ((mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)).trans_eq (mul_one _))

/-- The nuclear norm is a convex minorant of `Matrix.rank` on `spectralUnitBall m n`. -/
theorem isConvexMinorantOn_nuclear_rank (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    IsConvexMinorantOn (spectralUnitBall m n) (fun X ↦ (X.rank : ℝ))
      (fun X ↦ nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X)) :=
  ⟨convexOn_nuclear_on_spectralUnitBall m n, fun _ hX ↦ nuclear_le_rank_on_spectralUnitBall hX⟩

private lemma nuclear_eq_sum_orderedThinSVD {m n : ℕ} {D : Matrix.CompactSVD m n (min m n)}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD X) :
    nuclear ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) (Matrix.toEuclideanLin X) =
      ∑ j : Fin (min m n), D.s j := by
  rw [TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, Finsupp.sum,
    LinearMap.support_singularValues]
  have hr_le : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin X)) ≤ min m n := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact le_min (by simpa only [Fintype.card_fin] using X.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
  have hsum : ∑ i ∈ Finset.range (Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin X))),
        (Matrix.toEuclideanLin X).singularValues i =
      ∑ i ∈ Finset.range (min m n), (Matrix.toEuclideanLin X).singularValues i :=
    Finset.sum_subset (Finset.range_mono hr_le) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp (by rwa [LinearMap.support_singularValues])
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ (hD.singularValues_eq j).symm

private lemma isConvexEnvelopeOn_nuclear_rank_fin (m n : ℕ) :
    IsConvexEnvelopeOn (spectralUnitBall (Fin m) (Fin n)) (fun X ↦ (X.rank : ℝ))
      (fun X ↦ nuclear ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
        (Matrix.toEuclideanLin X)) := by
  refine ⟨isConvexMinorantOn_nuclear_rank (Fin m) (Fin n), fun h hh X hX ↦ ?_⟩
  let r : ℕ := min m n
  let D : Matrix.CompactSVD m n r := Matrix.canonicalThinSVD X
  have hD : D.IsOrderedThinSVD X := Matrix.isOrderedThinSVD_canonicalThinSVD X
  have ha_le_one : ∀ j : Fin r, D.s j ≤ 1 := fun j ↦ by
    have h0 : 0 < min m n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    calc
      D.s j ≤ D.s ⟨0, h0⟩ := hD.2 (Fin.mk_le_mk.mpr (Nat.zero_le _))
      _ = ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ :=
          hD.singularValues_zero_eq_l2_opNorm h0
      _ ≤ 1 := mem_spectralUnitBall.mp hX
  let E_mat : Fin r → Matrix (Fin m) (Fin n) ℝ :=
    fun j ↦ Matrix.vecMulVec (fun i ↦ D.U i j) (fun l ↦ D.V l j)
  let d : Fin (r + 1) → Fin r → ℝ := fun k j ↦ if (j : ℕ) < k then 1 else 0
  let Dk : Fin (r + 1) → Matrix.CompactSVD m n r := fun k ↦ ⟨D.U, d k, D.V⟩
  let P : Fin (r + 1) → Matrix (Fin m) (Fin n) ℝ := fun k ↦ (Dk k).eval
  have hP_eq : ∀ k : Fin (r + 1),
      P k = ∑ j : Fin r, if (j : ℕ) < k then E_mat j else 0 := fun k ↦ by
    rw [show P k = (Dk k).eval from rfl, Matrix.CompactSVD.eval_eq_sum_vecMulVec]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [Dk, d, E_mat]; split_ifs <;> simp
  have hDk_svd : ∀ k : Fin (r + 1), (Dk k).IsOrderedThinSVD (P k) := fun k ↦ by
    refine ⟨⟨hD.1.1, hD.1.2.1, fun j ↦ by dsimp only [Dk, d]; split_ifs <;> norm_num, rfl⟩, ?_⟩
    intro j₁ j₂ hj; dsimp only [Dk, d]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_le_of_lt hj h1))
    · norm_num
    · exact le_rfl
  have hP_mem : ∀ k : Fin (r + 1), P k ∈ spectralUnitBall (Fin m) (Fin n) := fun k ↦ by
    rw [mem_spectralUnitBall]
    by_cases h0 : 0 < min m n
    · rw [← (hDk_svd k).singularValues_zero_eq_l2_opNorm h0]
      dsimp only [Dk, d]; split_ifs <;> norm_num
    · have hzero : (Matrix.toEuclideanLin (P k)).toContinuousLinearMap = 0 := by
        ext x i
        rcases (show m = 0 ∨ n = 0 by omega) with rfl | rfl
        · exact i.elim0
        · simp [Matrix.toEuclideanLin]
      simp [hzero]
  have hP_rank : ∀ k : Fin (r + 1), (P k).rank = (k : ℕ) := fun k ↦ by
    rw [← (hDk_svd k).card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun j : Fin r ↦ 0 < (Dk k).s j) =
        Finset.univ.filter fun j : Fin r ↦ (j : ℕ) < k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Dk, d]
      split_ifs with hlt <;> norm_num [hlt]
    rw [hfilt, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ k.isLt)]
  have hX_eq : ∑ k : Fin (r + 1), abelWeight D.s k • P k = X := by
    have hsum : ∑ k : Fin (r + 1), abelWeight D.s k • P k =
        ∑ k : Fin (r + 1), abelWeight D.s k •
          (∑ j : Fin r, if (j : ℕ) < k then E_mat j else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hP_eq k]
    rw [hsum, sum_abelWeight_smul_partialSum D.s E_mat, ← hD.1.eq_sum_smul_vecMulVec]
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (r + 1))), 0 ≤ abelWeight D.s k :=
    fun k _ ↦ abelWeight_nonneg hD.2 hD.1.2.2.1 ha_le_one k
  calc
    h X = h (∑ k : Fin (r + 1), abelWeight D.s k • P k) := by rw [hX_eq]
    _ ≤ ∑ k : Fin (r + 1), abelWeight D.s k * ((P k).rank : ℝ) :=
        hh.le_sum_of_convexComb hw_nonneg (sum_abelWeight D.s) (fun k _ ↦ hP_mem k)
    _ = ∑ k : Fin (r + 1), abelWeight D.s k * (k : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hP_rank k]
    _ = ∑ j : Fin r, D.s j := sum_abelWeight_mul_natCast D.s
    _ = nuclear ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
          (Matrix.toEuclideanLin X) := (nuclear_eq_sum_orderedThinSVD hD).symm

private lemma toEuclideanLin_reindexLinearEquiv {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') (X : Matrix m n ℝ) :
    Matrix.toEuclideanLin (Matrix.reindexLinearEquiv ℝ ℝ em en X) =
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ em :
          EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m') ∘ₗ
        Matrix.toEuclideanLin X) ∘ₗ
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ en.symm :
          EuclideanSpace ℝ n' →ₗ[ℝ] EuclideanSpace ℝ n) := by
  ext x i
  change Matrix.mulVec (Matrix.reindex em en X) x.ofLp i =
    Matrix.mulVec X (fun j ↦ x.ofLp (en j)) (em.symm i)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv en.symm
    (fun j ↦ X (em.symm i) (en.symm j) * x.ofLp j)
    (fun j ↦ X (em.symm i) j * x.ofLp (en j)) fun j ↦ by simp

private lemma kyFanSum_reindexLinearEquiv {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') (X : Matrix m n ℝ) (k : ℕ) :
    (Matrix.toEuclideanLin (Matrix.reindexLinearEquiv ℝ ℝ em en X)).kyFanSum k =
      (Matrix.toEuclideanLin X).kyFanSum k := by
  let Um : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ em
  let Un : EuclideanSpace ℝ n' ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ en.symm
  rw [toEuclideanLin_reindexLinearEquiv em en X]
  exact (LinearMap.kyFanSum_comp_linearIsometryEquiv
    ((Um : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m') ∘ₗ Matrix.toEuclideanLin X) Un k).trans
    (LinearMap.kyFanSum_linearIsometryEquiv_comp Um (Matrix.toEuclideanLin X) k)

private lemma opNorm_reindexLinearEquiv {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') (X : Matrix m n ℝ) :
    ‖(Matrix.toEuclideanLin (Matrix.reindexLinearEquiv ℝ ℝ em en X)).toContinuousLinearMap‖ =
      ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ := by
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  simpa [LinearMap.kyFanSum_def] using kyFanSum_reindexLinearEquiv em en X 1

private lemma nuclear_reindexLinearEquiv {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') (X : Matrix m n ℝ) :
    nuclear ℝ (EuclideanSpace ℝ n') (EuclideanSpace ℝ m')
      (Matrix.toEuclideanLin (Matrix.reindexLinearEquiv ℝ ℝ em en X)) =
      nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X) := by
  have h1 := LinearMap.kyFanSum_eq_nuclear
    (Matrix.toEuclideanLin (Matrix.reindexLinearEquiv ℝ ℝ em en X))
    (LinearMap.finrank_range_le _)
  have h2 := LinearMap.kyFanSum_eq_nuclear (Matrix.toEuclideanLin X)
    (LinearMap.finrank_range_le _)
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ n') =
      Module.finrank ℝ (EuclideanSpace ℝ n) := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace]; exact Fintype.card_congr en.symm
  rw [← h1, ← h2, hcard]
  exact kyFanSum_reindexLinearEquiv em en X _

/-- **Fazel's Theorem (2002)**: for arbitrary finite index types `m` and `n` (with `[DecidableEq n]`
as required by `Matrix.toEuclideanLin`), the nuclear norm (sum of singular values) is the convex
envelope of `Matrix.rank` on the spectral-norm unit ball `spectralUnitBall m n`. -/
theorem isConvexEnvelopeOn_nuclear_rank (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    IsConvexEnvelopeOn (spectralUnitBall m n) (fun X ↦ (X.rank : ℝ))
      (fun X ↦ nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X)) := by
  let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let en : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let Φ : Matrix m n ℝ ≃ₗ[ℝ] Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    Matrix.reindexLinearEquiv ℝ ℝ em en
  have hfin :=
    (isConvexEnvelopeOn_nuclear_rank_fin (Fintype.card m) (Fintype.card n)).comp_linearEquiv Φ
  have hset : Φ ⁻¹' spectralUnitBall (Fin (Fintype.card m)) (Fin (Fintype.card n)) =
      spectralUnitBall m n := by
    ext X; simp only [Set.mem_preimage, mem_spectralUnitBall, Φ]
    rw [opNorm_reindexLinearEquiv em en X]
  rw [hset] at hfin
  refine hfin.congr ?_ (fun X _ ↦ nuclear_reindexLinearEquiv em en X)
  intro X _
  change ((Matrix.reindexLinearEquiv ℝ ℝ em en X).rank : ℝ) = (X.rank : ℝ)
  rw [show Matrix.reindexLinearEquiv ℝ ℝ em en X = Matrix.reindex em en X from rfl,
    Matrix.reindex_apply, Matrix.rank_submatrix]

end FazelTheorem

/-! ### 5. Concrete `Fin 2` Non-Vacuity and Strict Separation Witnesses -/

section Witnesses

private lemma l0Card_half_ones_fin_two : l0Card (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 2 := by
  classical
  rw [l0Card_eq_card_filter]
  simp

/-- `l0Card` is strictly nonconvex on `linfUnitCube (Fin 2)`: the midpoint of `(1, 0)` and
`(0, 1)` has `l0Card = 2 > 1`. -/
theorem not_convexOn_l0Card_fin_two :
    ¬ ConvexOn ℝ (linfUnitCube (Fin 2)) (fun x ↦ (l0Card x : ℝ)) := by
  classical
  intro hconv
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let y : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hx : x ∈ linfUnitCube (Fin 2) := fun i ↦ by fin_cases i <;> simp [x]
  have hy : y ∈ linfUnitCube (Fin 2) := fun i ↦ by fin_cases i <;> simp [y]
  have hineq := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    ext i; fin_cases i <;> simp [x, y]
  have hl0x : l0Card x = 1 := by
    rw [l0Card_eq_card_filter]
    have h : (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp [x]
    simp [h]
  have hl0y : l0Card y = 1 := by
    rw [l0Card_eq_card_filter]
    have h : (Finset.univ.filter fun i : Fin 2 ↦ y i ≠ 0) = {1} := by
      ext i; fin_cases i <;> simp [y]
    simp [h]
  rw [hmid] at hineq; dsimp only at hineq
  rw [hl0x, hl0y, l0Card_half_ones_fin_two] at hineq; norm_num at hineq

/-- Non-tautology witness for `IsConvexEnvelopeOn`: `l0Card` is not its own convex envelope on
`linfUnitCube (Fin 2)`. -/
theorem not_isConvexEnvelopeOn_l0Card_self_fin_two :
    ¬ IsConvexEnvelopeOn (linfUnitCube (Fin 2)) (fun x ↦ (l0Card x : ℝ))
      (fun x ↦ (l0Card x : ℝ)) :=
  fun h ↦ not_convexOn_l0Card_fin_two h.convexOn

/-- Strict separation witness for vectors on `Fin 2`: at `x = (1/2, 1/2) ∈ linfUnitCube (Fin 2)`,
`l1Norm x = 1 < 2 = l0Card x`. -/
theorem l1Norm_lt_l0Card_half_ones_fin_two :
    let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
    x ∈ linfUnitCube (Fin 2) ∧ l1Norm x = 1 ∧ l0Card x = 2 ∧ l1Norm x < (l0Card x : ℝ) := by
  dsimp only
  have hx : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ linfUnitCube (Fin 2) := fun _ ↦ by norm_num
  have hl1 : l1Norm (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 := by
    simp only [l1Norm_def, Fin.sum_univ_two]; norm_num
  exact ⟨hx, hl1, l0Card_half_ones_fin_two, by rw [hl1, l0Card_half_ones_fin_two]; norm_num⟩

private lemma rank_diagonal_indicator (a : Fin 2) :
    (Matrix.diagonal (fun i : Fin 2 ↦ if i = a then (1 : ℝ) else 0)).rank = 1 := by
  rw [Matrix.rank_diagonal]; fin_cases a <;> simp

private lemma rank_half_one_fin_two :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 2 := by
  have heq : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heq, Matrix.rank_diagonal]; simp [Fintype.card_subtype]

/-- `Matrix.rank` is strictly nonconvex on `spectralUnitBall (Fin 2) (Fin 2)`: the midpoint of
`diag(1, 0)` and `diag(0, 1)` is `(1/2) • I₂`, which has rank `2 > 1`. -/
theorem not_convexOn_rank_fin_two :
    ¬ ConvexOn ℝ (spectralUnitBall (Fin 2) (Fin 2)) (fun X ↦ (X.rank : ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  intro hconv
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 1 then 1 else 0
  have hA : A ∈ spectralUnitBall (Fin 2) (Fin 2) := by
    rw [mem_spectralUnitBall_iff_l2_opNorm, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
  have hB : B ∈ spectralUnitBall (Fin 2) (Fin 2) := by
    rw [mem_spectralUnitBall_iff_l2_opNorm, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
  have hineq := hconv.2 hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  rw [hmid] at hineq; dsimp only at hineq
  rw [rank_half_one_fin_two, rank_diagonal_indicator 0, rank_diagonal_indicator 1] at hineq
  norm_num at hineq

/-- Non-tautology witness for `IsConvexEnvelopeOn`: `Matrix.rank` is not its own convex envelope
on `spectralUnitBall (Fin 2) (Fin 2)`. -/
theorem not_isConvexEnvelopeOn_rank_self_fin_two :
    ¬ IsConvexEnvelopeOn (spectralUnitBall (Fin 2) (Fin 2)) (fun X ↦ (X.rank : ℝ))
      (fun X ↦ (X.rank : ℝ)) :=
  fun h ↦ not_convexOn_rank_fin_two h.convexOn

/-- Strict separation witness for Fazel's theorem on `Fin 2 × Fin 2`: at
`M = (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)`, one has `M ∈ spectralUnitBall (Fin 2) (Fin 2)`,
`nuclear M = 1`, `M.rank = 2`, and `nuclear M < (M.rank : ℝ)`. -/
theorem nuclear_lt_rank_half_one_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    M ∈ spectralUnitBall (Fin 2) (Fin 2) ∧
      nuclear ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Matrix.toEuclideanLin M) = 1 ∧
      M.rank = 2 ∧
      nuclear ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Matrix.toEuclideanLin M) < (M.rank : ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hM_mem : M ∈ spectralUnitBall (Fin 2) (Fin 2) := by
    have heq : M = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    rw [mem_spectralUnitBall_iff_l2_opNorm, heq, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hM_svd :
      (⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), fun _ ↦ (1 / 2 : ℝ),
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⟩ : Matrix.CompactSVD 2 2 (min 2 2)).IsOrderedThinSVD M := by
    refine ⟨⟨by rw [Matrix.isOrthonormalCols_iff]; simp,
      by rw [Matrix.isOrthonormalCols_iff]; simp, fun _ ↦ by norm_num, ?_⟩, fun _ _ _ ↦ le_rfl⟩
    rw [Matrix.CompactSVD.eval_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM_nuc :
      nuclear ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Matrix.toEuclideanLin M) = 1 := by
    rw [nuclear_eq_sum_orderedThinSVD hM_svd]
    norm_num [Fin.sum_univ_two]
  exact ⟨hM_mem, hM_nuc, rank_half_one_fin_two,
    by rw [hM_nuc, rank_half_one_fin_two]; norm_num⟩

end Witnesses

end Convex
