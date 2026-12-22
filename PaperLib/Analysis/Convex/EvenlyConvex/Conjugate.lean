/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.EvenlyConvex.Sets
public import PaperLib.Optimization.Convex.FenchelRockafellar

import TauCeti.Data.EReal.Operations

/-!
# Generalized $c$-Conjugation, $e'$-Convexity, and Fenchel–Moreau Duality

Classical Fenchel conjugation on a real topological vector space `E` dualizes lower semicontinuous
proper convex functionals through continuous affine minorants `x ↦ xStar x - β`. Because evenly
convex functionals can omit boundary points along supporting hyperplanes, Martínez-Legaz and
Vicente-Pérez introduced the generalized coupling

`cCoupling x (xStar, yStar, α) = if yStar x < α then (xStar x : EReal) else ⊤`

on `E × (StrongDual ℝ E × StrongDual ℝ E × ℝ)`, encoding continuous affine minorants restricted to
open half-spaces `{x : E | yStar x < α}`. The resulting `c`-conjugate `PaperLib.EvenlyConvex.cConj`
and `c'`-conjugate `PaperLib.EvenlyConvex.cPrimeConj` form an antitone Galois connection whose dual
regularity class is `e'`-convexity (`PaperLib.EvenlyConvex.IsEPrimeConvexFun`,
`PaperLib.EvenlyConvex.IsEPrimeConvexSet`), yielding an exact Fenchel–Moreau biconjugation theorem
for all evenly convex functionals avoiding `⊥`, together with a `c`-subdifferential characterization
`PaperLib.EvenlyConvex.cSubdiff`.

## Main definitions

* `PaperLib.EvenlyConvex.cCoupling`, `PaperLib.EvenlyConvex.cPrimeCoupling`: generalized couplings
  on `E × (StrongDual ℝ E × StrongDual ℝ E × ℝ)` and its transpose.
* `PaperLib.EvenlyConvex.cConj`, `PaperLib.EvenlyConvex.cPrimeConj`: generalized `c`- and
  `c'`-conjugates of extended-real functionals.
* `PaperLib.EvenlyConvex.IsEPrimeConvexFun`, `PaperLib.EvenlyConvex.ePrimeConvexFunHull`:
  `e'`-convex functions and their hulls on `StrongDual ℝ E × StrongDual ℝ E × ℝ`.
* `PaperLib.EvenlyConvex.IsEPrimeConvexSet`, `PaperLib.EvenlyConvex.ePrimeConvexSetHull`:
  `e'`-convex sets and their hulls in `(StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ`.
* `PaperLib.EvenlyConvex.cSubdiff`: generalized `c`-subdifferential of a functional `f : E → EReal`.

## Main results

* Coupling properties: `PaperLib.EvenlyConvex.cCoupling_def`,
  `PaperLib.EvenlyConvex.cPrimeCoupling_def`, `PaperLib.EvenlyConvex.cPrimeCoupling_eq`,
  `PaperLib.EvenlyConvex.cCoupling_of_lt`, `PaperLib.EvenlyConvex.cCoupling_of_le`,
  `PaperLib.EvenlyConvex.cCoupling_ne_bot`, `PaperLib.EvenlyConvex.cCoupling_eq_coe_iff`,
  `PaperLib.EvenlyConvex.cCoupling_eq_top_iff`, `PaperLib.EvenlyConvex.cCoupling_zero_left`,
  `PaperLib.EvenlyConvex.cCoupling_zero_dual`, `PaperLib.EvenlyConvex.cCoupling_add_le`, and
  `PaperLib.EvenlyConvex.cCoupling_mono_alpha`.
* Conjugate calculus and Galois adjunction: `PaperLib.EvenlyConvex.cConj_eq_ite_fenchelConjugate`,
  `PaperLib.EvenlyConvex.le_add_cConj`, `PaperLib.EvenlyConvex.le_add_cPrimeConj`,
  `PaperLib.EvenlyConvex.cConj_le_iff_cPrimeConj_le`, biconjugate and triple-conjugate identities,
  and `PaperLib.EvenlyConvex.cPrimeConj_eq_iSup_dom`.
* Dual ray hulls: `PaperLib.EvenlyConvex.isEPrimeConvexSet_zero_zero_pos_ge`,
  `PaperLib.EvenlyConvex.ePrimeConvexSetHull_zero_zero_pos_gt`, and
  `PaperLib.EvenlyConvex.ePrimeConvexSetHull_zero_zero_pos_univ`.
* Evenly convex Fenchel–Moreau duality: `PaperLib.EvenlyConvex.isEvenlyConvexFun_cElementary`,
  `PaperLib.EvenlyConvex.exists_cElementary_le_of_lt`,
  `PaperLib.EvenlyConvex.isEPrimeConvexFun_cConj`,
  `PaperLib.EvenlyConvex.isEvenlyConvexFun_cPrimeConj`,
  `PaperLib.EvenlyConvex.IsEvenlyConvexFun.cPrimeConj_cConj_eq`,
  `PaperLib.EvenlyConvex.IsEPrimeConvexFun.cConj_cPrimeConj_eq`,
  `PaperLib.EvenlyConvex.evenlyConvexFunHull_eq_cPrimeConj_cConj`,
  `PaperLib.EvenlyConvex.ePrimeConvexFunHull_eq_cConj_cPrimeConj`, and
  `PaperLib.EvenlyConvex.cConj_evenlyConvexFunHull`.
* Generalized `c`-subdifferential: `PaperLib.EvenlyConvex.mem_cSubdiff_iff_add_cConj_eq`,
  `PaperLib.EvenlyConvex.exists_proper_isEvenlyConvexFun_le_of_mem_cSubdiff`,
  `PaperLib.EvenlyConvex.eq_cPrimeConj_cConj_of_nonempty_cSubdiff`, and
  `PaperLib.EvenlyConvex.eq_evenlyConvexFunHull_of_nonempty_cSubdiff`.
* Real half-line separation: `PaperLib.EvenlyConvex.fenchelConjugate_erealIndicator_Ioi_eq_Ici`,
  `PaperLib.EvenlyConvex.cConj_erealIndicator_Ioi`,
  `PaperLib.EvenlyConvex.cConj_erealIndicator_Ici`, and
  `PaperLib.EvenlyConvex.cConj_erealIndicator_Ioi_ne_Ici`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI `10.1515/9781400873173`.
* C. Zălinescu, *Convex Analysis in General Vector Spaces*, World Scientific (2002),
  DOI `10.1142/5021`.
* M. D. Fajardo, J. Vicente-Pérez, and M. M. L. Rodríguez, *Infimal convolution,
  c-subdifferentiability, and Fenchel duality in evenly convex optimization*, TOP 20 (2012), no. 2,
  375–396, DOI `10.1007/s11750-011-0208-6`.
* M. Volle, J. E. Martínez-Legaz, and J. Vicente-Pérez, *Duality for closed convex functions and
  evenly convex functions*, J. Optim. Theory Appl. 167 (2015), no. 3, 985–997,
  DOI `10.1007/s10957-013-0395-4`.
* M. D. Fajardo, M. M. L. Rodríguez, and J. Vidal, *Lagrange duality for evenly convex optimization
  problems*, J. Optim. Theory Appl. 168 (2016), no. 1, 109–128,
  DOI `10.1007/s10957-015-0775-z`.
* M. D. Fajardo and J. Vidal, *Stable strong Fenchel and Lagrange duality for evenly convex
  optimization problems*, Optimization 65 (2016), no. 9, 1675–1691,
  DOI `10.1080/02331934.2016.1167207`.
* Maria Dolores Fajardo, José Vidal, *Lagrange duality on DC evenly convex optimization problems
  via a generalized conjugation scheme*, arXiv:2403.11248 (2024) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Set
open TauCeti (IsProper isProper_iff erealIndicator erealIndicator_of_mem erealIndicator_of_notMem
  erealIndicator_ne_bot fenchelConjugate fenchelConjugate_apply fenchelConjugate_le
  sub_le_fenchelConjugate strongDualPairing strongDualPairing_apply)

namespace PaperLib.EvenlyConvex

/-! ### Private `EReal` separation and order helpers -/

section PrivateHelpers

private lemma exists_coe_between_of_lt {a b : EReal} (h : b < a) :
    ∃ γ : ℝ, b < (γ : EReal) ∧ (γ : EReal) < a := by
  induction a with
  | bot => exact absurd h (not_lt_of_ge bot_le)
  | top =>
    induction b with
    | bot => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
    | coe s => exact ⟨s + 1, EReal.coe_lt_coe_iff.2 (lt_add_one s), EReal.coe_lt_top _⟩
    | top => exact absurd h (lt_irrefl _)
  | coe r =>
    induction b with
    | bot => exact ⟨r - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 (sub_one_lt r)⟩
    | coe s =>
      rw [EReal.coe_lt_coe_iff] at h
      obtain ⟨γ, hsγ, hγr⟩ := exists_between h
      exact ⟨γ, EReal.coe_lt_coe_iff.2 hsγ, EReal.coe_lt_coe_iff.2 hγr⟩
    | top => exact absurd h (not_lt_of_ge le_top)

private lemma eq_top_of_forall_coe_le {a : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ a) : a = ⊤ := by
  induction a with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe s => exact absurd (EReal.coe_le_coe_iff.1 (h (s + 1))) (by linarith)
  | top => rfl

end PrivateHelpers

/-! ### Generalized $c$-couplings -/

section CCoupling

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- The generalized *`c`-coupling* `c(x, (x*, y*, α))` equal to `x* x` on the open half-space
`y* x < α` and `⊤` otherwise. -/
def cCoupling (x : E) (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) : EReal := by
  classical exact if w.2.1 x < w.2.2 then (w.1 x : EReal) else ⊤

/-- The transposed generalized *`c'`-coupling* `c'(w, x) = c(x, w)`. -/
def cPrimeCoupling (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) (x : E) : EReal :=
  cCoupling x w

/-- The defining formula of `PaperLib.EvenlyConvex.cCoupling`. -/
theorem cCoupling_def (x : E) (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    cCoupling x w = @ite EReal (w.2.1 x < w.2.2) (Classical.propDecidable _) (w.1 x : EReal) ⊤ := by
  exact rfl

/-- The defining formula of `PaperLib.EvenlyConvex.cPrimeCoupling`. -/
theorem cPrimeCoupling_def (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) (x : E) :
    cPrimeCoupling w x = cCoupling x w := by
  exact rfl

/-- Simp rewrite equating `cPrimeCoupling w x` with `cCoupling x w`. -/
@[simp, grind =]
theorem cPrimeCoupling_eq (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) (x : E) :
    cPrimeCoupling w x = cCoupling x w := by
  exact rfl

/-- Inside the open half-space `w.2.1 x < w.2.2`, `cCoupling x w` evaluates to `(w.1 x : EReal)`. -/
@[simp, grind =]
theorem cCoupling_of_lt {x : E} {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} (h : w.2.1 x < w.2.2) :
    cCoupling x w = (w.1 x : EReal) := by
  rw [cCoupling_def]; exact ite_eq_left h

/-- Outside the open half-space (`w.2.2 ≤ w.2.1 x`), `cCoupling x w` evaluates to `⊤`. -/
@[simp, grind =]
theorem cCoupling_of_le {x : E} {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} (h : w.2.2 ≤ w.2.1 x) :
    cCoupling x w = ⊤ := by
  rw [cCoupling_def]; exact ite_eq_right (not_lt.2 h)

/-- The generalized coupling `cCoupling x w` never takes the value `⊥`. -/
@[simp]
theorem cCoupling_ne_bot (x : E) (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    cCoupling x w ≠ ⊥ := by
  by_cases h : w.2.1 x < w.2.2
  · rw [cCoupling_of_lt h]; exact EReal.coe_ne_bot _
  · rw [cCoupling_of_le (not_lt.1 h)]; exact top_ne_bot

/-- Characterization of when `cCoupling x w` equals a finite real value `(r : EReal)`. -/
theorem cCoupling_eq_coe_iff {x : E} {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} {r : ℝ} :
    cCoupling x w = (r : EReal) ↔ w.2.1 x < w.2.2 ∧ w.1 x = r := by
  by_cases h : w.2.1 x < w.2.2
  · rw [cCoupling_of_lt h]
    simp [EReal.coe_eq_coe_iff, h]
  · rw [cCoupling_of_le (not_lt.1 h)]
    simp [h, EReal.top_ne_coe]

/-- Characterization of when `cCoupling x w = ⊤`. -/
theorem cCoupling_eq_top_iff {x : E} {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} :
    cCoupling x w = ⊤ ↔ w.2.2 ≤ w.2.1 x := by
  by_cases h : w.2.1 x < w.2.2
  · rw [cCoupling_of_lt h]
    simp [h.not_ge, EReal.coe_ne_top]
  · rw [cCoupling_of_le (not_lt.1 h)]
    simp [not_lt.1 h]

/-- At the origin `0 : E`, `0 ≤ cCoupling 0 w` for every dual parameter `w`. -/
theorem cCoupling_zero_left (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    (0 : EReal) ≤ cCoupling (0 : E) w := by
  by_cases h : w.2.1 0 < w.2.2
  · rw [cCoupling_of_lt h, map_zero, EReal.coe_zero]
  · rw [cCoupling_of_le (not_lt.1 h)]; exact le_top

/-- When `0 < α`, `cCoupling x (0, 0, α) = 0` for every `x : E`. -/
theorem cCoupling_zero_dual (x : E) {α : ℝ} (hα : 0 < α) :
    cCoupling x ((0 : StrongDual ℝ E), (0 : StrongDual ℝ E), α) = 0 := by
  rw [cCoupling_of_lt (by simpa using hα)]; simp

/-- Subadditivity of `cCoupling x ·` under addition on `StrongDual ℝ E × StrongDual ℝ E × ℝ`. -/
theorem cCoupling_add_le (x : E) (w₁ w₂ : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    cCoupling x (w₁ + w₂) ≤ cCoupling x w₁ + cCoupling x w₂ := by
  by_cases h₁ : w₁.2.1 x < w₁.2.2
  · by_cases h₂ : w₂.2.1 x < w₂.2.2
    · have h₁₂ : (w₁ + w₂).2.1 x < (w₁ + w₂).2.2 := by simpa using add_lt_add h₁ h₂
      rw [cCoupling_of_lt h₁₂, cCoupling_of_lt h₁, cCoupling_of_lt h₂]
      simp [← EReal.coe_add]
    · rw [cCoupling_of_le (not_lt.1 h₂), EReal.add_top_of_ne_bot (cCoupling_ne_bot x w₁)]
      exact le_top
  · rw [cCoupling_of_le (not_lt.1 h₁), EReal.top_add_of_ne_bot (cCoupling_ne_bot x w₂)]
    exact le_top

/-- `cCoupling x (xStar, yStar, ·)` is antitone in the threshold parameter `α`. -/
theorem cCoupling_mono_alpha (x : E) (xStar yStar : StrongDual ℝ E) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    cCoupling x (xStar, yStar, α₂) ≤ cCoupling x (xStar, yStar, α₁) := by
  by_cases h : yStar x < α₁
  · rw [cCoupling_of_lt (h.trans_le hα), cCoupling_of_lt h]
  · rw [cCoupling_of_le (w := (xStar, yStar, α₁)) (not_lt.1 h)]; exact le_top

end CCoupling

/-! ### Generalized $c$- and $c'$-conjugates, Fenchel–Young, and Galois adjunction -/

section CConjugates

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- The generalized *`c`-conjugate* `f^c(w) = ⨆ x, (cCoupling x w - f x)` of `f : E → EReal`. -/
def cConj (f : E → EReal) (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) : EReal :=
  ⨆ x, (cCoupling x w - f x)

/-- The generalized *`c'`-conjugate* `g^{c'}(x) = ⨆ w, (cPrimeCoupling w x - g w)` of
`g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal`. -/
def cPrimeConj (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) (x : E) : EReal :=
  ⨆ w, (cPrimeCoupling w x - g w)

/-- The pointwise defining formula of `PaperLib.EvenlyConvex.cConj`. -/
theorem cConj_apply (f : E → EReal) (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    cConj f w = ⨆ x, (cCoupling x w - f x) := by exact rfl

/-- The pointwise defining formula of `PaperLib.EvenlyConvex.cPrimeConj`. -/
theorem cPrimeConj_apply (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) (x : E) :
    cPrimeConj g x = ⨆ w, (cPrimeCoupling w x - g w) := by exact rfl

/-- Subtraction form of the generalized Fenchel–Young inequality for `cConj`. -/
theorem sub_le_cConj (f : E → EReal) (x : E) (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    cCoupling x w - f x ≤ cConj f w :=
  le_iSup (fun z ↦ cCoupling z w - f z) x

/-- Upper-bound characterization of `cConj f w`. -/
theorem cConj_le_iff {f : E → EReal} {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} {a : EReal} :
    cConj f w ≤ a ↔ ∀ x, cCoupling x w - f x ≤ a := iSup_le_iff

/-- A bound valid for every term `cCoupling x w - f x` bounds `cConj f w`. -/
theorem cConj_le {f : E → EReal} {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} {a : EReal}
    (h : ∀ x, cCoupling x w - f x ≤ a) : cConj f w ≤ a := iSup_le h

/-- Subtraction form of the generalized Fenchel–Young inequality for `cPrimeConj`. -/
theorem sub_le_cPrimeConj (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal)
    (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) (x : E) :
    cPrimeCoupling w x - g w ≤ cPrimeConj g x :=
  le_iSup (fun z ↦ cPrimeCoupling z x - g z) w

/-- Upper-bound characterization of `cPrimeConj g x`. -/
theorem cPrimeConj_le_iff {g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal} {x : E}
    {a : EReal} : cPrimeConj g x ≤ a ↔ ∀ w, cPrimeCoupling w x - g w ≤ a := iSup_le_iff

/-- A bound valid for every term `cPrimeCoupling w x - g w` bounds `cPrimeConj g x`. -/
theorem cPrimeConj_le {g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal} {x : E} {a : EReal}
    (h : ∀ w, cPrimeCoupling w x - g w ≤ a) : cPrimeConj g x ≤ a := iSup_le h

/-- On the open-half-space domain condition `{x | f x ≠ ⊤} ⊆ {x | yStar x < α}`, `cConj` equals
the classical Fenchel conjugate `fenchelConjugate strongDualPairing f xStar`. -/
theorem cConj_eq_fenchelConjugate_of_subset {f : E → EReal}
    {xStar yStar : StrongDual ℝ E} {α : ℝ}
    (hsub : {x : E | f x ≠ ⊤} ⊆ {x : E | yStar x < α}) :
    cConj f (xStar, yStar, α) = fenchelConjugate strongDualPairing f xStar := by
  rw [cConj_apply, fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  by_cases hx : f x = ⊤
  · simp [hx]
  · rw [cCoupling_of_lt (hsub hx), strongDualPairing_apply]

/-- Whenever `{x | f x ≠ ⊤}` is not contained in `{x | yStar x < α}`, `cConj f (xStar, yStar, α)`
equals `⊤` (unconditionally, even if `f` takes `⊥`). -/
theorem cConj_eq_top_of_not_subset {f : E → EReal}
    {xStar yStar : StrongDual ℝ E} {α : ℝ}
    (hnot : ¬ ({x : E | f x ≠ ⊤} ⊆ {x : E | yStar x < α})) :
    cConj f (xStar, yStar, α) = ⊤ := by
  rw [Set.not_subset] at hnot
  obtain ⟨x₀, hx₀_dom, hx₀_not⟩ := hnot
  have hc : cCoupling x₀ (xStar, yStar, α) = ⊤ := cCoupling_of_le (not_lt.1 hx₀_not)
  have hsub : cCoupling x₀ (xStar, yStar, α) - f x₀ = ⊤ := by
    rw [hc, sub_eq_add_neg]
    exact EReal.top_add_of_ne_bot (mt EReal.neg_eq_bot_iff.1 hx₀_dom)
  exact top_le_iff.1 (hsub ▸ sub_le_cConj f x₀ (xStar, yStar, α))

/-- Unconditional explicit formula for `cConj f (xStar, yStar, α)` in terms of
`fenchelConjugate strongDualPairing f xStar` and the open-half-space domain condition. -/
theorem cConj_eq_ite_fenchelConjugate (f : E → EReal)
    (xStar yStar : StrongDual ℝ E) (α : ℝ) :
    cConj f (xStar, yStar, α) =
      @ite EReal ({x : E | f x ≠ ⊤} ⊆ {x : E | yStar x < α}) (Classical.propDecidable _)
        (fenchelConjugate strongDualPairing f xStar) ⊤ := by
  by_cases hsub : {x : E | f x ≠ ⊤} ⊆ {x : E | yStar x < α}
  · rw [ite_eq_left hsub]; exact cConj_eq_fenchelConjugate_of_subset hsub
  · rw [ite_eq_right hsub]; exact cConj_eq_top_of_not_subset hsub

/-- The `c`-conjugate of the constant `⊤` functional is identically `⊥`. -/
@[simp]
theorem cConj_top (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    cConj (⊤ : E → EReal) w = ⊥ := by simp [cConj_apply]

/-- The `c`-conjugate of the constant `⊥` functional is identically `⊤`. -/
@[simp]
theorem cConj_bot (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    cConj (⊥ : E → EReal) w = ⊤ := by
  refine top_le_iff.1 ?_
  have h := sub_le_cConj (⊥ : E → EReal) 0 w
  simpa [sub_eq_add_neg, EReal.add_top_of_ne_bot (cCoupling_ne_bot 0 w)] using h

/-- If `f` is not identically `⊤`, then `cConj f w ≠ ⊥` for every `w`. -/
theorem cConj_ne_bot_of_exists_ne_top {f : E → EReal} (hf : ∃ x, f x ≠ ⊤)
    (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) : cConj f w ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hf
  have hterm : cCoupling x w - f x ≠ ⊥ := by
    rw [sub_eq_add_neg, ne_eq, EReal.add_eq_bot_iff]
    rintro (h | h)
    · exact cCoupling_ne_bot x w h
    · exact hx (EReal.neg_eq_bot_iff.1 h)
  exact ne_bot_of_le_ne_bot hterm (sub_le_cConj f x w)

/-- `cConj f w = ⊥` holds if and only if `f` is identically `⊤`. -/
theorem cConj_eq_bot_iff {f : E → EReal} {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} :
    cConj f w = ⊥ ↔ ∀ x, f x = ⊤ := by
  refine ⟨fun h x ↦ by_contra fun hx ↦ cConj_ne_bot_of_exists_ne_top ⟨x, hx⟩ w h, fun h ↦ ?_⟩
  simp [cConj_apply, h]

/-- If `f` takes the value `⊥` at some point, then `cConj f w = ⊤` for every `w`. -/
theorem cConj_eq_top_of_eq_bot {f : E → EReal} {x : E} (hx : f x = ⊥)
    (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) : cConj f w = ⊤ := by
  refine top_le_iff.1 ?_
  have h := sub_le_cConj f x w
  rwa [hx, sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot (cCoupling_ne_bot x w)] at h

/-- The `c'`-conjugate of the constant `⊤` functional is identically `⊥`. -/
@[simp]
theorem cPrimeConj_top (x : E) :
    cPrimeConj (⊤ : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) x = ⊥ := by
  simp [cPrimeConj_apply]

/-- The `c'`-conjugate of the constant `⊥` functional is identically `⊤`. -/
@[simp]
theorem cPrimeConj_bot (x : E) :
    cPrimeConj (⊥ : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) x = ⊤ := by
  refine top_le_iff.1 ?_
  have h := sub_le_cPrimeConj (⊥ : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) (0, 0, 1) x
  simpa [cPrimeCoupling_eq, cCoupling_zero_dual x one_pos] using h

/-- Adding a real constant `r` to `f` subtracts `r` from `cConj f`. -/
@[simp]
theorem cConj_add_const (f : E → EReal) (r : ℝ) (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    cConj (fun x ↦ f x + (r : EReal)) w = cConj f w - (r : EReal) := by
  have hiSup_sub : (⨆ x, (cCoupling x w - f x - (r : EReal))) =
      (⨆ x, (cCoupling x w - f x)) - (r : EReal) := by
    refine le_antisymm
      (iSup_le fun x ↦ EReal.sub_le_sub (le_iSup (fun z ↦ cCoupling z w - f z) x) le_rfl) ?_
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r))]
    refine iSup_le fun x ↦ ?_
    rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r))]
    exact le_iSup (fun z ↦ cCoupling z w - f z - (r : EReal)) x
  rw [cConj_apply, cConj_apply, ← hiSup_sub]
  refine iSup_congr fun x ↦ ?_
  by_cases h : w.2.1 x < w.2.2
  · rw [cCoupling_of_lt h]; exact EReal.coe_sub_add_coe (f x) (w.1 x) r
  · rw [cCoupling_of_le (not_lt.1 h)]
    induction f x with
    | bot => simp [EReal.bot_add]
    | coe s => simp [← EReal.coe_add]
    | top => simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot r)]

/-- Explicit formula for `cConj` of a real constant functional: `-r` on `{w | w.1 = 0 ∧ w.2.1 = 0 ∧
0 < w.2.2}` and `⊤` elsewhere. -/
theorem cConj_const (r : ℝ) (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    cConj (fun _ : E ↦ (r : EReal)) w =
      @ite EReal (w.1 = 0 ∧ w.2.1 = 0 ∧ 0 < w.2.2) (Classical.propDecidable _)
        ((-r : ℝ) : EReal) ⊤ := by
  by_cases hw : w.1 = 0 ∧ w.2.1 = 0 ∧ 0 < w.2.2
  · rw [ite_eq_left hw]
    rcases hw with ⟨hw1, hw21, hw22⟩
    refine le_antisymm (cConj_le fun x ↦ ?_) ?_
    · have hlt : w.2.1 x < w.2.2 := by simpa [hw21] using hw22
      rw [cCoupling_of_lt hlt, hw1, zero_apply, EReal.coe_zero, zero_sub, ← EReal.coe_neg]
    · have h := sub_le_cConj (fun _ : E ↦ (r : EReal)) 0 w
      have hlt : w.2.1 0 < w.2.2 := by simpa [hw21] using hw22
      rwa [cCoupling_of_lt hlt, map_zero, EReal.coe_zero, zero_sub, ← EReal.coe_neg] at h
  · rw [ite_eq_right hw]
    refine eq_top_of_forall_coe_le fun M ↦ ?_
    by_cases hw21 : w.2.1 = 0
    · by_cases hw22 : 0 < w.2.2
      · have hw1 : w.1 ≠ 0 := fun h1 ↦ hw ⟨h1, hw21, hw22⟩
        obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, w.1 x₀ ≠ 0 := by
          by_contra hnot; push Not at hnot; exact hw1 (ContinuousLinearMap.ext hnot)
        let x : E := ((M + r + 1) / w.1 x₀) • x₀
        have hxlt : w.2.1 x < w.2.2 := by simpa [hw21] using hw22
        have hxval : w.1 x = M + r + 1 := by
          simp [x, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx₀]
        refine le_trans ?_ (sub_le_cConj (fun _ : E ↦ (r : EReal)) x w)
        rw [cCoupling_of_lt hxlt, hxval, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
      · have hle : w.2.2 ≤ w.2.1 0 := by simpa [hw21] using not_lt.1 hw22
        refine le_trans le_top ?_
        have h := sub_le_cConj (fun _ : E ↦ (r : EReal)) 0 w
        rwa [cCoupling_of_le hle, EReal.top_sub_coe] at h
    · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, w.2.1 x₀ ≠ 0 := by
        by_contra hnot; push Not at hnot; exact hw21 (ContinuousLinearMap.ext hnot)
      let x : E := (w.2.2 / w.2.1 x₀) • x₀
      have hle : w.2.2 ≤ w.2.1 x := by
        simp [x, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx₀]
      refine le_trans le_top ?_
      have h := sub_le_cConj (fun _ : E ↦ (r : EReal)) x w
      rwa [cCoupling_of_le hle, EReal.top_sub_coe] at h

/-- **Generalized Fenchel–Young inequality** in additive form for `cConj`, valid whenever neither
summand is `⊥`. -/
theorem le_add_cConj {f : E → EReal} {x : E} {w : StrongDual ℝ E × StrongDual ℝ E × ℝ}
    (hf : f x ≠ ⊥) (hw : cConj f w ≠ ⊥) : cCoupling x w ≤ f x + cConj f w := by
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot hw]; exact le_top
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal hfx hf).symm⟩
    by_cases hlt : w.2.1 x < w.2.2
    · rw [cCoupling_of_lt hlt, add_comm]
      exact (EReal.sub_le_iff_le_add (.inl hf) (.inl hfx)).1
        (by simpa [cCoupling_of_lt hlt] using sub_le_cConj f x w)
    · have htop : cCoupling x w = ⊤ := cCoupling_of_le (not_lt.1 hlt)
      have hctop : cConj f w = ⊤ := top_le_iff.1 <| by
        have h := sub_le_cConj f x w; rwa [htop, hr, EReal.top_sub_coe] at h
      rw [htop, hctop, EReal.add_top_of_ne_bot hf]

/-- **Generalized Fenchel–Young inequality** in additive form for `cPrimeConj`, valid whenever
neither summand is `⊥`. -/
theorem le_add_cPrimeConj {g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal}
    {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} {x : E}
    (hg : g w ≠ ⊥) (hx : cPrimeConj g x ≠ ⊥) : cPrimeCoupling w x ≤ g w + cPrimeConj g x := by
  rcases eq_or_ne (g w) ⊤ with hgw | hgw
  · rw [hgw, EReal.top_add_of_ne_bot hx]; exact le_top
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, g w = r := ⟨(g w).toReal, (EReal.coe_toReal hgw hg).symm⟩
    by_cases hlt : w.2.1 x < w.2.2
    · rw [cPrimeCoupling_eq, cCoupling_of_lt hlt, add_comm]
      exact (EReal.sub_le_iff_le_add (.inl hg) (.inl hgw)).1
        (by simpa [cPrimeCoupling_eq, cCoupling_of_lt hlt] using sub_le_cPrimeConj g w x)
    · have htop : cPrimeCoupling w x = ⊤ := by
        rw [cPrimeCoupling_eq]; exact cCoupling_of_le (not_lt.1 hlt)
      have hxtop : cPrimeConj g x = ⊤ := top_le_iff.1 <| by
        have h := sub_le_cPrimeConj g w x; rwa [htop, hr, EReal.top_sub_coe] at h
      rw [htop, hxtop, EReal.add_top_of_ne_bot hg]

private lemma cCoupling_sub_le_comm {x : E} {w : StrongDual ℝ E × StrongDual ℝ E × ℝ}
    {a b : EReal} : cCoupling x w - a ≤ b ↔ cCoupling x w - b ≤ a := by
  by_cases h : w.2.1 x < w.2.2
  · rw [cCoupling_of_lt h]; exact EReal.coe_sub_le_comm
  · rw [cCoupling_of_le (not_lt.1 h)]; induction a <;> induction b <;> simp

/-- **Antitone Galois adjunction** between `cConj` and `cPrimeConj`:
`cConj f ≤ g ↔ cPrimeConj g ≤ f`. -/
theorem cConj_le_iff_cPrimeConj_le {f : E → EReal}
    {g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal} :
    cConj f ≤ g ↔ cPrimeConj g ≤ f := by
  constructor
  · intro h x; refine cPrimeConj_le fun w ↦ ?_
    rw [cPrimeCoupling_eq, cCoupling_sub_le_comm]; exact (sub_le_cConj f x w).trans (h w)
  · intro h w; refine cConj_le fun x ↦ ?_
    rw [cCoupling_sub_le_comm, ← cPrimeCoupling_eq]; exact (sub_le_cPrimeConj g w x).trans (h x)

/-- `cConj` reverses the pointwise order on functions `E → EReal`. -/
theorem cConj_antitone : Antitone (cConj (E := E)) := fun _ _ hfg w ↦
  cConj_le fun x ↦ (EReal.sub_le_sub le_rfl (hfg x)).trans (sub_le_cConj _ x w)

/-- `cPrimeConj` reverses the pointwise order on functions `(StrongDual ℝ E × StrongDual ℝ E × ℝ)
→ EReal`. -/
theorem cPrimeConj_antitone : Antitone (cPrimeConj (E := E)) := fun _ _ hgh x ↦
  cPrimeConj_le fun w ↦ (EReal.sub_le_sub le_rfl (hgh w)).trans (sub_le_cPrimeConj _ w x)

/-- `cConj f (xStar, yStar, ·)` is antitone in the threshold parameter `α`. -/
theorem cConj_mono_alpha (f : E → EReal) (xStar yStar : StrongDual ℝ E) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) : cConj f (xStar, yStar, α₂) ≤ cConj f (xStar, yStar, α₁) :=
  cConj_le fun x ↦ (EReal.sub_le_sub (cCoupling_mono_alpha x xStar yStar hα) le_rfl).trans
    (sub_le_cConj f x (xStar, yStar, α₁))

/-- Biconjugate inequality on `E`: `cPrimeConj (cConj f) ≤ f`. -/
theorem cPrimeConj_cConj_le (f : E → EReal) : cPrimeConj (cConj f) ≤ f :=
  cConj_le_iff_cPrimeConj_le.1 le_rfl

/-- Biconjugate inequality on `StrongDual ℝ E × StrongDual ℝ E × ℝ`: `cConj (cPrimeConj g) ≤ g`. -/
theorem cConj_cPrimeConj_le (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) :
    cConj (cPrimeConj g) ≤ g :=
  cConj_le_iff_cPrimeConj_le.2 le_rfl

/-- Biconjugation `f ↦ cPrimeConj (cConj f)` is monotone. -/
theorem cPrimeConj_cConj_mono :
    Monotone (fun f : E → EReal ↦ cPrimeConj (cConj f)) := fun _ _ h ↦
  cPrimeConj_antitone (cConj_antitone h)

/-- Biconjugation `g ↦ cConj (cPrimeConj g)` is monotone. -/
theorem cConj_cPrimeConj_mono :
    Monotone (fun g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal ↦ cConj (cPrimeConj g)) :=
  fun _ _ h ↦ cConj_antitone (cPrimeConj_antitone h)

/-- Triple-conjugate identity: `cConj (cPrimeConj (cConj f)) = cConj f`. -/
theorem cConj_cPrimeConj_cConj (f : E → EReal) :
    cConj (cPrimeConj (cConj f)) = cConj f :=
  le_antisymm (cConj_cPrimeConj_le (cConj f)) (cConj_antitone (cPrimeConj_cConj_le f))

/-- Triple-conjugate identity: `cPrimeConj (cConj (cPrimeConj g)) = cPrimeConj g`. -/
theorem cPrimeConj_cConj_cPrimeConj (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) :
    cPrimeConj (cConj (cPrimeConj g)) = cPrimeConj g :=
  le_antisymm (cPrimeConj_cConj_le (cPrimeConj g)) (cPrimeConj_antitone (cConj_cPrimeConj_le g))

/-- When `g` avoids `⊥`, `cPrimeConj g x` is the supremum over `{w | g w ≠ ⊤}`. -/
theorem cPrimeConj_eq_iSup_dom {g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal}
    (hg : ∀ w, g w ≠ ⊥) (x : E) :
    cPrimeConj g x = ⨆ w ∈ {w | g w ≠ ⊤}, (cCoupling x w - g w) := by
  refine le_antisymm ?_ (iSup₂_le fun w _ ↦ ?_)
  · refine cPrimeConj_le fun w ↦ ?_
    induction hw : g w with
    | bot => exact absurd hw (hg w)
    | top => simp
    | coe _ =>
      rw [cPrimeCoupling_eq, ← hw]
      exact le_iSup_of_le w (le_iSup_of_le (by simp [hw] : w ∈ {w | g w ≠ ⊤}) le_rfl)
  · rw [← cPrimeCoupling_eq]; exact sub_le_cPrimeConj g w x

/-- When `f` is not identically `⊤`, `cPrimeConj (cConj f) x` is the supremum over
`{w | cConj f w ≠ ⊤}`. -/
theorem cPrimeConj_cConj_eq_iSup_dom {f : E → EReal} (hf : ∃ x₀, f x₀ ≠ ⊤) (x : E) :
    cPrimeConj (cConj f) x = ⨆ w ∈ {w | cConj f w ≠ ⊤}, (cCoupling x w - cConj f w) :=
  cPrimeConj_eq_iSup_dom (cConj_ne_bot_of_exists_ne_top hf) x

end CConjugates

/-! ### $e'$-convex functions, $e'$-convex sets, and their hulls -/

section EPrimeConvex

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- A function `g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal` is *`e'`-convex* if it is a
pointwise supremum of `c'`-elementary functions `w ↦ cCoupling p.1 w - (p.2 : EReal)` over some
(possibly empty) set `D : Set (E × ℝ)`. -/
def IsEPrimeConvexFun (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) : Prop :=
  ∃ D : Set (E × ℝ), ∀ w, g w = ⨆ p ∈ D, (cCoupling p.1 w - (p.2 : EReal))

/-- The defining characterization of `PaperLib.EvenlyConvex.IsEPrimeConvexFun g`. -/
theorem isEPrimeConvexFun_def (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) :
    IsEPrimeConvexFun g ↔
      ∃ D : Set (E × ℝ), ∀ w, g w = ⨆ p ∈ D, (cCoupling p.1 w - (p.2 : EReal)) := Iff.rfl

/-- Characterization of `PaperLib.EvenlyConvex.IsEPrimeConvexFun g`. -/
@[grind =]
theorem isEPrimeConvexFun_iff {g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal} :
    IsEPrimeConvexFun g ↔
      ∃ D : Set (E × ℝ), ∀ w, g w = ⨆ p ∈ D, (cCoupling p.1 w - (p.2 : EReal)) := Iff.rfl

/-- The constant `⊤` functional on `StrongDual ℝ E × StrongDual ℝ E × ℝ` is `e'`-convex. -/
theorem isEPrimeConvexFun_top :
    IsEPrimeConvexFun (⊤ : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) := by
  refine ⟨{p : E × ℝ | p.1 = 0 ∧ ∃ n : ℕ, p.2 = -(n : ℝ)}, fun w ↦ ?_⟩
  refine Eq.symm <| eq_top_of_forall_coe_le fun r ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hmem : ((0 : E), -(n : ℝ)) ∈ {p : E × ℝ | p.1 = 0 ∧ ∃ m : ℕ, p.2 = -(m : ℝ)} :=
    ⟨rfl, n, rfl⟩
  have hle : (n : EReal) ≤ cCoupling (0 : E) w - ((-(n : ℝ) : ℝ) : EReal) := by
    rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
    simpa using add_le_add (cCoupling_zero_left w) (le_refl ((n : ℝ) : EReal))
  exact (EReal.coe_le_coe_iff.2 hn.le).trans
    (hle.trans (le_iSup_of_le ((0 : E), -(n : ℝ)) (le_iSup_of_le hmem le_rfl)))

/-- The constant `⊥` functional on `StrongDual ℝ E × StrongDual ℝ E × ℝ` is `e'`-convex. -/
theorem isEPrimeConvexFun_bot :
    IsEPrimeConvexFun (⊥ : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) :=
  ⟨∅, fun _ ↦ by simp⟩

/-- An arbitrary pointwise supremum of `e'`-convex functions is `e'`-convex. -/
theorem isEPrimeConvexFun_iSup {ι : Sort*}
    {g : ι → (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal}
    (hg : ∀ i, IsEPrimeConvexFun (g i)) : IsEPrimeConvexFun (fun w ↦ ⨆ i, g i w) := by
  choose D hD using hg
  refine ⟨⋃ i, D i, fun w ↦ le_antisymm ?_ ?_⟩
  · refine iSup_le fun i ↦ ?_
    rw [hD i w]
    exact iSup₂_le fun p hp ↦ le_iSup_of_le p (le_iSup_of_le (mem_iUnion.2 ⟨i, hp⟩) le_rfl)
  · refine iSup₂_le fun p hp ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    refine le_trans ?_ (le_iSup (fun j ↦ g j w) i)
    rw [hD i w]
    exact le_iSup_of_le p (le_iSup_of_le hi le_rfl)

/-- The pointwise supremum of any set of `e'`-convex functions is `e'`-convex. -/
theorem isEPrimeConvexFun_sSup {S : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal)}
    (hS : ∀ g ∈ S, IsEPrimeConvexFun g) : IsEPrimeConvexFun (sSup S) := by
  have hsup : sSup S = fun w ↦ ⨆ g : S, g.val w := by ext w; simp [sSup_apply]
  rw [hsup]
  exact isEPrimeConvexFun_iSup fun g : S ↦ hS g.val g.property

/-- The pointwise maximum of two `e'`-convex functions is `e'`-convex. -/
theorem isEPrimeConvexFun_sup {g₁ g₂ : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal}
    (h₁ : IsEPrimeConvexFun g₁) (h₂ : IsEPrimeConvexFun g₂) :
    IsEPrimeConvexFun (fun w ↦ g₁ w ⊔ g₂ w) := by
  have hsup : (fun w ↦ g₁ w ⊔ g₂ w) = fun w ↦ ⨆ b : Bool, cond b g₁ g₂ w := by
    ext w; simp [iSup_bool_eq]
  rw [hsup]
  exact isEPrimeConvexFun_iSup fun b ↦ Bool.rec h₂ h₁ b

/-- The *`e'`-convex hull* of `g` is the pointwise supremum of all `e'`-convex minorants of `g`. -/
def ePrimeConvexFunHull (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal)
    (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) : EReal :=
  ⨆ k : {k // IsEPrimeConvexFun k ∧ k ≤ g}, k.val w

/-- The function-level defining formula of `PaperLib.EvenlyConvex.ePrimeConvexFunHull`. -/
theorem ePrimeConvexFunHull_def (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) :
    ePrimeConvexFunHull g = fun w ↦ ⨆ k : {k // IsEPrimeConvexFun k ∧ k ≤ g}, k.val w := by
  exact rfl

/-- The pointwise defining formula of `PaperLib.EvenlyConvex.ePrimeConvexFunHull`. -/
theorem ePrimeConvexFunHull_apply (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal)
    (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) :
    ePrimeConvexFunHull g w = ⨆ k : {k // IsEPrimeConvexFun k ∧ k ≤ g}, k.val w := by
  exact rfl

/-- The `e'`-convex hull of any functional is `e'`-convex. -/
theorem isEPrimeConvexFun_ePrimeConvexFunHull
    (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) :
    IsEPrimeConvexFun (ePrimeConvexFunHull g) := by
  rw [ePrimeConvexFunHull_def]
  exact isEPrimeConvexFun_iSup fun k ↦ k.property.1

/-- `ePrimeConvexFunHull g` lies pointwise below `g`. -/
theorem ePrimeConvexFunHull_le (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) :
    ePrimeConvexFunHull g ≤ g := fun w ↦ iSup_le fun k ↦ k.property.2 w

/-- Every `e'`-convex minorant of `g` lies below `ePrimeConvexFunHull g`. -/
theorem le_ePrimeConvexFunHull {g k : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal}
    (hk : IsEPrimeConvexFun k) (hkg : k ≤ g) : k ≤ ePrimeConvexFunHull g :=
  fun w ↦ le_iSup (fun m : {m // IsEPrimeConvexFun m ∧ m ≤ g} ↦ m.val w) ⟨k, hk, hkg⟩

/-- An `e'`-convex function equals its own `e'`-convex hull. -/
theorem IsEPrimeConvexFun.ePrimeConvexFunHull_eq
    {g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal} (hg : IsEPrimeConvexFun g) :
    ePrimeConvexFunHull g = g :=
  le_antisymm (ePrimeConvexFunHull_le g) (le_ePrimeConvexFunHull hg le_rfl)

/-- `ePrimeConvexFunHull` is monotone. -/
@[gcongr]
theorem ePrimeConvexFunHull_mono {g₁ g₂ : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal}
    (h : g₁ ≤ g₂) : ePrimeConvexFunHull g₁ ≤ ePrimeConvexFunHull g₂ :=
  le_ePrimeConvexFunHull (isEPrimeConvexFun_ePrimeConvexFunHull g₁)
    ((ePrimeConvexFunHull_le g₁).trans h)

/-- `ePrimeConvexFunHull` is idempotent. -/
@[simp]
theorem ePrimeConvexFunHull_idem (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) :
    ePrimeConvexFunHull (ePrimeConvexFunHull g) = ePrimeConvexFunHull g :=
  (isEPrimeConvexFun_ePrimeConvexFunHull g).ePrimeConvexFunHull_eq

/-- A subset `K ⊆ (StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ` is *`e'`-convex* if it is the real
epigraph of an `e'`-convex function. -/
def IsEPrimeConvexSet (K : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) : Prop :=
  ∃ g, IsEPrimeConvexFun g ∧ K = {p | g p.1 ≤ (p.2 : EReal)}

/-- The defining characterization of `PaperLib.EvenlyConvex.IsEPrimeConvexSet`. -/
theorem isEPrimeConvexSet_def (K : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) :
    IsEPrimeConvexSet K ↔ ∃ g, IsEPrimeConvexFun g ∧ K = {p | g p.1 ≤ (p.2 : EReal)} := Iff.rfl

/-- Characterization of `PaperLib.EvenlyConvex.IsEPrimeConvexSet` as the epigraph of an `e'`-convex
function. -/
theorem isEPrimeConvexSet_iff {K : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)} :
    IsEPrimeConvexSet K ↔ ∃ g, IsEPrimeConvexFun g ∧ K = {p | g p.1 ≤ (p.2 : EReal)} := Iff.rfl

/-- The real epigraph of an `e'`-convex function is an `e'`-convex set. -/
theorem IsEPrimeConvexFun.isEPrimeConvexSet_epigraph
    {g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal} (hg : IsEPrimeConvexFun g) :
    IsEPrimeConvexSet {p | g p.1 ≤ (p.2 : EReal)} := ⟨g, hg, rfl⟩

/-- The empty set is `e'`-convex (as the real epigraph of `⊤`). -/
theorem isEPrimeConvexSet_empty :
    IsEPrimeConvexSet (∅ : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) :=
  ⟨⊤, isEPrimeConvexFun_top, by ext p; simp [EReal.coe_ne_top]⟩

/-- The full space `Set.univ` is `e'`-convex (as the real epigraph of `⊥`). -/
theorem isEPrimeConvexSet_univ :
    IsEPrimeConvexSet (univ : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) :=
  ⟨⊥, isEPrimeConvexFun_bot, by ext p; simp⟩

/-- An arbitrary intersection of `e'`-convex sets is `e'`-convex. -/
theorem isEPrimeConvexSet_iInter {ι : Sort*}
    {K : ι → Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)}
    (hK : ∀ i, IsEPrimeConvexSet (K i)) : IsEPrimeConvexSet (⋂ i, K i) := by
  choose g hg_fun hg_eq using hK
  refine ⟨fun w ↦ ⨆ i, g i w, isEPrimeConvexFun_iSup hg_fun, ?_⟩
  ext p
  simp only [mem_iInter, mem_ofPred_eq, iSup_le_iff]
  exact forall_congr' fun i ↦ by rw [hg_eq i, mem_ofPred_eq]

/-- An arbitrary set-indexed intersection of `e'`-convex sets is `e'`-convex. -/
theorem isEPrimeConvexSet_sInter {S : Set (Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ))}
    (hS : ∀ K ∈ S, IsEPrimeConvexSet K) : IsEPrimeConvexSet (⋂₀ S) := by
  rw [sInter_eq_iInter]
  exact isEPrimeConvexSet_iInter fun K : S ↦ hS K.val K.property

/-- The intersection of two `e'`-convex sets is `e'`-convex. -/
theorem isEPrimeConvexSet_inter {K₁ K₂ : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)}
    (h₁ : IsEPrimeConvexSet K₁) (h₂ : IsEPrimeConvexSet K₂) : IsEPrimeConvexSet (K₁ ∩ K₂) := by
  obtain ⟨g₁, hg₁, rfl⟩ := h₁
  obtain ⟨g₂, hg₂, rfl⟩ := h₂
  refine ⟨fun w ↦ g₁ w ⊔ g₂ w, isEPrimeConvexFun_sup hg₁ hg₂, ?_⟩
  ext p; simp

/-- The *`e'`-convex hull* of `A ⊆ (StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ` is the
intersection of all `e'`-convex supersets of `A`. -/
def ePrimeConvexSetHull (A : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) :
    Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ) :=
  ⋂ (K : Set _) (_ : IsEPrimeConvexSet K ∧ A ⊆ K), K

/-- The defining intersection formula of `PaperLib.EvenlyConvex.ePrimeConvexSetHull`. -/
theorem ePrimeConvexSetHull_def (A : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) :
    ePrimeConvexSetHull A = ⋂ (K : Set _) (_ : IsEPrimeConvexSet K ∧ A ⊆ K), K := by exact rfl

/-- Membership characterization of `PaperLib.EvenlyConvex.ePrimeConvexSetHull A`. -/
theorem mem_ePrimeConvexSetHull_iff {A : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)}
    {p : (StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ} :
    p ∈ ePrimeConvexSetHull A ↔ ∀ K, IsEPrimeConvexSet K → A ⊆ K → p ∈ K := by
  simp only [ePrimeConvexSetHull_def, mem_iInter, and_imp]

/-- The `e'`-convex hull of any set is `e'`-convex. -/
theorem isEPrimeConvexSet_ePrimeConvexSetHull
    (A : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) :
    IsEPrimeConvexSet (ePrimeConvexSetHull A) := by
  rw [ePrimeConvexSetHull_def]
  exact isEPrimeConvexSet_iInter fun _ ↦ isEPrimeConvexSet_iInter fun h ↦ h.1

/-- Every set is contained in its `e'`-convex hull. -/
theorem subset_ePrimeConvexSetHull (A : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) :
    A ⊆ ePrimeConvexSetHull A :=
  fun _ hp ↦ mem_ePrimeConvexSetHull_iff.2 fun _ _ hAK ↦ hAK hp

/-- `ePrimeConvexSetHull A` is the smallest `e'`-convex set containing `A`. -/
theorem ePrimeConvexSetHull_min {A K : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)}
    (hAK : A ⊆ K) (hK : IsEPrimeConvexSet K) : ePrimeConvexSetHull A ⊆ K :=
  fun _ hp ↦ mem_ePrimeConvexSetHull_iff.1 hp K hK hAK

/-- `ePrimeConvexSetHull` is monotone. -/
@[gcongr]
theorem ePrimeConvexSetHull_mono {A₁ A₂ : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)}
    (h : A₁ ⊆ A₂) : ePrimeConvexSetHull A₁ ⊆ ePrimeConvexSetHull A₂ :=
  ePrimeConvexSetHull_min (h.trans (subset_ePrimeConvexSetHull A₂))
    (isEPrimeConvexSet_ePrimeConvexSetHull A₂)

/-- An `e'`-convex set equals its own `e'`-convex hull. -/
theorem IsEPrimeConvexSet.ePrimeConvexSetHull_eq
    {K : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)} (hK : IsEPrimeConvexSet K) :
    ePrimeConvexSetHull K = K :=
  Subset.antisymm (ePrimeConvexSetHull_min Subset.rfl hK) (subset_ePrimeConvexSetHull K)

/-- `ePrimeConvexSetHull` is idempotent. -/
@[simp]
theorem ePrimeConvexSetHull_idem (A : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) :
    ePrimeConvexSetHull (ePrimeConvexSetHull A) = ePrimeConvexSetHull A :=
  (isEPrimeConvexSet_ePrimeConvexSetHull A).ePrimeConvexSetHull_eq

/-- The `e'`-convex hull of `∅` is `∅`. -/
@[simp]
theorem ePrimeConvexSetHull_empty :
    ePrimeConvexSetHull (∅ : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) = ∅ :=
  isEPrimeConvexSet_empty.ePrimeConvexSetHull_eq

/-- The `e'`-convex hull of `Set.univ` is `Set.univ`. -/
@[simp]
theorem ePrimeConvexSetHull_univ :
    ePrimeConvexSetHull (univ : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) = univ :=
  isEPrimeConvexSet_univ.ePrimeConvexSetHull_eq

/-- The dual vertical ray-halfspace `{(0, 0, α, s) | 0 < α ∧ r ≤ s}` is `e'`-convex in
`(StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ`. -/
theorem isEPrimeConvexSet_zero_zero_pos_ge (r : ℝ) :
    IsEPrimeConvexSet {p : (StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ |
      p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ r ≤ p.2} := by
  let g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal :=
    fun w ↦ ⨆ p ∈ {q : E × ℝ | q.2 = -r}, (cCoupling p.1 w - (p.2 : EReal))
  have hg : IsEPrimeConvexFun g := ⟨{q : E × ℝ | q.2 = -r}, fun _ ↦ rfl⟩
  refine ⟨g, hg, ?_⟩
  have hge : g = cConj (fun _ : E ↦ ((-r : ℝ) : EReal)) := by
    ext w
    refine le_antisymm (iSup₂_le fun q hq ↦ ?_) (cConj_le fun x ↦ ?_)
    · rw [hq]; exact sub_le_cConj (fun _ : E ↦ ((-r : ℝ) : EReal)) q.1 w
    · exact le_iSup_of_le (x, -r) (le_iSup_of_le (rfl : ((x, -r) : E × ℝ).2 = -r) le_rfl)
  ext p
  rw [hge, mem_ofPred_eq, mem_ofPred_eq, cConj_const (-r) p.1]
  by_cases hp : p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2
  · simp [hp, neg_neg, EReal.coe_le_coe_iff]
  · simp only [hp, ↓reduceIte, top_le_iff, EReal.coe_ne_top, iff_false]
    exact fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩

/-- The `e'`-convex hull of `{(0, 0, α, s) | 0 < α ∧ r < s}` is
`{(0, 0, α, s) | 0 < α ∧ r ≤ s}`. -/
theorem ePrimeConvexSetHull_zero_zero_pos_gt (r : ℝ) :
    ePrimeConvexSetHull {p : (StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ |
      p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ r < p.2} =
      {p : (StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ |
        p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ r ≤ p.2} := by
  refine Subset.antisymm (ePrimeConvexSetHull_min ?_ (isEPrimeConvexSet_zero_zero_pos_ge r)) ?_
  · exact fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.le⟩
  · intro p hp
    refine mem_ePrimeConvexSetHull_iff.2 fun K hK hsub ↦ ?_
    obtain ⟨g, _, rfl⟩ := hK
    have hn : ∀ n : ℕ, g p.1 ≤ ((p.2 + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := fun n ↦
      hsub (a := (p.1, p.2 + 1 / ((n : ℝ) + 1)))
        ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans_lt (lt_add_of_pos_right p.2
          (div_pos one_pos (by positivity)))⟩
    rw [mem_ofPred_eq]
    induction hgval : g p.1 with
    | bot => exact bot_le
    | top =>
      have h0 := hn 0
      rw [hgval, top_le_iff] at h0
      exact absurd h0 (EReal.coe_ne_top _)
    | coe t =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨n, hn_gt⟩ := exists_nat_gt (1 / (t - p.2))
      have hpos : 0 < t - p.2 := sub_pos.2 hlt
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv : 1 / ((n : ℝ) + 1) < t - p.2 := by
        rw [div_lt_comm₀ hn1_pos hpos]
        exact hn_gt.trans (lt_add_one _)
      have hle := hn n
      rw [hgval, EReal.coe_le_coe_iff] at hle
      linarith

/-- The `e'`-convex hull of the unbounded dual ray `{(0, 0, α, s) | 0 < α}` is `Set.univ`. -/
theorem ePrimeConvexSetHull_zero_zero_pos_univ :
    ePrimeConvexSetHull {p : (StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ |
      p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} =
      (univ : Set ((StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ)) := by
  refine Subset.antisymm (subset_univ _) fun p _ ↦ mem_ePrimeConvexSetHull_iff.2 fun K hK hsub ↦ ?_
  obtain ⟨g, ⟨D, hD⟩, rfl⟩ := hK
  have hD_empty : D = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q hq ↦ ?_
    have hmem : (((0 : StrongDual ℝ E), (0 : StrongDual ℝ E), (1 : ℝ)), -q.2 - 1) ∈
        {p : (StrongDual ℝ E × StrongDual ℝ E × ℝ) × ℝ |
          p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} := ⟨rfl, rfl, one_pos⟩
    have hle : g (0, 0, 1) ≤ ((-q.2 - 1 : ℝ) : EReal) := hsub hmem
    have hge : ((-q.2 : ℝ) : EReal) ≤ g (0, 0, 1) := by
      rw [hD]
      refine le_trans ?_ (le_iSup_of_le q (le_iSup_of_le hq le_rfl))
      rw [cCoupling_zero_dual q.1 one_pos, zero_sub, EReal.coe_neg]
    have hcontr := EReal.coe_le_coe_iff.1 (hge.trans hle)
    linarith
  have hg_bot : g p.1 = ⊥ := by rw [hD p.1, hD_empty]; simp
  rw [mem_ofPred_eq, hg_bot]
  exact bot_le

end EPrimeConvex

/-! ### Separation and evenly convex Fenchel–Moreau theorem -/

section FenchelMoreau

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Every `c`-elementary function `x ↦ cCoupling x w - (β : EReal)` is evenly convex on `E`. -/
theorem isEvenlyConvexFun_cElementary (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) (β : ℝ) :
    IsEvenlyConvexFun (fun x : E ↦ cCoupling x w - (β : EReal)) := by
  rw [isEvenlyConvexFun_iff]
  let φ₁ : StrongDual ℝ (E × ℝ) := w.2.1.comp (ContinuousLinearMap.fst ℝ E ℝ)
  let φ₂ : StrongDual ℝ (E × ℝ) :=
    w.1.comp (ContinuousLinearMap.fst ℝ E ℝ) - ContinuousLinearMap.snd ℝ E ℝ
  have hepi : {p : E × ℝ | cCoupling p.1 w - (β : EReal) ≤ (p.2 : EReal)} =
      {p : E × ℝ | φ₁ p < w.2.2} ∩ {p : E × ℝ | φ₂ p ≤ β} := by
    ext p
    by_cases h : w.2.1 p.1 < w.2.2
    · have hφ₁ : φ₁ p < w.2.2 := h
      rw [mem_ofPred_eq, cCoupling_of_lt h, ← EReal.coe_sub, EReal.coe_le_coe_iff, mem_inter_iff,
        mem_ofPred_eq, mem_ofPred_eq]
      simp only [hφ₁, true_and, φ₂, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
    · have hle : w.2.2 ≤ φ₁ p := not_lt.1 h
      simp [cCoupling_of_le (not_lt.1 h), EReal.coe_ne_top, hle.not_gt]
  rw [hepi]
  exact isEvenlyConvex_inter (isEvenlyConvex_setOf_lt φ₁ w.2.2) (isEvenlyConvex_setOf_le φ₂ β)

private lemma epigraph_separator_snd_nonpos {f : E → EReal} {x₁ : E} {r₁ : ℝ}
    (hf₁ : f x₁ = (r₁ : EReal)) (φ : StrongDual ℝ (E × ℝ)) {c : ℝ}
    (hsep : ∀ p : E × ℝ, f p.1 ≤ (p.2 : EReal) → φ p < c) : φ (0, 1) ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  let z : E × ℝ := (x₁, max r₁ ((c - φ (x₁, 0) + 1) / φ (0, 1)))
  have hz_mem : f z.1 ≤ (z.2 : EReal) := by rw [hf₁, EReal.coe_le_coe_iff]; exact le_max_left _ _
  have hz_sep := hsep z hz_mem
  have hdecomp : z = (x₁, 0) + z.2 • ((0 : E), (1 : ℝ)) := by ext <;> simp [z]
  rw [hdecomp, map_add, map_smul, smul_eq_mul] at hz_sep
  have hmul : c - φ (x₁, 0) + 1 ≤ z.2 * φ (0, 1) := by
    have := mul_le_mul_of_nonneg_right (le_max_right r₁ ((c - φ (x₁, 0) + 1) / φ (0, 1))) hpos.le
    rwa [div_mul_cancel₀ _ hpos.ne'] at this
  linarith

private lemma nonvertical_minorant_of_sep {f : E → EReal}
    (φ : StrongDual ℝ (E × ℝ)) {c : ℝ} (hneg : φ (0, 1) < 0)
    (hsep : ∀ p : E × ℝ, f p.1 ≤ (p.2 : EReal) → φ p < c) :
    ∃ (xStar : StrongDual ℝ E) (β : ℝ),
      (∀ x, ((xStar x - β : ℝ) : EReal) ≤ f x) ∧
      ∀ x (γ : ℝ), φ (x, γ) = c → xStar x - β = γ := by
  let μ : ℝ := -φ (0, 1)
  have hμ : 0 < μ := neg_pos.2 hneg
  let zStar : StrongDual ℝ E := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let xStar : StrongDual ℝ E := μ⁻¹ • zStar
  let β : ℝ := c / μ
  have hφ_eq (y : E) (s : ℝ) : φ (y, s) = μ * xStar y - μ * s := by
    have hdec : (y, s) = ContinuousLinearMap.inl ℝ E ℝ y + s • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    have hz : φ (ContinuousLinearMap.inl ℝ E ℝ y) = μ * xStar y := by
      simp [xStar, zStar, mul_inv_cancel_left₀ hμ.ne']
    have hlam : φ (0, 1) = -μ := by simp [μ]
    rw [hdec, map_add, map_smul, smul_eq_mul, hz, hlam]; ring
  have hc_eq : μ * β = c := mul_div_cancel₀ c hμ.ne'
  refine ⟨xStar, β, fun x ↦ ?_, fun x γ hγ ↦ ?_⟩
  · induction hfx : f x with
    | bot =>
      have hlt := hsep (x, xStar x - β) (by rw [hfx]; exact bot_le)
      rw [hφ_eq] at hlt; linarith
    | top => exact le_top
    | coe r =>
      have hlt := hsep (x, r) (by rw [hfx])
      rw [hφ_eq] at hlt
      rw [EReal.coe_le_coe_iff]
      have hlt' : μ * (xStar x - r) < μ * β := by linarith
      linarith [lt_of_mul_lt_mul_left hlt' hμ.le]
  · rw [hφ_eq] at hγ
    exact mul_left_cancel₀ hμ.ne' (by linarith : μ * (xStar x - β) = μ * γ)

/-- **$c$-elementary separation lemma**: if `f : E → EReal` is evenly convex and avoids `⊥`, then
for every `x₀ : E` and real `γ < f x₀`, there exist `w` and `β : ℝ` such that
`cCoupling x w - (β : EReal) ≤ f x` for all `x` and `(γ : EReal) < cCoupling x₀ w - (β : EReal)`. -/
theorem exists_cElementary_le_of_lt {f : E → EReal} (hf : IsEvenlyConvexFun f)
    (hbot : ∀ x, f x ≠ ⊥) {x₀ : E} {γ : ℝ} (hγ : (γ : EReal) < f x₀) :
    ∃ (w : StrongDual ℝ E × StrongDual ℝ E × ℝ) (β : ℝ),
      (∀ x, cCoupling x w - (β : EReal) ≤ f x) ∧ (γ : EReal) < cCoupling x₀ w - (β : EReal) := by
  by_cases htop : ∀ x, f x = ⊤
  · exact ⟨(0, 0, 0), 0, fun x ↦ by simp [htop x], by simp⟩
  · push Not at htop
    obtain ⟨x₁, hx₁⟩ := htop
    let r₁ : ℝ := (f x₁).toReal
    have hf₁ : f x₁ = (r₁ : EReal) := (EReal.coe_toReal hx₁ (hbot x₁)).symm
    obtain ⟨γ', hγγ', hγ'f⟩ := exists_coe_between_of_lt hγ
    have hp₀ : (x₀, γ') ∉ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by simp [not_le.2 hγ'f]
    obtain ⟨φ, hφ⟩ := isEvenlyConvex_iff_lt.1 (isEvenlyConvexFun_iff.1 hf) (x₀, γ') hp₀
    have hnonpos := epigraph_separator_snd_nonpos hf₁ φ hφ
    rcases lt_or_eq_of_le hnonpos with hneg | hzero
    · obtain ⟨xStar, β, hle, heq⟩ := nonvertical_minorant_of_sep φ hneg hφ
      have heq₀ : xStar x₀ - β = γ' := heq x₀ γ' rfl
      refine ⟨(xStar, 0, 1), β, fun x ↦ ?_, ?_⟩
      · have hlt : (0 : StrongDual ℝ E) x < (1 : ℝ) := by simp
        rw [cCoupling_of_lt hlt, ← EReal.coe_sub]; exact hle x
      · have hlt₀ : (0 : StrongDual ℝ E) x₀ < (1 : ℝ) := by simp
        rw [cCoupling_of_lt hlt₀, ← EReal.coe_sub, heq₀]; exact hγγ'
    · have hp₁ : (x₁, r₁ - 1) ∉ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
        simp only [mem_ofPred_eq, hf₁, EReal.coe_le_coe_iff, not_le]
        exact sub_one_lt r₁
      obtain ⟨ψ, hψ⟩ := isEvenlyConvex_iff_lt.1 (isEvenlyConvexFun_iff.1 hf) (x₁, r₁ - 1) hp₁
      have hnonpos' := epigraph_separator_snd_nonpos hf₁ ψ hψ
      have hneg' : ψ (0, 1) < 0 := by
        refine lt_of_le_of_ne hnonpos' fun h0 ↦ ?_
        have hlt := hψ (x₁, r₁) (by rw [mem_ofPred_eq, hf₁])
        have h1 : (x₁, r₁) = (x₁, r₁ - 1) + (1 : ℝ) • ((0 : E), (1 : ℝ)) := by ext <;> simp
        rw [h1, map_add, map_smul, smul_eq_mul, h0, mul_zero, add_zero] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨xStar, β, hle, _⟩ := nonvertical_minorant_of_sep ψ hneg' hψ
      let zStar : StrongDual ℝ E := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
      have hz_lt : ∀ x, f x ≠ ⊤ → zStar x < zStar x₀ := by
        intro x hx
        let rx : ℝ := (f x).toReal
        have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx (hbot x)).symm
        have hlt := hφ (x, rx) (by rw [mem_ofPred_eq, hfx])
        have hxdec : (x, rx) =
            ContinuousLinearMap.inl ℝ E ℝ x + rx • ((0 : E), (1 : ℝ)) := by ext <;> simp
        have hx₀dec : (x₀, γ') =
            ContinuousLinearMap.inl ℝ E ℝ x₀ + γ' • ((0 : E), (1 : ℝ)) := by ext <;> simp
        rw [hxdec, hx₀dec] at hlt
        simp only [map_add, map_smul, smul_eq_mul, hzero, mul_zero, add_zero] at hlt
        exact hlt
      refine ⟨(xStar, zStar, zStar x₀), β, fun x ↦ ?_, ?_⟩
      · rcases eq_or_ne (f x) ⊤ with hx | hx
        · rw [hx]; exact le_top
        · rw [cCoupling_of_lt (hz_lt x hx), ← EReal.coe_sub]; exact hle x
      · rw [cCoupling_of_le le_rfl, EReal.top_sub_coe]; exact EReal.coe_lt_top _

/-- The `c`-conjugate `cConj f` of any function `f : E → EReal` is `e'`-convex. -/
theorem isEPrimeConvexFun_cConj (f : E → EReal) : IsEPrimeConvexFun (cConj f) := by
  have hsup : cConj f = fun w ↦ ⨆ x : E, (cCoupling x w - f x) := rfl
  rw [hsup]
  refine isEPrimeConvexFun_iSup fun x ↦ ?_
  induction hfx : f x with
  | bot =>
    have htop : (fun w : StrongDual ℝ E × StrongDual ℝ E × ℝ ↦ cCoupling x w - ⊥) = ⊤ := by
      ext w
      rw [sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot (cCoupling_ne_bot x w),
        Pi.top_apply]
    rw [htop]; exact isEPrimeConvexFun_top
  | top =>
    have hbot : (fun w : StrongDual ℝ E × StrongDual ℝ E × ℝ ↦ cCoupling x w - ⊤) = ⊥ := by
      ext w; simp
    rw [hbot]; exact isEPrimeConvexFun_bot
  | coe r => exact ⟨{(x, r)}, fun w ↦ by simp⟩

/-- The `c'`-conjugate `cPrimeConj g` of any function `g` is evenly convex on `E`. -/
theorem isEvenlyConvexFun_cPrimeConj
    (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) :
    IsEvenlyConvexFun (cPrimeConj g) := by
  have hsup : cPrimeConj g = fun x ↦ ⨆ w, (cPrimeCoupling w x - g w) := rfl
  rw [hsup]
  refine isEvenlyConvexFun_iSup fun w ↦ ?_
  induction hgw : g w with
  | bot =>
    have htop : (fun x : E ↦ cPrimeCoupling w x - ⊥) = ⊤ := by
      ext x
      rw [cPrimeCoupling_eq, sub_eq_add_neg, EReal.neg_bot,
        EReal.add_top_of_ne_bot (cCoupling_ne_bot x w), Pi.top_apply]
    rw [htop]; exact isEvenlyConvexFun_top
  | top =>
    have hbot : (fun x : E ↦ cPrimeCoupling w x - ⊤) = ⊥ := by ext x; simp
    rw [hbot]; exact isEvenlyConvexFun_bot
  | coe β => simpa only [cPrimeCoupling_eq] using isEvenlyConvexFun_cElementary w β

/-- **Evenly convex Fenchel–Moreau theorem (functions on `E`)**: if `f : E → EReal` is evenly
convex and never takes `⊥`, then `cPrimeConj (cConj f) = f`. -/
theorem IsEvenlyConvexFun.cPrimeConj_cConj_eq {f : E → EReal}
    (hf : IsEvenlyConvexFun f) (hbot : ∀ x, f x ≠ ⊥) : cPrimeConj (cConj f) = f := by
  refine le_antisymm (cPrimeConj_cConj_le f) fun x₀ ↦ ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨γ, hγ_gt, hγ_lt⟩ := exists_coe_between_of_lt hlt
  obtain ⟨w, β, hminor, hx₀_gt⟩ := exists_cElementary_le_of_lt hf hbot hγ_lt
  have hcw : cConj f w ≤ (β : EReal) := cConj_le fun x ↦ by
    rw [cCoupling_sub_le_comm]; exact hminor x
  have hle : cCoupling x₀ w - (β : EReal) ≤ cPrimeConj (cConj f) x₀ := by
    refine le_trans (EReal.sub_le_sub le_rfl hcw) ?_
    rw [← cPrimeCoupling_eq]; exact sub_le_cPrimeConj (cConj f) w x₀
  exact (hx₀_gt.trans_le hle).not_ge hγ_gt.le

/-- Equivalence form of the evenly convex Fenchel–Moreau theorem on `E`: when `f` never takes `⊥`,
`f` is evenly convex if and only if `cPrimeConj (cConj f) = f`. -/
theorem isEvenlyConvexFun_iff_eq_cPrimeConj_cConj {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsEvenlyConvexFun f ↔ cPrimeConj (cConj f) = f :=
  ⟨fun hf ↦ hf.cPrimeConj_cConj_eq hbot, fun h ↦ h ▸ isEvenlyConvexFun_cPrimeConj (cConj f)⟩

/-- **Evenly convex Fenchel–Moreau theorem (functions on `W`)**: every `e'`-convex function
satisfies `cConj (cPrimeConj g) = g` unconditionally. -/
theorem IsEPrimeConvexFun.cConj_cPrimeConj_eq
    {g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal} (hg : IsEPrimeConvexFun g) :
    cConj (cPrimeConj g) = g := by
  obtain ⟨D, hD⟩ := hg
  refine le_antisymm (cConj_cPrimeConj_le g) fun w ↦ ?_
  rw [hD w]
  refine iSup₂_le fun p hp ↦ ?_
  have hgp : cPrimeConj g p.1 ≤ (p.2 : EReal) := cPrimeConj_le fun w' ↦ by
    rw [cPrimeCoupling_eq, cCoupling_sub_le_comm, hD w']
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  exact (EReal.sub_le_sub le_rfl hgp).trans (sub_le_cConj (cPrimeConj g) p.1 w)

/-- Unconditional equivalence form of Fenchel–Moreau for `e'`-convex functions: `g` is `e'`-convex
if and only if `cConj (cPrimeConj g) = g`. -/
theorem isEPrimeConvexFun_iff_eq_cConj_cPrimeConj
    {g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal} :
    IsEPrimeConvexFun g ↔ cConj (cPrimeConj g) = g :=
  ⟨fun hg ↦ hg.cConj_cPrimeConj_eq, fun h ↦ h ▸ isEPrimeConvexFun_cConj (cPrimeConj g)⟩

/-- Whenever `f : E → EReal` admits a proper evenly convex minorant, its evenly convex hull
coincides with the biconjugate `cPrimeConj (cConj f)`. -/
theorem evenlyConvexFunHull_eq_cPrimeConj_cConj {f : E → EReal}
    (hminor : ∃ k, IsProper k ∧ IsEvenlyConvexFun k ∧ k ≤ f) :
    evenlyConvexFunHull f = cPrimeConj (cConj f) := by
  obtain ⟨k, hk_prop, hk_ec, hkf⟩ := hminor
  have heconv_bot : ∀ x, evenlyConvexFunHull f x ≠ ⊥ := fun x ↦
    ne_bot_of_le_ne_bot (hk_prop.ne_bot x) (le_evenlyConvexFunHull hk_ec hkf x)
  refine le_antisymm ?_ (le_evenlyConvexFunHull (isEvenlyConvexFun_cPrimeConj (cConj f))
    (cPrimeConj_cConj_le f))
  rw [← (isEvenlyConvexFun_evenlyConvexFunHull f).cPrimeConj_cConj_eq heconv_bot]
  exact cPrimeConj_cConj_mono (evenlyConvexFunHull_le f)

/-- Unconditionally, the `e'`-convex hull of `g` coincides with `cConj (cPrimeConj g)`. -/
theorem ePrimeConvexFunHull_eq_cConj_cPrimeConj
    (g : (StrongDual ℝ E × StrongDual ℝ E × ℝ) → EReal) :
    ePrimeConvexFunHull g = cConj (cPrimeConj g) := by
  refine le_antisymm ?_ (le_ePrimeConvexFunHull (isEPrimeConvexFun_cConj (cPrimeConj g))
    (cConj_cPrimeConj_le g))
  rw [← (isEPrimeConvexFun_ePrimeConvexFunHull g).cConj_cPrimeConj_eq]
  exact cConj_cPrimeConj_mono (ePrimeConvexFunHull_le g)

/-- Whenever `f` admits a proper evenly convex minorant, `cConj (evenlyConvexFunHull f) =
cConj f`. -/
theorem cConj_evenlyConvexFunHull {f : E → EReal}
    (hminor : ∃ k, IsProper k ∧ IsEvenlyConvexFun k ∧ k ≤ f) :
    cConj (evenlyConvexFunHull f) = cConj f := by
  rw [evenlyConvexFunHull_eq_cPrimeConj_cConj hminor, cConj_cPrimeConj_cConj]

end FenchelMoreau

/-! ### The $c$-subdifferential -/

section CSubdifferential

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- The generalized *`c`-subdifferential* `∂_c f(x₀)` of `f : E → EReal` at `x₀ : E`: the set of
`w : StrongDual ℝ E × StrongDual ℝ E × ℝ` such that `f x₀` and `cCoupling x₀ w` are finite real
numbers and `f x₀ + cCoupling x w - cCoupling x₀ w ≤ f x` for all `x : E`. -/
def cSubdiff (f : E → EReal) (x₀ : E) : Set (StrongDual ℝ E × StrongDual ℝ E × ℝ) :=
  {w | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ cCoupling x₀ w ≠ ⊤ ∧
    ∀ x, f x₀ + cCoupling x w - cCoupling x₀ w ≤ f x}

/-- The defining set formula of `PaperLib.EvenlyConvex.cSubdiff`. -/
theorem cSubdiff_def (f : E → EReal) (x₀ : E) :
    cSubdiff f x₀ = {w | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ cCoupling x₀ w ≠ ⊤ ∧
      ∀ x, f x₀ + cCoupling x w - cCoupling x₀ w ≤ f x} := by exact rfl

/-- Membership characterization of `PaperLib.EvenlyConvex.cSubdiff`. -/
@[grind =]
theorem mem_cSubdiff_iff {f : E → EReal} {x₀ : E} {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} :
    w ∈ cSubdiff f x₀ ↔ f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ cCoupling x₀ w ≠ ⊤ ∧
      ∀ x, f x₀ + cCoupling x w - cCoupling x₀ w ≤ f x := Iff.rfl

/-- **Fenchel–Young equality characterization of `cSubdiff`**: `w ∈ cSubdiff f x₀` iff `f x₀` and
`cCoupling x₀ w` are finite and `f x₀ + cConj f w = cCoupling x₀ w`. -/
theorem mem_cSubdiff_iff_add_cConj_eq {f : E → EReal} {x₀ : E}
    {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} :
    w ∈ cSubdiff f x₀ ↔ f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ cCoupling x₀ w ≠ ⊤ ∧
      f x₀ + cConj f w = cCoupling x₀ w := by
  rw [mem_cSubdiff_iff]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ and_congr_right fun hctop ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x₀ = r := ⟨(f x₀).toReal, (EReal.coe_toReal htop hbot).symm⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, cCoupling x₀ w = a :=
    ⟨(cCoupling x₀ w).toReal, (EReal.coe_toReal hctop (cCoupling_ne_bot x₀ w)).symm⟩
  have hpt : ∀ x, f x₀ + cCoupling x w - cCoupling x₀ w ≤ f x ↔
      cCoupling x w - f x ≤ ((a - r : ℝ) : EReal) := by
    intro x
    rw [hr, ha]
    by_cases hc : w.2.1 x < w.2.2
    · rw [cCoupling_of_lt hc]
      induction f x with
      | bot => simp [← EReal.coe_add, ← EReal.coe_sub]
      | coe s =>
        simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      | top => simp
    · rw [cCoupling_of_le (not_lt.1 hc)]
      induction f x with
      | bot => simp [-EReal.coe_sub, EReal.coe_ne_top]
      | coe s => simp [-EReal.coe_sub, EReal.coe_ne_top]
      | top => simp
  constructor
  · intro h
    have hc_le : cConj f w ≤ ((a - r : ℝ) : EReal) := cConj_le fun x ↦ (hpt x).1 (h x)
    have hfy : ((a - r : ℝ) : EReal) ≤ cConj f w := by
      have h0 := sub_le_cConj f x₀ w
      rwa [hr, ha, ← EReal.coe_sub] at h0
    have hceq : cConj f w = ((a - r : ℝ) : EReal) := le_antisymm hc_le hfy
    rw [hr, ha, hceq, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  · intro heq x
    refine (hpt x).2 ((sub_le_cConj f x w).trans_eq ?_)
    rw [hr, ha] at heq
    rw [EReal.coe_sub, ← heq, EReal.add_sub_cancel_left]

/-- If `cSubdiff f x₀` is nonempty, then `f` admits a proper evenly convex minorant. -/
theorem exists_proper_isEvenlyConvexFun_le_of_mem_cSubdiff {f : E → EReal} {x₀ : E}
    {w : StrongDual ℝ E × StrongDual ℝ E × ℝ} (hw : w ∈ cSubdiff f x₀) :
    ∃ k, IsProper k ∧ IsEvenlyConvexFun k ∧ k ≤ f := by
  obtain ⟨hbot, htop, hctop, hsub_all⟩ := mem_cSubdiff_iff.1 hw
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x₀ = r := ⟨(f x₀).toReal, (EReal.coe_toReal htop hbot).symm⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, cCoupling x₀ w = a :=
    ⟨(cCoupling x₀ w).toReal, (EReal.coe_toReal hctop (cCoupling_ne_bot x₀ w)).symm⟩
  refine ⟨fun x ↦ cCoupling x w - ((a - r : ℝ) : EReal), ?_,
    isEvenlyConvexFun_cElementary w (a - r), fun x ↦ ?_⟩
  · refine isProper_iff.2 ⟨fun x ↦ ?_, x₀, ?_⟩
    · rw [sub_eq_add_neg, ne_eq, EReal.add_eq_bot_iff]
      rintro (h | h)
      · exact cCoupling_ne_bot x w h
      · exact EReal.coe_ne_top _ (EReal.neg_eq_bot_iff.1 h)
    · rw [ha, ← EReal.coe_sub]; exact EReal.coe_ne_top _
  · refine le_trans ?_ (hsub_all x)
    dsimp only
    rw [hr, ha]
    by_cases hc : w.2.1 x < w.2.2
    · rw [cCoupling_of_lt hc, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith
    · rw [cCoupling_of_le (not_lt.1 hc), EReal.top_sub_coe, EReal.coe_add_top, EReal.top_sub_coe]

/-- At any point where `cSubdiff f x₀` is nonempty, `f x₀` coincides with the biconjugate
`cPrimeConj (cConj f) x₀`. -/
theorem eq_cPrimeConj_cConj_of_nonempty_cSubdiff {f : E → EReal} {x₀ : E}
    (hne : (cSubdiff f x₀).Nonempty) : f x₀ = cPrimeConj (cConj f) x₀ := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hbot, htop, hctop, heq⟩ := mem_cSubdiff_iff_add_cConj_eq.1 hw
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x₀ = r := ⟨(f x₀).toReal, (EReal.coe_toReal htop hbot).symm⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, cCoupling x₀ w = a :=
    ⟨(cCoupling x₀ w).toReal, (EReal.coe_toReal hctop (cCoupling_ne_bot x₀ w)).symm⟩
  have hcw : cConj f w = ((a - r : ℝ) : EReal) := by
    rw [hr, ha] at heq
    rw [EReal.coe_sub, ← heq, EReal.add_sub_cancel_left]
  refine le_antisymm ?_ (cPrimeConj_cConj_le f x₀)
  have h := sub_le_cPrimeConj (cConj f) w x₀
  rwa [cPrimeCoupling_eq, ha, hcw, ← EReal.coe_sub, show a - (a - r) = r by ring, ← hr] at h

/-- At any point where `cSubdiff f x₀` is nonempty, `f x₀` coincides with
`evenlyConvexFunHull f x₀`. -/
theorem eq_evenlyConvexFunHull_of_nonempty_cSubdiff {f : E → EReal} {x₀ : E}
    (hne : (cSubdiff f x₀).Nonempty) : f x₀ = evenlyConvexFunHull f x₀ := by
  obtain ⟨w, hw⟩ := hne
  rw [evenlyConvexFunHull_eq_cPrimeConj_cConj
    (exists_proper_isEvenlyConvexFun_le_of_mem_cSubdiff hw)]
  exact eq_cPrimeConj_cConj_of_nonempty_cSubdiff ⟨w, hw⟩

end CSubdifferential

/-! ### Concrete real witness distinguishing `(0, ∞)` and `[0, ∞)` indicators -/

section ConcreteWitness

private lemma strongDual_real_apply (φ : StrongDual ℝ ℝ) (x : ℝ) : φ x = x * φ 1 := by
  have hx : x = x • (1 : ℝ) := by simp
  conv_lhs => rw [hx, map_smul, smul_eq_mul]

private lemma Ioi_subset_halfSpace_iff (b α : ℝ) :
    (Set.Ioi (0 : ℝ) ⊆ {x : ℝ | b * x < α}) ↔ (b < 0 ∧ 0 ≤ α) ∨ (b = 0 ∧ 0 < α) := by
  constructor
  · intro hsub
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · left
      refine ⟨hb, ?_⟩
      by_contra hα
      rw [not_le] at hα
      have hx : α / (2 * b) ∈ Set.Ioi (0 : ℝ) := div_pos_of_neg_of_neg hα (by linarith)
      have hlt := hsub hx
      rw [mem_ofPred_eq] at hlt
      have hmul : b * (α / (2 * b)) = α / 2 := by have hb_ne : b ≠ 0 := hb.ne; field_simp
      linarith
    · right
      exact ⟨rfl, by simpa using hsub (one_pos : (1 : ℝ) ∈ Set.Ioi 0)⟩
    · exfalso
      let x : ℝ := max 1 ((α + 1) / b)
      have hlt := hsub (lt_of_lt_of_le one_pos (le_max_left _ _) : x ∈ Set.Ioi 0)
      rw [mem_ofPred_eq] at hlt
      have hmul : α + 1 ≤ b * x := by
        have := mul_le_mul_of_nonneg_left (le_max_right 1 ((α + 1) / b)) hb.le
        rwa [mul_div_cancel₀ _ hb.ne'] at this
      linarith
  · rintro (⟨hb, hα⟩ | ⟨rfl, hα⟩) x hx
    · rw [mem_ofPred_eq]; exact (mul_neg_of_neg_of_pos hb hx).trans_le hα
    · simpa using hα

private lemma Ici_subset_halfSpace_iff (b α : ℝ) :
    (Set.Ici (0 : ℝ) ⊆ {x : ℝ | b * x < α}) ↔ b ≤ 0 ∧ 0 < α := by
  constructor
  · intro hsub
    have hα : 0 < α := by simpa using hsub (le_refl (0 : ℝ))
    refine ⟨?_, hα⟩
    by_contra hb
    rw [not_le] at hb
    have hlt := hsub ((div_pos hα hb).le : α / b ∈ Set.Ici 0)
    rw [mem_ofPred_eq, mul_div_cancel₀ α hb.ne'] at hlt
    linarith
  · rintro ⟨hb, hα⟩ x hx
    rw [mem_ofPred_eq]; exact (mul_nonpos_of_nonpos_of_nonneg hb hx).trans_lt hα

/-- Explicit classical Fenchel conjugate of `erealIndicator (Set.Ioi (0 : ℝ))` on `ℝ`. -/
theorem fenchelConjugate_erealIndicator_Ioi (xStar : StrongDual ℝ ℝ) :
    fenchelConjugate strongDualPairing (erealIndicator (Set.Ioi (0 : ℝ))) xStar =
      @ite EReal (xStar 1 ≤ 0) (Classical.propDecidable _) 0 ⊤ := by
  by_cases ha : xStar 1 ≤ 0
  · rw [ite_eq_left ha]
    refine le_antisymm (fenchelConjugate_le strongDualPairing fun x ↦ ?_) ?_
    · by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · rw [erealIndicator_of_mem hx, sub_zero, strongDualPairing_apply, strongDual_real_apply,
          EReal.coe_nonpos]
        exact mul_nonpos_of_nonneg_of_nonpos hx.le ha
      · rw [erealIndicator_of_notMem hx, EReal.sub_top]; exact bot_le
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨γ, hf_lt, hγ⟩ := exists_coe_between_of_lt hlt
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hγ
      rcases eq_or_lt_of_le ha with ha0 | ha_neg
      · have hle := sub_le_fenchelConjugate strongDualPairing
          (erealIndicator (Set.Ioi (0 : ℝ))) 1 xStar
        rw [erealIndicator_of_mem (one_pos : (1 : ℝ) ∈ Set.Ioi 0), sub_zero,
          strongDualPairing_apply, strongDual_real_apply, ha0, mul_zero, EReal.coe_zero] at hle
        exact (hlt.trans_le hle).false
      · let x : ℝ := γ / (2 * xStar 1)
        have hx : x ∈ Set.Ioi (0 : ℝ) := div_pos_of_neg_of_neg hγ (by linarith)
        have hle := sub_le_fenchelConjugate strongDualPairing
          (erealIndicator (Set.Ioi (0 : ℝ))) x xStar
        rw [erealIndicator_of_mem hx, sub_zero, strongDualPairing_apply, strongDual_real_apply]
          at hle
        have hmul : x * xStar 1 = γ / 2 := by
          have hne : xStar 1 ≠ 0 := ha_neg.ne; simp only [x]; field_simp
        rw [hmul] at hle
        have hcontr := EReal.coe_le_coe_iff.1 (hle.trans hf_lt.le)
        linarith
  · rw [ite_eq_right ha]; rw [not_le] at ha
    refine eq_top_of_forall_coe_le fun M ↦ ?_
    let x : ℝ := (max M 0 + 1) / xStar 1
    have hle := sub_le_fenchelConjugate strongDualPairing
      (erealIndicator (Set.Ioi (0 : ℝ))) x xStar
    rw [erealIndicator_of_mem (div_pos (by positivity) ha : x ∈ Set.Ioi 0), sub_zero,
      strongDualPairing_apply, strongDual_real_apply, div_mul_cancel₀ _ ha.ne'] at hle
    exact (EReal.coe_le_coe_iff.2 (by linarith [le_max_left M 0])).trans hle

/-- Explicit classical Fenchel conjugate of `erealIndicator (Set.Ici (0 : ℝ))` on `ℝ`. -/
theorem fenchelConjugate_erealIndicator_Ici (xStar : StrongDual ℝ ℝ) :
    fenchelConjugate strongDualPairing (erealIndicator (Set.Ici (0 : ℝ))) xStar =
      @ite EReal (xStar 1 ≤ 0) (Classical.propDecidable _) 0 ⊤ := by
  by_cases ha : xStar 1 ≤ 0
  · rw [ite_eq_left ha]
    refine le_antisymm (fenchelConjugate_le strongDualPairing fun x ↦ ?_) ?_
    · by_cases hx : x ∈ Set.Ici (0 : ℝ)
      · rw [erealIndicator_of_mem hx, sub_zero, strongDualPairing_apply, strongDual_real_apply,
          EReal.coe_nonpos]
        exact mul_nonpos_of_nonneg_of_nonpos hx ha
      · rw [erealIndicator_of_notMem hx, EReal.sub_top]; exact bot_le
    · have hle := sub_le_fenchelConjugate strongDualPairing
        (erealIndicator (Set.Ici (0 : ℝ))) 0 xStar
      rwa [erealIndicator_of_mem (le_refl (0 : ℝ)), sub_zero, strongDualPairing_apply, map_zero,
        EReal.coe_zero] at hle
  · rw [ite_eq_right ha]; rw [not_le] at ha
    refine eq_top_of_forall_coe_le fun M ↦ ?_
    let x : ℝ := (max M 0 + 1) / xStar 1
    have hle := sub_le_fenchelConjugate strongDualPairing
      (erealIndicator (Set.Ici (0 : ℝ))) x xStar
    rw [erealIndicator_of_mem ((div_pos (by positivity) ha).le : x ∈ Set.Ici 0), sub_zero,
      strongDualPairing_apply, strongDual_real_apply, div_mul_cancel₀ _ ha.ne'] at hle
    exact (EReal.coe_le_coe_iff.2 (by linarith [le_max_left M 0])).trans hle

/-- Classical Fenchel conjugation fails to separate `erealIndicator (Set.Ioi 0)` from
`erealIndicator (Set.Ici 0)` on `ℝ`. -/
theorem fenchelConjugate_erealIndicator_Ioi_eq_Ici :
    fenchelConjugate strongDualPairing (erealIndicator (Set.Ioi (0 : ℝ))) =
      fenchelConjugate strongDualPairing (erealIndicator (Set.Ici (0 : ℝ))) := by
  ext xStar; rw [fenchelConjugate_erealIndicator_Ioi, fenchelConjugate_erealIndicator_Ici]

/-- Explicit closed-form `c`-conjugate of `erealIndicator (Set.Ioi (0 : ℝ))`. -/
theorem cConj_erealIndicator_Ioi (w : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ) :
    cConj (erealIndicator (Set.Ioi (0 : ℝ))) w =
      @ite EReal (w.1 1 ≤ 0 ∧ ((w.2.1 1 < 0 ∧ 0 ≤ w.2.2) ∨ (w.2.1 1 = 0 ∧ 0 < w.2.2)))
        (Classical.propDecidable _) 0 ⊤ := by
  rcases w with ⟨xStar, yStar, α⟩
  have hdom : {x : ℝ | erealIndicator (Set.Ioi (0 : ℝ)) x ≠ ⊤} = Set.Ioi (0 : ℝ) := by ext x; simp
  have hhalf : {x : ℝ | yStar x < α} = {x : ℝ | yStar 1 * x < α} := by
    ext x; rw [mem_ofPred_eq, mem_ofPred_eq, strongDual_real_apply, mul_comm]
  rw [cConj_eq_ite_fenchelConjugate, hdom, hhalf, Ioi_subset_halfSpace_iff,
    fenchelConjugate_erealIndicator_Ioi]
  by_cases h1 : xStar 1 ≤ 0 <;>
    by_cases h2 : (yStar 1 < 0 ∧ 0 ≤ α) ∨ (yStar 1 = 0 ∧ 0 < α) <;>
    simp [h1, h2]

/-- Explicit closed-form `c`-conjugate of `erealIndicator (Set.Ici (0 : ℝ))`. -/
theorem cConj_erealIndicator_Ici (w : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ) :
    cConj (erealIndicator (Set.Ici (0 : ℝ))) w =
      @ite EReal (w.1 1 ≤ 0 ∧ w.2.1 1 ≤ 0 ∧ 0 < w.2.2) (Classical.propDecidable _) 0 ⊤ := by
  rcases w with ⟨xStar, yStar, α⟩
  have hdom : {x : ℝ | erealIndicator (Set.Ici (0 : ℝ)) x ≠ ⊤} = Set.Ici (0 : ℝ) := by ext x; simp
  have hhalf : {x : ℝ | yStar x < α} = {x : ℝ | yStar 1 * x < α} := by
    ext x; rw [mem_ofPred_eq, mem_ofPred_eq, strongDual_real_apply, mul_comm]
  rw [cConj_eq_ite_fenchelConjugate, hdom, hhalf, Ici_subset_halfSpace_iff,
    fenchelConjugate_erealIndicator_Ici]
  by_cases h1 : xStar 1 ≤ 0 <;> by_cases h2 : yStar 1 ≤ 0 ∧ 0 < α <;> simp [h1, h2]

/-- On the boundary dual point `w₀ = (0, -id, 0)`, `cConj (erealIndicator (Set.Ioi 0)) w₀ = 0`
whereas `cConj (erealIndicator (Set.Ici 0)) w₀ = ⊤`, distinguishing the open and closed half-line
indicators via `c`-conjugation and recovering both by `c`-biconjugation. -/
theorem cConj_erealIndicator_Ioi_ne_Ici :
    let w₀ : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ := (0, -ContinuousLinearMap.id ℝ ℝ, 0)
    cConj (erealIndicator (Set.Ioi (0 : ℝ))) w₀ = 0 ∧
      cConj (erealIndicator (Set.Ici (0 : ℝ))) w₀ = ⊤ ∧
      cConj (erealIndicator (Set.Ioi (0 : ℝ))) ≠ cConj (erealIndicator (Set.Ici (0 : ℝ))) ∧
      cPrimeConj (cConj (erealIndicator (Set.Ioi (0 : ℝ)))) = erealIndicator (Set.Ioi (0 : ℝ)) ∧
      cPrimeConj (cConj (erealIndicator (Set.Ici (0 : ℝ)))) = erealIndicator (Set.Ici (0 : ℝ)) := by
  intro w₀
  have hIoi : cConj (erealIndicator (Set.Ioi (0 : ℝ))) w₀ = 0 := by
    rw [cConj_erealIndicator_Ioi]
    exact ite_eq_left ⟨le_rfl, Or.inl ⟨by norm_num [w₀], le_rfl⟩⟩
  have hIci : cConj (erealIndicator (Set.Ici (0 : ℝ))) w₀ = ⊤ := by
    rw [cConj_erealIndicator_Ici]
    exact ite_eq_right (by simp [w₀])
  have hne : cConj (erealIndicator (Set.Ioi (0 : ℝ))) ≠
      cConj (erealIndicator (Set.Ici (0 : ℝ))) := by
    intro h; have h0 := congrFun h w₀; rw [hIoi, hIci] at h0; exact EReal.zero_ne_top h0
  have hec₁ : IsEvenlyConvexFun (erealIndicator (Set.Ioi (0 : ℝ))) :=
    isEvenlyConvexFun_erealIndicator_iff.2
      (isEvenlyConvex_of_isOpen (convex_Ioi (0 : ℝ)) isOpen_Ioi)
  have hec₂ : IsEvenlyConvexFun (erealIndicator (Set.Ici (0 : ℝ))) :=
    isEvenlyConvexFun_erealIndicator_iff.2 (isEvenlyConvex_setOf_ge (ContinuousLinearMap.id ℝ ℝ) 0)
  exact ⟨hIoi, hIci, hne,
    hec₁.cPrimeConj_cConj_eq (erealIndicator_ne_bot _),
    hec₂.cPrimeConj_cConj_eq (erealIndicator_ne_bot _)⟩

-- At `x₀ = 1`, the boundary dual vector `w₀ = (0, -id, 0)` lies in
-- `cSubdiff (erealIndicator (Set.Ioi 0)) 1` but not in `cSubdiff (erealIndicator (Set.Ici 0)) 1`,
-- whereas `(0, 0, 1)` lies in `cSubdiff (erealIndicator (Set.Ici 0)) 0`.
example :
    let w₀ : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ := (0, -ContinuousLinearMap.id ℝ ℝ, 0)
    w₀ ∈ cSubdiff (erealIndicator (Set.Ioi (0 : ℝ))) 1 ∧
      w₀ ∉ cSubdiff (erealIndicator (Set.Ici (0 : ℝ))) 1 ∧
      ((0 : StrongDual ℝ ℝ), (0 : StrongDual ℝ ℝ), (1 : ℝ)) ∈
        cSubdiff (erealIndicator (Set.Ici (0 : ℝ))) 0 := by
  intro w₀
  have h1_mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := one_pos
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_refl 0
  have hw₀_lt : w₀.2.1 1 < w₀.2.2 := by norm_num [w₀]
  have hw₀_val : cCoupling (1 : ℝ) w₀ = 0 := by
    rw [cCoupling_of_lt hw₀_lt]
    simp [w₀]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_cSubdiff_iff_add_cConj_eq]
    refine ⟨erealIndicator_ne_bot _ 1, ?_, ?_, ?_⟩
    · simp
    · rw [hw₀_val]; exact EReal.coe_ne_top _
    · rw [erealIndicator_of_mem h1_mem, hw₀_val, cConj_erealIndicator_Ioi,
        ite_eq_left ⟨le_rfl, Or.inl ⟨by norm_num [w₀], le_rfl⟩⟩, add_zero]
  · intro hmem
    obtain ⟨_, _, _, heq⟩ := mem_cSubdiff_iff_add_cConj_eq.1 hmem
    rw [erealIndicator_of_mem (zero_le_one : (1 : ℝ) ∈ Set.Ici 0), zero_add,
      cConj_erealIndicator_Ici, ite_eq_right (by simp [w₀]), hw₀_val] at heq
    exact EReal.top_ne_zero heq
  · rw [mem_cSubdiff_iff_add_cConj_eq]
    refine ⟨erealIndicator_ne_bot _ 0, ?_, ?_, ?_⟩
    · simp
    · rw [cCoupling_zero_dual 0 one_pos]; exact EReal.coe_ne_top _
    · rw [erealIndicator_of_mem h0_mem, cCoupling_zero_dual 0 one_pos,
        cConj_erealIndicator_Ici, ite_eq_left ⟨le_rfl, le_rfl, one_pos⟩, add_zero]

end ConcreteWitness

end PaperLib.EvenlyConvex

end

end
