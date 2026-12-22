/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Convex.SchurConvex
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Convex.SchurConvex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Schur–Ostrowski Characterization and Box-Constrained Simplex Extrema

Building on `PaperLib.Analysis.Convex.SchurConcave` (`TauCeti.IsSymmetricSet`,
`TauCeti.IsPermInvariantOn`, `TauCeti.IsSchurConvexOn`, `TauCeti.IsSchurConcaveOn`),
`PaperLib.Analysis.Convex.SchurConvex`, and `PaperLib.Analysis.Convex.SchurConvex.Basic`, this
module migrates the coordinate-derivative Schur–Ostrowski criteria on product domains `J^n` onto
`TauCeti.*` while preserving thin `Majorization.*` compatibility aliases, and develops
box-constrained simplex extrema on `Fin n → ℝ`:

1. **Differential Schur–Ostrowski criteria on product domains `J^n` (`TauCeti.*`)**:
   `TauCeti.isSchurConvexOn_pi_iff`, `TauCeti.isSchurConcaveOn_pi_iff` (and `C^1` variants) for
   differentiable functions on open convex product domains `J^n`, and sufficient conditions on
   arbitrary convex product domains `J^n`, factored onto `TauCeti.isSchurConvexOn_iff_deriv_update`
   and `TauCeti.isSchurConcaveOn_iff_deriv_update`.
2. **Box-constrained simplex extremal majorization**: `Majorization.boxSimplexSet`,
   `Majorization.boxSimplexCenter`, `Majorization.boxSimplexExtreme`, and extremal bounds for all
   Schur-convex and Schur-concave functions on the box-constrained simplex.
3. **Compatibility aliases (`Majorization.*`) and witnesses**: thin aliases delegating to
   `TauCeti.*`, `Majorization.coordDeriv`, `Majorization.isSchurConcaveOn_mul_fin2`, and
   `Majorization.exists_symmetric_smooth_neither_schurConvex_nor_schurConcave`.

## Main declarations

* `TauCeti.isSchurConvexOn_pi_iff`, `TauCeti.isSchurConcaveOn_pi_iff`,
  `TauCeti.isSchurConvexOn_pi_iff_of_contDiffOn`,
  `TauCeti.isSchurConcaveOn_pi_iff_of_contDiffOn`,
  `TauCeti.isSchurConvexOn_pi_of_coordDeriv`, `TauCeti.isSchurConcaveOn_pi_of_coordDeriv`,
  `TauCeti.isSchurConvexOn_pi_of_continuousOn_differentiableOn_interior`,
  `TauCeti.isSchurConcaveOn_pi_of_continuousOn_differentiableOn_interior`
* `Majorization.IsSymmetricOn`, `Majorization.IsSchurConcaveOn`, `Majorization.coordDeriv`
  (compatibility aliases and `Majorization.*` wrappers)
* `Majorization.boxSimplexSet`, `Majorization.boxSimplexCenter`,
  `Majorization.boxSimplexUpperCount`, `Majorization.boxSimplexMidVal`,
  `Majorization.boxSimplexExtreme`, `Majorization.majorizedBy_boxSimplexCenter`,
  `Majorization.majorizedBy_boxSimplexExtreme`
* `Majorization.isSchurConcaveOn_mul_fin2`,
  `Majorization.exists_symmetric_smooth_neither_schurConvex_nor_schurConcave`

## References

* Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira, *Stochastic Ordering of Dependent
  Systems under Transformation Models and Archimedean Copulas*, arXiv:2604.26026 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Function Filter Topology

namespace Majorization

/-! ### 1. Compatibility aliases for symmetry, Schur-convexity, and Schur-concavity -/

section BasicDefinitions

variable {n : ℕ} {s t : Set (Fin n → ℝ)} {h h₁ h₂ : (Fin n → ℝ) → ℝ}

/-- Compatibility alias for `TauCeti.IsPermInvariantOn`. -/
abbrev IsSymmetricOn (s : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsPermInvariantOn s h

theorem isSymmetricOn_def :
    IsSymmetricOn s h ↔ ∀ ⦃x : Fin n → ℝ⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), h (x ∘ σ) = h x :=
  TauCeti.isPermInvariantOn_def

@[grind =]
theorem isSymmetricOn_iff :
    IsSymmetricOn s h ↔ ∀ ⦃x : Fin n → ℝ⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), h (x ∘ σ) = h x :=
  isSymmetricOn_def

/-- Compatibility alias for `TauCeti.IsSchurConcaveOn`. -/
abbrev IsSchurConcaveOn (s : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsSchurConcaveOn s h

theorem isSchurConcaveOn_def :
    IsSchurConcaveOn s h ↔
      ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → TauCeti.MajorizedBy x y → h y ≤ h x := by
  change TauCeti.IsSchurConcaveOn s h ↔ _
  rw [TauCeti.isSchurConcaveOn_def]
  exact ⟨fun hh _ _ hx hy hxy ↦ hh hx hy hxy, fun hh _ hx _ hy hxy ↦ hh hx hy hxy⟩

@[grind =]
theorem isSchurConcaveOn_iff :
    IsSchurConcaveOn s h ↔
      ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → TauCeti.MajorizedBy x y → h y ≤ h x :=
  isSchurConcaveOn_def

namespace IsSymmetricOn

theorem mono (hh : IsSymmetricOn s h) (hts : t ⊆ s) : IsSymmetricOn t h :=
  TauCeti.IsPermInvariantOn.mono hh hts

theorem add (hh₁ : IsSymmetricOn s h₁) (hh₂ : IsSymmetricOn s h₂) : IsSymmetricOn s (h₁ + h₂) :=
  TauCeti.IsPermInvariantOn.add hh₁ hh₂

theorem neg (hh : IsSymmetricOn s h) : IsSymmetricOn s (-h) :=
  TauCeti.IsPermInvariantOn.neg hh

theorem sub (hh₁ : IsSymmetricOn s h₁) (hh₂ : IsSymmetricOn s h₂) : IsSymmetricOn s (h₁ - h₂) :=
  TauCeti.IsPermInvariantOn.sub hh₁ hh₂

theorem const_smul (hh : IsSymmetricOn s h) (c : ℝ) : IsSymmetricOn s (c • h) :=
  TauCeti.IsPermInvariantOn.const_smul hh c

theorem comp (hh : IsSymmetricOn s h) (g : ℝ → ℝ) : IsSymmetricOn s (g ∘ h) :=
  TauCeti.IsPermInvariantOn.comp hh g

theorem const (c : ℝ) : IsSymmetricOn s (fun _ ↦ c) :=
  TauCeti.isPermInvariantOn_const s c

end IsSymmetricOn

/-- `h` is Schur-concave on `s` if and only if `-h` is Schur-convex on `s`. -/
theorem isSchurConcaveOn_iff_neg : IsSchurConcaveOn s h ↔ IsSchurConvexOn s (-h) :=
  TauCeti.isSchurConcaveOn_iff_neg_isSchurConvexOn

/-- `h` is Schur-convex on `s` if and only if `-h` is Schur-concave on `s`. -/
theorem isSchurConvexOn_iff_neg : IsSchurConvexOn s h ↔ IsSchurConcaveOn s (-h) :=
  TauCeti.isSchurConvexOn_iff_neg_isSchurConcaveOn

namespace IsSchurConvexOn

theorem mono (hh : IsSchurConvexOn s h) (hts : t ⊆ s) : IsSchurConvexOn t h :=
  TauCeti.IsSchurConvexOn.mono hh hts

theorem neg (hh : IsSchurConvexOn s h) : IsSchurConcaveOn s (-h) :=
  TauCeti.IsSchurConvexOn.neg hh

theorem add (hh₁ : IsSchurConvexOn s h₁) (hh₂ : IsSchurConvexOn s h₂) :
    IsSchurConvexOn s (h₁ + h₂) :=
  TauCeti.IsSchurConvexOn.add hh₁ hh₂

theorem const_smul (hh : IsSchurConvexOn s h) {c : ℝ} (hc : 0 ≤ c) :
    IsSchurConvexOn s (c • h) :=
  TauCeti.IsSchurConvexOn.smul hh hc

theorem const (c : ℝ) : IsSchurConvexOn s (fun _ ↦ c) :=
  TauCeti.isSchurConvexOn_const s c

/-- Every Schur-convex function on a permutation-invariant set is symmetric on that set. -/
theorem isSymmetricOn (hh : IsSchurConvexOn s h)
    (hperm : ∀ ⦃x : Fin n → ℝ⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ s) :
    IsSymmetricOn s h :=
  TauCeti.IsSchurConvexOn.isPermInvariantOn hh (TauCeti.isSymmetricSet_iff.mpr hperm)

/-- Postcomposing a Schur-convex function with a nondecreasing function preserves
Schur-convexity. -/
theorem comp_monotoneOn {u : Set ℝ} {g : ℝ → ℝ} (hh : IsSchurConvexOn s h)
    (hg : MonotoneOn g u) (hmap : Set.MapsTo h s u) : IsSchurConvexOn s (g ∘ h) :=
  TauCeti.IsSchurConvexOn.comp_monotoneOn hh hg hmap

/-- Postcomposing a Schur-convex function with a nonincreasing function yields a Schur-concave
function. -/
theorem comp_antitoneOn {u : Set ℝ} {g : ℝ → ℝ} (hh : IsSchurConvexOn s h)
    (hg : AntitoneOn g u) (hmap : Set.MapsTo h s u) : IsSchurConcaveOn s (g ∘ h) :=
  TauCeti.IsSchurConvexOn.comp_antitoneOn hh hg hmap

end IsSchurConvexOn

namespace IsSchurConcaveOn

theorem mono (hh : IsSchurConcaveOn s h) (hts : t ⊆ s) : IsSchurConcaveOn t h :=
  TauCeti.IsSchurConcaveOn.mono hh hts

theorem neg (hh : IsSchurConcaveOn s h) : IsSchurConvexOn s (-h) :=
  TauCeti.IsSchurConcaveOn.neg hh

theorem add (hh₁ : IsSchurConcaveOn s h₁) (hh₂ : IsSchurConcaveOn s h₂) :
    IsSchurConcaveOn s (h₁ + h₂) :=
  TauCeti.IsSchurConcaveOn.add hh₁ hh₂

theorem const_smul (hh : IsSchurConcaveOn s h) {c : ℝ} (hc : 0 ≤ c) :
    IsSchurConcaveOn s (c • h) :=
  TauCeti.IsSchurConcaveOn.smul hh hc

theorem const (c : ℝ) : IsSchurConcaveOn s (fun _ ↦ c) :=
  TauCeti.isSchurConcaveOn_const s c

/-- Every Schur-concave function on a permutation-invariant set is symmetric on that set. -/
theorem isSymmetricOn (hh : IsSchurConcaveOn s h)
    (hperm : ∀ ⦃x : Fin n → ℝ⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ s) :
    IsSymmetricOn s h :=
  TauCeti.IsSchurConcaveOn.isPermInvariantOn hh (TauCeti.isSymmetricSet_iff.mpr hperm)

/-- Postcomposing a Schur-concave function with a nondecreasing function preserves
Schur-concavity. -/
theorem comp_monotoneOn {u : Set ℝ} {g : ℝ → ℝ} (hh : IsSchurConcaveOn s h)
    (hg : MonotoneOn g u) (hmap : Set.MapsTo h s u) : IsSchurConcaveOn s (g ∘ h) :=
  TauCeti.IsSchurConcaveOn.comp_monotoneOn hh hg hmap

/-- Postcomposing a Schur-concave function with a nonincreasing function yields a Schur-convex
function. -/
theorem comp_antitoneOn {u : Set ℝ} {g : ℝ → ℝ} (hh : IsSchurConcaveOn s h)
    (hg : AntitoneOn g u) (hmap : Set.MapsTo h s u) : IsSchurConvexOn s (g ∘ h) :=
  TauCeti.IsSchurConcaveOn.comp_antitoneOn hh hg hmap

end IsSchurConcaveOn

/-- Separable sums of a convex function on `J` are Schur-convex on `J^n` (Karamata's inequality).
-/
theorem isSchurConvexOn_sum_of_convexOn {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) (fun x ↦ ∑ i, f (x i)) := by
  have hpi : (Set.pi Set.univ fun _ : Fin n ↦ J) = {x : Fin n → ℝ | ∀ i, x i ∈ J} := by
    ext x; simp
  rw [show IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) (fun x ↦ ∑ i, f (x i)) =
      TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ i, x i ∈ J} (fun x ↦ ∑ i, f (x i)) by
    rw [hpi]]
  exact hf.isSchurConvexOn_sum

/-- Separable sums of a concave function on `J` are Schur-concave on `J^n`. -/
theorem isSchurConcaveOn_sum_of_concaveOn {J : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ J f) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) (fun x ↦ ∑ i, f (x i)) := by
  have hpi : (Set.pi Set.univ fun _ : Fin n ↦ J) = {x : Fin n → ℝ | ∀ i, x i ∈ J} := by
    ext x; simp
  rw [show IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) (fun x ↦ ∑ i, f (x i)) =
      TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ i, x i ∈ J} (fun x ↦ ∑ i, f (x i)) by
    rw [hpi]]
  exact hf.isSchurConcaveOn_sum

end BasicDefinitions

end Majorization

/-! ### 2. Schur–Ostrowski criteria on convex product domains `J^n` -/

namespace TauCeti

section SchurOstrowski

variable {n : ℕ}

private lemma subsingleton_of_convex_interior_empty {J : Set ℝ} (hJ : Convex ℝ J)
    (hint : interior J = ∅) : J.Subsingleton := by
  intro a ha b hb
  by_contra hab
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hsub : Set.Ioo a b ⊆ J := fun t ht ↦ hJ.ordConnected.out ha hb ⟨ht.1.le, ht.2.le⟩
    have hmid : (a + b) / 2 ∈ interior J :=
      interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
    rw [hint] at hmid
    exact hmid
  · have hsub : Set.Ioo b a ⊆ J := fun t ht ↦ hJ.ordConnected.out hb ha ⟨ht.1.le, ht.2.le⟩
    have hmid : (a + b) / 2 ∈ interior J :=
      interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
    rw [hint] at hmid
    exact hmid

private lemma interior_pi_univ (J : Set ℝ) :
    interior (Set.pi Set.univ fun _ : Fin n ↦ J) = Set.pi Set.univ fun _ : Fin n ↦ interior J :=
  interior_pi_set Set.finite_univ

/-- **Schur–Ostrowski sufficient condition with interior differentiability:** if `J ⊆ ℝ` is convex,
`h` is symmetric and continuous on `J^n`, differentiable on `(interior J)^n`, and satisfies the
Schur–Ostrowski inequality on `(interior J)^n`, then `h` is Schur-convex on `J^n`. -/
theorem isSchurConvexOn_pi_of_continuousOn_differentiableOn_interior {J : Set ℝ} (hJ : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hsym : IsPermInvariantOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hcont : ContinuousOn h (Set.pi Set.univ fun _ : Fin n ↦ J))
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ interior J))
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ interior J),
      0 ≤ (x i - x j) *
        (deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) -
          deriv (fun t : ℝ ↦ h (Function.update x j t)) (x j))) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h := by
  set S : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ J
  rcases Set.eq_empty_or_nonempty (interior J) with hint_empty | ⟨c, hc⟩
  · have hsub := subsingleton_of_convex_interior_empty hJ hint_empty
    refine isSchurConvexOn_def.mpr fun {x} hx {y} hy _ ↦ ?_
    rw [show x = y from funext fun i ↦ hsub (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _))]
  · have hne : (interior S).Nonempty :=
      ⟨fun _ ↦ c, by rw [interior_pi_univ]; exact fun _ _ ↦ hc⟩
    refine (isSchurConvexOn_iff_deriv_update (convex_pi fun _ _ ↦ hJ)
      (isSymmetricSet_pi_univ J) hne hcont (by rwa [interior_pi_univ])).mpr ⟨hsym, ?_⟩
    intro x hx i j hij
    rw [interior_pi_univ] at hx
    exact hso i j hij x hx

/-- **Schur–Ostrowski sufficient condition for Schur-concavity with interior differentiability:**
if `J ⊆ ℝ` is convex, `h` is symmetric and continuous on `J^n`, differentiable on `(interior J)^n`,
and satisfies `(x i - x j) * (∂_i h(x) - ∂_j h(x)) ≤ 0` on `(interior J)^n`, then `h` is
Schur-concave on `J^n`. -/
theorem isSchurConcaveOn_pi_of_continuousOn_differentiableOn_interior {J : Set ℝ} (hJ : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hsym : IsPermInvariantOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hcont : ContinuousOn h (Set.pi Set.univ fun _ : Fin n ↦ J))
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ interior J))
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ interior J),
      (x i - x j) *
        (deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) -
          deriv (fun t : ℝ ↦ h (Function.update x j t)) (x j)) ≤ 0) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h := by
  rw [isSchurConcaveOn_iff_neg_isSchurConvexOn]
  refine isSchurConvexOn_pi_of_continuousOn_differentiableOn_interior hJ hsym.neg hcont.neg
    hdiff.neg ?_
  intro i j hij x hx
  have hneg : ∀ k : Fin n,
      deriv (fun t : ℝ ↦ (-h) (Function.update x k t)) (x k) =
        -deriv (fun t : ℝ ↦ h (Function.update x k t)) (x k) := fun k ↦ deriv.neg
  rw [hneg i, hneg j]
  have := hso i j hij x hx
  linarith

/-- **Sufficient Schur–Ostrowski condition on an arbitrary convex product domain `J^n`:**
if `J ⊆ ℝ` is convex, `h` is symmetric on `J^n`, Fréchet-differentiable at every point of `J^n`,
and satisfies `(x i - x j) * (∂_i h(x) - ∂_j h(x)) ≥ 0` on `J^n`, then `h` is Schur-convex on
`J^n`. -/
theorem isSchurConvexOn_pi_of_coordDeriv {J : Set ℝ} (hJ : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hsym : IsPermInvariantOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hdiff : ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J), DifferentiableAt ℝ h x)
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
      0 ≤ (x i - x j) *
        (deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) -
          deriv (fun t : ℝ ↦ h (Function.update x j t)) (x j))) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h :=
  isSchurConvexOn_pi_of_continuousOn_differentiableOn_interior hJ hsym
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdiff x fun k hk ↦ interior_subset (hx k hk)).differentiableWithinAt)
    fun i j hij x hx ↦ hso i j hij x fun k hk ↦ interior_subset (hx k hk)

/-- **Sufficient Schur–Ostrowski condition for Schur-concavity on an arbitrary convex product
domain `J^n`:** if `J ⊆ ℝ` is convex, `h` is symmetric on `J^n`, Fréchet-differentiable at every
point of `J^n`, and satisfies `(x i - x j) * (∂_i h(x) - ∂_j h(x)) ≤ 0` on `J^n`, then `h` is
Schur-concave on `J^n`. -/
theorem isSchurConcaveOn_pi_of_coordDeriv {J : Set ℝ} (hJ : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hsym : IsPermInvariantOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hdiff : ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J), DifferentiableAt ℝ h x)
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
      (x i - x j) *
        (deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) -
          deriv (fun t : ℝ ↦ h (Function.update x j t)) (x j)) ≤ 0) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h :=
  isSchurConcaveOn_pi_of_continuousOn_differentiableOn_interior hJ hsym
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdiff x fun k hk ↦ interior_subset (hx k hk)).differentiableWithinAt)
    fun i j hij x hx ↦ hso i j hij x fun k hk ↦ interior_subset (hx k hk)

/-- **Schur–Ostrowski Criterion:** for an open convex set `J ⊆ ℝ` and a function `h`
differentiable on `J^n`, `h` is Schur-convex on `J^n` if and only if `h` is symmetric on `J^n`
and `(x i - x j) * (∂_i h(x) - ∂_j h(x)) ≥ 0` for all `i ≠ j` and `x ∈ J^n`. -/
theorem isSchurConvexOn_pi_iff {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsPermInvariantOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          0 ≤ (x i - x j) *
            (deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) -
              deriv (fun t : ℝ ↦ h (Function.update x j t)) (x j)) := by
  set S : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ J
  have hS_open : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ ↦ hJ_open
  rcases Set.eq_empty_or_nonempty J with rfl | ⟨c, hc⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · constructor <;> intro _
      · exact ⟨isPermInvariantOn_def.mpr fun x _ σ ↦ by rw [Subsingleton.elim (x ∘ σ) x],
          fun i ↦ Fin.elim0 i⟩
      · exact isSchurConvexOn_def.mpr fun {x} _ {y} _ _ ↦ by rw [Subsingleton.elim x y]
    · have hS_empty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hx ⟨0, hn⟩ (Set.mem_univ _)
      rw [hS_empty]
      constructor <;> intro _
      · exact ⟨isPermInvariantOn_def.mpr fun _ hx ↦ False.elim hx,
          fun _ _ _ _ hx ↦ False.elim hx⟩
      · exact isSchurConvexOn_def.mpr fun _ hx ↦ False.elim hx
  · have hne : (interior S).Nonempty :=
      ⟨fun _ ↦ c, by rw [hS_open.interior_eq]; exact fun _ _ ↦ hc⟩
    rw [isSchurConvexOn_iff_deriv_update (convex_pi fun _ _ ↦ hJ_conv)
      (isSymmetricSet_pi_univ J) hne hdiff.continuousOn (by rwa [hS_open.interior_eq]),
      hS_open.interior_eq]
    exact and_congr Iff.rfl
      ⟨fun H i j hij x hx ↦ H x hx i j hij, fun H x hx i j hij ↦ H i j hij x hx⟩

/-- **Schur–Ostrowski Criterion for Schur-concavity:** for an open convex set `J ⊆ ℝ` and a
function `h` differentiable on `J^n`, `h` is Schur-concave on `J^n` if and only if `h` is
symmetric on `J^n` and `(x i - x j) * (∂_i h(x) - ∂_j h(x)) ≤ 0` for all `i ≠ j` and `x ∈ J^n`. -/
theorem isSchurConcaveOn_pi_iff {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsPermInvariantOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          (x i - x j) *
            (deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) -
              deriv (fun t : ℝ ↦ h (Function.update x j t)) (x j)) ≤ 0 := by
  rw [isSchurConcaveOn_iff_neg_isSchurConvexOn, isSchurConvexOn_pi_iff hJ_open hJ_conv hdiff.neg]
  refine and_congr ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩ ?_
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
    forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  have hneg : ∀ k : Fin n,
      deriv (fun t : ℝ ↦ (-h) (Function.update x k t)) (x k) =
        -deriv (fun t : ℝ ↦ h (Function.update x k t)) (x k) := fun k ↦ deriv.neg
  rw [hneg i, hneg j]
  constructor <;> intro hle <;> linarith

/-- **Schur–Ostrowski Criterion for `C^1` functions on open convex product domains `J^n`.** -/
theorem isSchurConvexOn_pi_iff_of_contDiffOn {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsPermInvariantOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          0 ≤ (x i - x j) *
            (deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) -
              deriv (fun t : ℝ ↦ h (Function.update x j t)) (x j)) :=
  isSchurConvexOn_pi_iff hJ_open hJ_conv hcd.differentiableOn_one

/-- **Schur–Ostrowski Criterion for Schur-concavity of `C^1` functions on open convex product
domains `J^n`.** -/
theorem isSchurConcaveOn_pi_iff_of_contDiffOn {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsPermInvariantOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          (x i - x j) *
            (deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) -
              deriv (fun t : ℝ ↦ h (Function.update x j t)) (x j)) ≤ 0 :=
  isSchurConcaveOn_pi_iff hJ_open hJ_conv hcd.differentiableOn_one

end SchurOstrowski

end TauCeti

namespace Majorization

section SchurOstrowskiCompat

variable {n : ℕ}

/-- The `i`-th coordinate partial derivative of `h : (Fin n → ℝ) → ℝ` at `x`, defined as the
one-dimensional derivative `deriv (fun t ↦ h (Function.update x i t)) (x i)`. -/
noncomputable def coordDeriv (h : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i)

theorem coordDeriv_def (h : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    coordDeriv h i x = deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) := by
  rw [coordDeriv]

theorem coordDeriv_apply (h : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    coordDeriv h i x = deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) :=
  coordDeriv_def h i x

/-- If `t ↦ h (Function.update x i t)` has derivative `d` at `x i`, then `coordDeriv h i x = d`. -/
theorem HasDerivAt.coordDeriv_eq {h : (Fin n → ℝ) → ℝ} {i : Fin n} {x : Fin n → ℝ} {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ h (Function.update x i t)) d (x i)) :
    coordDeriv h i x = d := by
  rw [coordDeriv_def, hd.deriv]

/-- For a Fréchet-differentiable function `h` at `x`, the `i`-th coordinate partial derivative
equals `fderiv ℝ h x (Pi.single i 1)`. -/
theorem coordDeriv_eq_fderiv_single {h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hh : DifferentiableAt ℝ h x) (i : Fin n) :
    coordDeriv h i x = fderiv ℝ h x (Pi.single i 1) := by
  rw [coordDeriv_def]
  exact TauCeti.deriv_comp_update hh i

theorem coordDeriv_neg (h : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    coordDeriv (-h) i x = -coordDeriv h i x := by
  rw [coordDeriv_def, coordDeriv_def]
  exact deriv.neg

private lemma card_filter_lt_eq {m : ℕ} (hm : m ≤ n) :
    #(univ.filter fun i : Fin n ↦ (i : ℕ) < m) = m := by
  have hbij : (univ.filter fun i : Fin n ↦ (i : ℕ) < m) = univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

theorem isSchurConvexOn_pi_of_coordDeriv {J : Set ℝ} (hJ : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hsym : IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hdiff : ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J), DifferentiableAt ℝ h x)
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
      0 ≤ (x i - x j) * (coordDeriv h i x - coordDeriv h j x)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h := by
  simp only [coordDeriv_def] at hso
  exact TauCeti.isSchurConvexOn_pi_of_coordDeriv hJ hsym hdiff hso

theorem isSchurConcaveOn_pi_of_coordDeriv {J : Set ℝ} (hJ : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hsym : IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hdiff : ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J), DifferentiableAt ℝ h x)
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
      (x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h := by
  simp only [coordDeriv_def] at hso
  exact TauCeti.isSchurConcaveOn_pi_of_coordDeriv hJ hsym hdiff hso

theorem isSchurConvexOn_pi_of_continuousOn_differentiableOn_interior {J : Set ℝ} (hJ : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hsym : IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hcont : ContinuousOn h (Set.pi Set.univ fun _ : Fin n ↦ J))
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ interior J))
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ interior J),
      0 ≤ (x i - x j) * (coordDeriv h i x - coordDeriv h j x)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h := by
  simp only [coordDeriv_def] at hso
  exact TauCeti.isSchurConvexOn_pi_of_continuousOn_differentiableOn_interior
    hJ hsym hcont hdiff hso

theorem isSchurConcaveOn_pi_of_continuousOn_differentiableOn_interior {J : Set ℝ} (hJ : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hsym : IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hcont : ContinuousOn h (Set.pi Set.univ fun _ : Fin n ↦ J))
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ interior J))
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ interior J),
      (x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h := by
  simp only [coordDeriv_def] at hso
  exact TauCeti.isSchurConcaveOn_pi_of_continuousOn_differentiableOn_interior
    hJ hsym hcont hdiff hso

theorem isSchurConvexOn_pi_iff {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          0 ≤ (x i - x j) * (coordDeriv h i x - coordDeriv h j x) := by
  simpa only [coordDeriv_def] using TauCeti.isSchurConvexOn_pi_iff hJ_open hJ_conv hdiff

theorem isSchurConcaveOn_pi_iff {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          (x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0 := by
  simpa only [coordDeriv_def] using TauCeti.isSchurConcaveOn_pi_iff hJ_open hJ_conv hdiff

theorem isSchurConvexOn_pi_iff_of_contDiffOn {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          0 ≤ (x i - x j) * (coordDeriv h i x - coordDeriv h j x) := by
  simpa only [coordDeriv_def] using
    TauCeti.isSchurConvexOn_pi_iff_of_contDiffOn hJ_open hJ_conv hcd

theorem isSchurConcaveOn_pi_iff_of_contDiffOn {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          (x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0 := by
  simpa only [coordDeriv_def] using
    TauCeti.isSchurConcaveOn_pi_iff_of_contDiffOn hJ_open hJ_conv hcd

end SchurOstrowskiCompat

open TauCeti (MajorizedBy decSort incSort prefixSum sum_incSort incSort_def
  incSort_eq_self_of_monotone incSort_monotone prefixSum_def prefixSum_min prefixSum_of_le
  majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq weaklySupermajorizedBy_def)

/-! ### 3. Box-constrained simplex extremal majorization -/

section BoxSimplex

/-- The box-constrained simplex `{x : Fin n → ℝ | (∀ i, x i ∈ [a, b]) ∧ ∑ i, x i = c}`. -/
def boxSimplexSet (n : ℕ) (a b c : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc a b) ∧ ∑ i, x i = c}

theorem boxSimplexSet_def (n : ℕ) (a b c : ℝ) :
    boxSimplexSet n a b c = {x | (∀ i, x i ∈ Set.Icc a b) ∧ ∑ i, x i = c} := by
  rw [boxSimplexSet]

@[simp, grind =]
theorem mem_boxSimplexSet_iff {n : ℕ} {a b c : ℝ} {x : Fin n → ℝ} :
    x ∈ boxSimplexSet n a b c ↔ (∀ i, x i ∈ Set.Icc a b) ∧ ∑ i, x i = c := by
  rw [boxSimplexSet_def]; rfl

/-- The uniform center `(c / n, ..., c / n)` of the box-constrained simplex. -/
noncomputable def boxSimplexCenter (n : ℕ) (c : ℝ) : Fin n → ℝ :=
  fun _ ↦ c / n

theorem boxSimplexCenter_def (n : ℕ) (c : ℝ) :
    boxSimplexCenter n c = fun _ ↦ c / n := by rfl

@[simp, grind =]
theorem boxSimplexCenter_apply (n : ℕ) (c : ℝ) (i : Fin n) :
    boxSimplexCenter n c i = c / n := by rfl

/-- The number `k = ⌊(c - n a) / (b - a)⌋₊` of coordinates equal to the upper endpoint `b` in the
extremal tuple `boxSimplexExtreme n a b c`. -/
noncomputable def boxSimplexUpperCount (n : ℕ) (a b c : ℝ) : ℕ :=
  ⌊(c - n * a) / (b - a)⌋₊

theorem boxSimplexUpperCount_def (n : ℕ) (a b c : ℝ) :
    boxSimplexUpperCount n a b c = ⌊(c - n * a) / (b - a)⌋₊ := by
  rw [boxSimplexUpperCount]

/-- The single intermediate coordinate value `c - k * b - (n - k - 1) * a ∈ [a, b)` in the
extremal tuple `boxSimplexExtreme n a b c`. -/
noncomputable def boxSimplexMidVal (n : ℕ) (a b c : ℝ) : ℝ :=
  c - (boxSimplexUpperCount n a b c : ℝ) * b -
    ((n : ℝ) - boxSimplexUpperCount n a b c - 1) * a

theorem boxSimplexMidVal_def (n : ℕ) (a b c : ℝ) :
    boxSimplexMidVal n a b c =
      c - (boxSimplexUpperCount n a b c : ℝ) * b -
        ((n : ℝ) - boxSimplexUpperCount n a b c - 1) * a := by
  rw [boxSimplexMidVal]

/-- The monotone extremal tuple `(a, ..., a, m, b, ..., b)` in `boxSimplexSet n a b c` with
`n - 1 - k` copies of `a`, one intermediate value `m = boxSimplexMidVal n a b c`, and
`k = boxSimplexUpperCount n a b c` copies of `b`. -/
noncomputable def boxSimplexExtreme (n : ℕ) (a b c : ℝ) : Fin n → ℝ :=
  fun i ↦
    if (i : ℕ) < n - 1 - boxSimplexUpperCount n a b c then a
    else if (i : ℕ) = n - 1 - boxSimplexUpperCount n a b c then boxSimplexMidVal n a b c
    else b

theorem boxSimplexExtreme_def (n : ℕ) (a b c : ℝ) :
    boxSimplexExtreme n a b c =
      fun i : Fin n ↦
        if (i : ℕ) < n - 1 - boxSimplexUpperCount n a b c then a
        else if (i : ℕ) = n - 1 - boxSimplexUpperCount n a b c then boxSimplexMidVal n a b c
        else b := by rfl

@[simp]
theorem boxSimplexExtreme_apply (n : ℕ) (a b c : ℝ) (i : Fin n) :
    boxSimplexExtreme n a b c i =
      if (i : ℕ) < n - 1 - boxSimplexUpperCount n a b c then a
      else if (i : ℕ) = n - 1 - boxSimplexUpperCount n a b c then boxSimplexMidVal n a b c
      else b := by rfl

/-- For `a < b` and `c ∈ [n a, n b)`, the upper count `boxSimplexUpperCount n a b c` is strictly
less than `n`. -/
theorem boxSimplexUpperCount_lt {n : ℕ} {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b)) :
    boxSimplexUpperCount n a b c < n := by
  rw [boxSimplexUpperCount_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hq_nonneg : 0 ≤ (c - (n : ℝ) * a) / (b - a) :=
    div_nonneg (sub_nonneg.mpr hc.1) hba.le
  have hq_lt : (c - (n : ℝ) * a) / (b - a) < n := by
    rw [div_lt_iff₀ hba]
    linarith [hc.2]
  exact Nat.floor_lt hq_nonneg |>.mpr hq_lt

/-- For `a < b` and `c ∈ [n a, n b)`, the intermediate value `boxSimplexMidVal n a b c` lies in
`[a, b)`. -/
theorem boxSimplexMidVal_mem_Ico {n : ℕ} {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b)) :
    boxSimplexMidVal n a b c ∈ Set.Ico a b := by
  rw [boxSimplexMidVal_def, boxSimplexUpperCount_def]
  set q : ℝ := (c - (n : ℝ) * a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr hc.1) hba.le
  have hfloor_le : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq_nonneg
  have hlt_floor : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one q
  have hq_mul : q * (b - a) = c - (n : ℝ) * a := div_mul_cancel₀ _ hba.ne'
  have hlo : (⌊q⌋₊ : ℝ) * (b - a) ≤ c - (n : ℝ) * a := by
    nlinarith
  have hhi : c - (n : ℝ) * a < ((⌊q⌋₊ : ℝ) + 1) * (b - a) := by
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- The extremal tuple `boxSimplexExtreme n a b c` is monotone (nondecreasing). -/
theorem monotone_boxSimplexExtreme {n : ℕ} {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b)) :
    Monotone (boxSimplexExtreme n a b c) := by
  have hmid := boxSimplexMidVal_mem_Ico hab hc
  intro i j hij
  have hij_val : (i : ℕ) ≤ (j : ℕ) := hij
  simp only [boxSimplexExtreme_apply]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · exact hmid.1
  · exact hab.le
  · omega
  · exact le_rfl
  · exact hmid.2.le
  · omega
  · omega
  · exact le_rfl

/-- The uniform center `boxSimplexCenter n c` belongs to `boxSimplexSet n a b c`. -/
theorem boxSimplexCenter_mem {n : ℕ} [NeZero n] {a b c : ℝ}
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b)) :
    boxSimplexCenter n c ∈ boxSimplexSet n a b c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [mem_boxSimplexSet_iff]
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [boxSimplexCenter_apply]
    exact ⟨(le_div_iff₀ hn_pos).mpr (by linarith [hc.1]),
      (div_le_iff₀ hn_pos).mpr (by linarith [hc.2])⟩
  · simp only [boxSimplexCenter_apply, sum_const, card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ c hn_pos.ne'

/-- The extremal tuple `boxSimplexExtreme n a b c` belongs to `boxSimplexSet n a b c`. -/
theorem boxSimplexExtreme_mem {n : ℕ} {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b)) :
    boxSimplexExtreme n a b c ∈ boxSimplexSet n a b c := by
  have hk_lt : boxSimplexUpperCount n a b c < n := boxSimplexUpperCount_lt hab hc
  have hmid : boxSimplexMidVal n a b c ∈ Set.Ico a b := boxSimplexMidVal_mem_Ico hab hc
  set k : ℕ := boxSimplexUpperCount n a b c
  set p : ℕ := n - 1 - k
  have hp_lt : p < n := by omega
  have hkn : k + p + 1 = n := by omega
  rw [mem_boxSimplexSet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [boxSimplexExtreme_apply]
    split_ifs
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hmid.1, hmid.2.le⟩
    · exact ⟨hab.le, le_rfl⟩
  · set A : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < p
    set B : Finset (Fin n) := univ.filter fun i : Fin n ↦ p < (i : ℕ)
    set pFin : Fin n := ⟨p, hp_lt⟩
    have hA_card : A.card = p := card_filter_lt_eq (by omega : p ≤ n)
    have hdisj : Disjoint A B := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : A ∪ B = univ.erase pFin := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        Finset.mem_erase, ne_eq, Fin.ext_iff, pFin]
      omega
    have hB_card : B.card = k := by
      have hsum_card := card_union_of_disjoint hdisj
      rw [hunion, card_erase_of_mem (Finset.mem_univ pFin), card_fin, hA_card] at hsum_card
      omega
    have hsum_split : ∑ i : Fin n, boxSimplexExtreme n a b c i =
        boxSimplexExtreme n a b c pFin + (∑ i ∈ A, boxSimplexExtreme n a b c i) +
          (∑ i ∈ B, boxSimplexExtreme n a b c i) := by
      rw [← add_sum_erase univ _ (Finset.mem_univ pFin), ← hunion, sum_union hdisj, add_assoc]
    have hval_p : boxSimplexExtreme n a b c pFin = boxSimplexMidVal n a b c := by
      simp [boxSimplexExtreme_apply, pFin, p, k]
    have hsum_A : ∑ i ∈ A, boxSimplexExtreme n a b c i = (p : ℝ) * a := by
      have hcongr : ∑ i ∈ A, boxSimplexExtreme n a b c i = ∑ _i ∈ A, a :=
        sum_congr rfl fun i hi ↦ by
          have hi_lt : (i : ℕ) < p := (Finset.mem_filter.mp hi).2
          simp [boxSimplexExtreme_apply, hi_lt, p, k]
      rw [hcongr, sum_const, hA_card, nsmul_eq_mul]
    have hsum_B : ∑ i ∈ B, boxSimplexExtreme n a b c i = (k : ℝ) * b := by
      have hcongr : ∑ i ∈ B, boxSimplexExtreme n a b c i = ∑ _i ∈ B, b :=
        sum_congr rfl fun i hi ↦ by
          have hi_gt : p < (i : ℕ) := (Finset.mem_filter.mp hi).2
          have h1 : ¬ (i : ℕ) < p := by omega
          have h2 : (i : ℕ) ≠ p := by omega
          simp [boxSimplexExtreme_apply, h1, h2, p, k]
      rw [hcongr, sum_const, hB_card, nsmul_eq_mul]
    rw [hsum_split, hval_p, hsum_A, hsum_B, boxSimplexMidVal_def]
    have hp_cast : (p : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
      have : (k : ℝ) + (p : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkn
      linarith
    rw [hp_cast]
    ring

/-- The constant mean vector `(∑ i, x i) / n` is majorized by `x`. -/
theorem majorizedBy_of_sum_eq {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    MajorizedBy (fun _ : Fin n ↦ (∑ i, x i) / n) x :=
  TauCeti.majorizedBy_const_average (NeZero.pos n)

/-- Every point `x ∈ boxSimplexSet n a b c` majorizes the uniform center `boxSimplexCenter n c`. -/
theorem majorizedBy_boxSimplexCenter {n : ℕ} [NeZero n] {a b c : ℝ}
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    MajorizedBy (boxSimplexCenter n c) x := by
  have hsum : ∑ i, x i = c := (mem_boxSimplexSet_iff.mp hx).2
  rw [boxSimplexCenter_def, ← hsum]
  exact majorizedBy_of_sum_eq x

/-- Every point `x ∈ boxSimplexSet n a b c` is majorized by the extremal tuple
`boxSimplexExtreme n a b c`. -/
theorem majorizedBy_boxSimplexExtreme {n : ℕ} {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    MajorizedBy x (boxSimplexExtreme n a b c) := by
  have hx_mem := mem_boxSimplexSet_iff.mp hx
  have hext_mem := mem_boxSimplexSet_iff.mp (boxSimplexExtreme_mem hab hc)
  have hext_mono := monotone_boxSimplexExtreme hab hc
  have hk_lt : boxSimplexUpperCount n a b c < n := boxSimplexUpperCount_lt hab hc
  set k : ℕ := boxSimplexUpperCount n a b c
  set p : ℕ := n - 1 - k
  rw [majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq, weaklySupermajorizedBy_def]
  refine ⟨fun r ↦ ?_, hx_mem.2.trans hext_mem.2.symm⟩
  rw [incSort_eq_self_of_monotone hext_mono]
  rw [← prefixSum_min r (boxSimplexExtreme n a b c), ← prefixSum_min r (incSort x)]
  set m : ℕ := min r n
  have hm_le : m ≤ n := min_le_right r n
  have hcard : #(univ.filter fun i : Fin n ↦ (i : ℕ) < m) = m := card_filter_lt_eq hm_le
  rcases le_or_gt m p with hmp | hpm
  · have hlhs : prefixSum m (boxSimplexExtreme n a b c) = (m : ℝ) * a := by
      rw [prefixSum_def]
      have hcongr : ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < m),
          boxSimplexExtreme n a b c i =
          ∑ _i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < m), a :=
        sum_congr rfl fun i hi ↦ by
          have hi_lt : (i : ℕ) < p := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hmp
          simp [boxSimplexExtreme_apply, hi_lt, p, k]
      rw [hcongr, sum_const, hcard, nsmul_eq_mul]
    have hrhs : (m : ℝ) * a ≤ prefixSum m (incSort x) := by
      rw [prefixSum_def]
      calc (m : ℝ) * a = ∑ _i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < m), a := by
              rw [sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < m), incSort x i :=
              sum_le_sum fun i _ ↦ by
                rw [incSort_def]; exact (hx_mem.1 _).1
    linarith
  · set tail : Finset (Fin n) := univ.filter fun i : Fin n ↦ ¬ (i : ℕ) < m
    have htail_card : tail.card = n - m := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ (i : ℕ) < m)
      rw [hcard, card_fin] at htot
      exact Nat.eq_sub_of_add_eq' htot
    have htail_ext : ∑ i ∈ tail, boxSimplexExtreme n a b c i = ((n - m : ℕ) : ℝ) * b := by
      have hcongr : ∑ i ∈ tail, boxSimplexExtreme n a b c i = ∑ _i ∈ tail, b :=
        sum_congr rfl fun i hi ↦ by
          have hi_ge : m ≤ (i : ℕ) := not_lt.mp (Finset.mem_filter.mp hi).2
          have h1 : ¬ (i : ℕ) < p := by omega
          have h2 : (i : ℕ) ≠ p := by omega
          simp [boxSimplexExtreme_apply, h1, h2, p, k]
      rw [hcongr, sum_const, htail_card, nsmul_eq_mul]
    have htail_x : ∑ i ∈ tail, incSort x i ≤ ((n - m : ℕ) : ℝ) * b := by
      calc ∑ i ∈ tail, incSort x i
          ≤ ∑ _i ∈ tail, b := sum_le_sum fun i _ ↦ by
              rw [incSort_def]; exact (hx_mem.1 _).2
        _ = ((n - m : ℕ) : ℝ) * b := by rw [sum_const, htail_card, nsmul_eq_mul]
    have hsplit_ext : prefixSum m (boxSimplexExtreme n a b c) +
        ∑ i ∈ tail, boxSimplexExtreme n a b c i = c := by
      rw [prefixSum_def, sum_filter_add_sum_filter_not, hext_mem.2]
    have hsplit_x : prefixSum m (incSort x) + ∑ i ∈ tail, incSort x i = c := by
      rw [prefixSum_def, sum_filter_add_sum_filter_not, sum_incSort, hx_mem.2]
    linarith

/-- A Schur-convex function on `boxSimplexSet n a b c` is bounded below by its value at
`boxSimplexCenter n c`. -/
theorem IsSchurConvexOn.boxSimplexCenter_le {n : ℕ} [NeZero n] {a b c : ℝ}
    {s : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hh : IsSchurConvexOn s h) (hsub : boxSimplexSet n a b c ⊆ s)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    h (boxSimplexCenter n c) ≤ h x :=
  (isSchurConvexOn_def _ _).mp hh (hsub (boxSimplexCenter_mem hc)) (hsub hx)
    (majorizedBy_boxSimplexCenter hx)

/-- A Schur-convex function on `boxSimplexSet n a b c` is bounded above by its value at
`boxSimplexExtreme n a b c`. -/
theorem IsSchurConvexOn.le_boxSimplexExtreme {n : ℕ} {a b c : ℝ}
    {s : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hh : IsSchurConvexOn s h) (hsub : boxSimplexSet n a b c ⊆ s)
    (hab : a < b) (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    h x ≤ h (boxSimplexExtreme n a b c) :=
  (isSchurConvexOn_def _ _).mp hh (hsub hx) (hsub (boxSimplexExtreme_mem hab hc))
    (majorizedBy_boxSimplexExtreme hab hc hx)

/-- A Schur-concave function on `boxSimplexSet n a b c` is bounded above by its value at
`boxSimplexCenter n c`. -/
theorem IsSchurConcaveOn.le_boxSimplexCenter {n : ℕ} [NeZero n] {a b c : ℝ}
    {s : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hh : IsSchurConcaveOn s h) (hsub : boxSimplexSet n a b c ⊆ s)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    h x ≤ h (boxSimplexCenter n c) :=
  isSchurConcaveOn_def.mp hh (hsub (boxSimplexCenter_mem hc)) (hsub hx)
    (majorizedBy_boxSimplexCenter hx)

/-- A Schur-concave function on `boxSimplexSet n a b c` is bounded below by its value at
`boxSimplexExtreme n a b c`. -/
theorem IsSchurConcaveOn.boxSimplexExtreme_le {n : ℕ} {a b c : ℝ}
    {s : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hh : IsSchurConcaveOn s h) (hsub : boxSimplexSet n a b c ⊆ s)
    (hab : a < b) (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    h (boxSimplexExtreme n a b c) ≤ h x :=
  isSchurConcaveOn_def.mp hh (hsub hx) (hsub (boxSimplexExtreme_mem hab hc))
    (majorizedBy_boxSimplexExtreme hab hc hx)

end BoxSimplex

/-! ### 4. Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete non-separable Schur-concave witness: `x ↦ x 0 * x 1` is Schur-concave on `Fin 2 → ℝ`
(via the Schur–Ostrowski criterion on `ℝ^2`). -/
theorem isSchurConcaveOn_mul_fin2 :
    IsSchurConcaveOn (Set.univ : Set (Fin 2 → ℝ)) (fun x : Fin 2 → ℝ ↦ x 0 * x 1) := by
  have hpi : (Set.pi Set.univ fun _ : Fin 2 ↦ (Set.univ : Set ℝ)) = Set.univ := by
    ext x; simp
  rw [← hpi]
  refine isSchurConcaveOn_pi_of_coordDeriv convex_univ ?_ ?_ ?_
  · refine isSymmetricOn_def.mpr fun x _ σ ↦ ?_
    have hcases : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [h0, h1]
    · simp [h0, h1, mul_comm]
  · intro x _
    exact (differentiableAt_apply (𝕜 := ℝ) (0 : Fin 2) x).mul
      (differentiableAt_apply (𝕜 := ℝ) (1 : Fin 2) x)
  · intro i j hij x _
    have h0 : coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 0 x = x 1 := by
      refine HasDerivAt.coordDeriv_eq ?_
      have heq : (fun t : ℝ ↦ Function.update x 0 t 0 * Function.update x 0 t 1) =
          fun t : ℝ ↦ t * x 1 := by ext t; simp
      rw [heq]
      simpa using (hasDerivAt_id (x 0)).mul_const (x 1)
    have h1 : coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 1 x = x 0 := by
      refine HasDerivAt.coordDeriv_eq ?_
      have heq : (fun t : ℝ ↦ Function.update x 1 t 0 * Function.update x 1 t 1) =
          fun t : ℝ ↦ x 0 * t := by ext t; simp
      rw [heq]
      simpa using (hasDerivAt_id (x 1)).const_mul (x 0)
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
    · exact absurd rfl hij
    · change (x 0 - x 1) * (coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 0 x -
        coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 1 x) ≤ 0
      rw [h0, h1]; nlinarith [sq_nonneg (x 0 - x 1)]
    · change (x 1 - x 0) * (coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 1 x -
        coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 0 x) ≤ 0
      rw [h0, h1]; nlinarith [sq_nonneg (x 0 - x 1)]
    · exact absurd rfl hij

/-- Separation witness on `(0, ∞)^3`: there exists a symmetric `C^1` function on `(0, ∞)^3`
(namely `h(x) = x₀ x₁ x₂ + (x₀² + x₁² + x₂²)`) that is neither Schur-convex nor Schur-concave
because its Schur–Ostrowski expression `(x₀ - x₁)² (2 - x₂)` takes opposite signs. -/
theorem exists_symmetric_smooth_neither_schurConvex_nor_schurConcave :
    ∃ h : (Fin 3 → ℝ) → ℝ,
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)) h ∧
        ContDiffOn ℝ 1 h (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)) ∧
        ¬ IsSchurConvexOn (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)) h ∧
        ¬ IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)) h := by
  set h : (Fin 3 → ℝ) → ℝ := fun x ↦ (∏ i : Fin 3, x i) + ∑ i : Fin 3, x i ^ 2
  set S : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)
  have hsym : IsSymmetricOn S h := isSymmetricOn_def.mpr fun x _ σ ↦ by
    dsimp only [h, Function.comp_apply]
    rw [Equiv.prod_comp σ x, Equiv.sum_comp σ (fun i ↦ x i ^ 2)]
  have hcd : ContDiffOn ℝ 1 h S := by
    have hc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ x i) := fun i ↦
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i
    have hprod : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, x i) := by
      have heq : (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, x i) =
          fun x ↦ x 0 * x 1 * x 2 := by
        ext x; simp [Fin.prod_univ_three, mul_assoc]
      rw [heq]
      exact ((hc 0).mul (hc 1)).mul (hc 2)
    have hsum : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, x i ^ 2) :=
      ContDiff.sum fun i _ ↦ (hc i).pow 2
    exact (hprod.add hsum).contDiffOn
  have hd0 : ∀ x : Fin 3 → ℝ, coordDeriv h 0 x = x 1 * x 2 + 2 * x 0 := fun x ↦ by
    refine HasDerivAt.coordDeriv_eq ?_
    have heq : (fun t : ℝ ↦ h (Function.update x 0 t)) =
        fun t : ℝ ↦ t * (x 1 * x 2) + (t ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      ext t
      simp only [h, Fin.prod_univ_three, Fin.sum_univ_three, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      ring
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (x 1 * x 2)) (1 * (x 1 * x 2)) (x 0) :=
      (hasDerivAt_id' (x 0)).mul_const (x 1 * x 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + x 1 ^ 2 + x 2 ^ 2)
        ((2 : ℕ) * x 0 ^ (2 - 1)) (x 0) :=
      ((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).add_const (x 2 ^ 2)
    exact (h1.add h2).congr_deriv (by norm_num)
  have hd1 : ∀ x : Fin 3 → ℝ, coordDeriv h 1 x = x 0 * x 2 + 2 * x 1 := fun x ↦ by
    refine HasDerivAt.coordDeriv_eq ?_
    have heq : (fun t : ℝ ↦ h (Function.update x 1 t)) =
        fun t : ℝ ↦ t * (x 0 * x 2) + (x 0 ^ 2 + t ^ 2 + x 2 ^ 2) := by
      ext t
      simp only [h, Fin.prod_univ_three, Fin.sum_univ_three, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      ring
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (x 0 * x 2)) (1 * (x 0 * x 2)) (x 1) :=
      (hasDerivAt_id' (x 1)).mul_const (x 0 * x 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ x 0 ^ 2 + t ^ 2 + x 2 ^ 2)
        ((2 : ℕ) * x 1 ^ (2 - 1)) (x 1) :=
      ((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)).add_const (x 2 ^ 2)
    exact (h1.add h2).congr_deriv (by norm_num)
  refine ⟨h, hsym, hcd, ?_, ?_⟩
  · -- Not Schur-convex: at `x = ![2, 1, 3] ∈ (0, ∞)^3`, `(x 0 - x 1) * (∂₀ h - ∂₁ h) = -1 < 0`.
    intro hsc
    have hso := (isSchurConvexOn_pi_iff_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hcd).mp hsc
    set x : Fin 3 → ℝ := ![2, 1, 3]
    have hx : x ∈ S := fun i _ ↦ by fin_cases i <;> norm_num [x]
    have hineq := hso.2 0 1 (by decide) x hx
    rw [hd0 x, hd1 x] at hineq
    norm_num [x] at hineq
  · -- Not Schur-concave: at `y = ![2, 1, 1] ∈ (0, ∞)^3`, `(y 0 - y 1) * (∂₀ h - ∂₁ h) = 1 > 0`.
    intro hsc
    have hso := (isSchurConcaveOn_pi_iff_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hcd).mp hsc
    set y : Fin 3 → ℝ := ![2, 1, 1]
    have hy : y ∈ S := fun i _ ↦ by fin_cases i <;> norm_num [y]
    have hineq := hso.2 0 1 (by decide) y hy
    rw [hd0 y, hd1 y] at hineq
    norm_num [y] at hineq

end Witnesses

end Majorization
