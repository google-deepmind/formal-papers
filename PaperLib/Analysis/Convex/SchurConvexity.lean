/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConcave

/-!
# Schur-Convexity, Marshall–Olkin Criteria, and Weak Majorization Comparison

Building on `PaperLib.Analysis.Convex.SchurConcave` (`TauCeti.IsSymmetricSet`,
`TauCeti.IsPermInvariantOn`, `TauCeti.IsPermInvariant`, `TauCeti.IsSchurConvexOn`,
`TauCeti.IsSchurConcaveOn`, `TauCeti.IsSchurConvex`, `TauCeti.IsSchurConcave`) and
`PaperLib.Analysis.Convex.Majorization`, this module provides `Convex.*` compatibility aliases for
the core Schur predicates together with coordinatewise-monotone weak-majorization bridges, pointwise
suprema theorems (`Finset.sup'`, `⨆`), and concrete sharpness witnesses:

1. **Predicates & compatibility aliases**: `Convex.IsPermInvariant`, `Convex.IsSymmetricOn`,
   `Convex.IsSymmetric`, `Convex.IsCoordMonotoneOn`, `Convex.IsCoordAntitoneOn`,
   `Convex.IsSchurConvexOn`, `Convex.IsSchurConcaveOn`, `Convex.IsSchurConvex`,
   `Convex.IsSchurConcave`.
2. **Marshall–Olkin Proposition 3.C.2 wrappers**: `Convex.IsPermInvariant.mem_of_majorizedBy`,
   `Convex.isSchurConvexOn_of_convexOn_of_isSymmetricOn`,
   `Convex.isSchurConcaveOn_of_concaveOn_of_isSymmetricOn`, and separable convex/concave sums.
3. **Marshall–Olkin Theorem 3.A.8 & pointwise suprema**: monotone/antitone partial-sum bridges,
   weak majorization comparisons for Schur-convex/Schur-concave and symmetric convex/concave
   functions, and preservation under `Finset.sup'` / `⨆` (including permutation-closed families).
4. **Non-vacuity and sharpness witnesses**: global Schur-convexity of `∑ i, x i ^ 2`, `(0, ∞)^n`
   benchmark `∑ i, (x i)⁻¹`, and `Fin 2` counterexamples for symmetry alone, convexity alone,
   omitted coordinatewise antitonicity, and non-convex boxes.

## Main declarations

* `Convex.IsPermInvariant`, `Convex.isPermInvariant_pi_const`,
  `Convex.isPermInvariant_setOf_forall`
* `Convex.IsSymmetricOn`, `Convex.IsSymmetric`, `Convex.isSymmetricOn_iff_swap`,
  `Convex.IsCoordMonotoneOn`, `Convex.IsCoordAntitoneOn`,
  `Convex.isCoordMonotoneOn_pi_const_iff_update`,
  `Convex.isCoordAntitoneOn_pi_const_iff_update`
* `Convex.IsSchurConvexOn`, `Convex.IsSchurConcaveOn`, `Convex.IsSchurConvex`,
  `Convex.IsSchurConcave`, `Convex.isSchurConcaveOn_iff_neg`,
  `Convex.IsSchurConvexOn.isSymmetricOn`
* `Convex.IsPermInvariant.mem_of_majorizedBy`,
  `Convex.isSchurConvexOn_of_convexOn_of_isSymmetricOn`,
  `Convex.isSchurConcaveOn_of_concaveOn_of_isSymmetricOn`,
  `Convex.isSchurConvexOn_sum_comp`, `Convex.isSchurConcaveOn_sum_comp`
* `Convex.weaklySupermajorizedBy_of_monotone_of_prefixSum_le`,
  `Convex.IsSchurConvexOn.le_of_weaklySupermajorizedBy`,
  `Convex.IsSchurConvexOn.le_of_weaklySubmajorizedBy`,
  `ConvexOn.le_of_weaklySupermajorizedBy`, `ConvexOn.le_of_weaklySupermajorizedBy_of_monotone`
* `Convex.isSchurConvexOn_finset_sup'`, `Convex.isSymmetricOn_finset_sup'_of_perm`,
  `Convex.isSchurConvexOn_iSup`, `Convex.isSchurConvexOn_iSup_of_finite`,
  `Convex.isSymmetricOn_iSup_of_perm`, `Convex.isSchurConvexOn_finset_sup'_of_convexOn`,
  `Convex.isSchurConvexOn_iSup_of_convexOn`
* `Convex.sum_sq_isSchurConvex`, `Convex.sum_inv_le_of_weaklySupermajorizedBy`,
  `Convex.exists_isSymmetric_not_isSchurConvex_fin2`,
  `Convex.exists_convexOn_not_isSchurConvex_fin2`,
  `Convex.exists_isSchurConvex_not_le_of_weaklySupermajorizedBy_fin2`,
  `Convex.exists_nonconvex_box_not_le_of_weaklySupermajorizedBy_fin2`

## References

* Yuhan Ye, Kaizhao Liu, *Improved Gradient Descent Lower Bounds Beyond Nesterov*,
  arXiv:2609.02855 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Function TauCeti

namespace Convex

/-! ### 1. Permutation invariance, symmetry, monotonicity, and Schur-convexity -/

section Predicates

variable {n : ℕ} {S : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → ℝ}

/-- Compatibility alias for `TauCeti.IsSymmetricSet`. -/
abbrev IsPermInvariant (S : Set (Fin n → ℝ)) : Prop :=
  TauCeti.IsSymmetricSet S

theorem isPermInvariant_def : IsPermInvariant S ↔
    ∀ ⦃x : Fin n → ℝ⦄, x ∈ S → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ S :=
  TauCeti.isSymmetricSet_def

@[grind =]
theorem isPermInvariant_iff : IsPermInvariant S ↔
    ∀ ⦃x : Fin n → ℝ⦄, x ∈ S → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ S :=
  isPermInvariant_def

theorem IsPermInvariant.comp_perm (hS : IsPermInvariant S) {x : Fin n → ℝ} (hx : x ∈ S)
    (σ : Equiv.Perm (Fin n)) : x ∘ σ ∈ S :=
  TauCeti.isSymmetricSet_def.mp hS hx σ

theorem IsPermInvariant.mem_comp_perm_iff (hS : IsPermInvariant S) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : x ∘ σ ∈ S ↔ x ∈ S :=
  TauCeti.IsSymmetricSet.comp_perm_mem_iff hS x σ

theorem IsPermInvariant.swap (hS : IsPermInvariant S) {x : Fin n → ℝ} (hx : x ∈ S)
    (i j : Fin n) : x ∘ Equiv.swap i j ∈ S :=
  TauCeti.IsSymmetricSet.swap hS hx i j

theorem IsPermInvariant.incSort_mem (hS : IsPermInvariant S) {x : Fin n → ℝ} (hx : x ∈ S) :
    incSort x ∈ S :=
  TauCeti.IsSymmetricSet.incSort_mem hS hx

theorem isPermInvariant_univ : IsPermInvariant (Set.univ : Set (Fin n → ℝ)) :=
  TauCeti.isSymmetricSet_univ

/-- Every Cartesian power box `Set.univ.pi (fun _ ↦ I)` is permutation-invariant. -/
theorem isPermInvariant_pi_const (I : Set ℝ) :
    IsPermInvariant (Set.univ.pi fun _ : Fin n ↦ I) :=
  TauCeti.isSymmetricSet_pi_univ I

/-- Every Cartesian power box `{x : Fin n → ℝ | ∀ i, x i ∈ I}` is permutation-invariant. -/
theorem isPermInvariant_setOf_forall (I : Set ℝ) :
    IsPermInvariant {x : Fin n → ℝ | ∀ i, x i ∈ I} :=
  TauCeti.isSymmetricSet_pi I

/-- Compatibility alias for `TauCeti.IsPermInvariantOn`. -/
abbrev IsSymmetricOn (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsPermInvariantOn S F

theorem isSymmetricOn_def : IsSymmetricOn S F ↔
    ∀ ⦃x : Fin n → ℝ⦄, x ∈ S → ∀ σ : Equiv.Perm (Fin n), F (x ∘ σ) = F x :=
  TauCeti.isPermInvariantOn_def

@[grind =]
theorem isSymmetricOn_iff : IsSymmetricOn S F ↔
    ∀ ⦃x : Fin n → ℝ⦄, x ∈ S → ∀ σ : Equiv.Perm (Fin n), F (x ∘ σ) = F x :=
  isSymmetricOn_def

/-- Compatibility alias for `TauCeti.IsPermInvariant`. -/
abbrev IsSymmetric (F : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsPermInvariant F

theorem isSymmetric_def : IsSymmetric F ↔
    ∀ (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), F (x ∘ σ) = F x :=
  TauCeti.isPermInvariant_def

@[grind =]
theorem isSymmetric_iff : IsSymmetric F ↔
    ∀ (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), F (x ∘ σ) = F x :=
  isSymmetric_def

theorem isSymmetricOn_univ_iff : IsSymmetricOn Set.univ F ↔ IsSymmetric F :=
  TauCeti.isPermInvariant_iff_isPermInvariantOn_univ.symm

theorem IsSymmetric.on (hF : IsSymmetric F) (S : Set (Fin n → ℝ)) : IsSymmetricOn S F :=
  TauCeti.IsPermInvariant.isPermInvariantOn hF S

theorem IsSymmetricOn.comp_perm (hF : IsSymmetricOn S F) {x : Fin n → ℝ} (hx : x ∈ S)
    (σ : Equiv.Perm (Fin n)) : F (x ∘ σ) = F x :=
  TauCeti.isPermInvariantOn_def.mp hF hx σ

theorem IsSymmetricOn.swap (hF : IsSymmetricOn S F) {x : Fin n → ℝ} (hx : x ∈ S)
    (i j : Fin n) : F (x ∘ Equiv.swap i j) = F x :=
  hF.comp_perm hx (Equiv.swap i j)

theorem IsSymmetricOn.incSort_eq (hF : IsSymmetricOn S F) {x : Fin n → ℝ} (hx : x ∈ S) :
    F (incSort x) = F x :=
  TauCeti.IsPermInvariantOn.apply_incSort_eq hF hx

theorem IsSymmetricOn.neg (hF : IsSymmetricOn S F) : IsSymmetricOn S (-F) :=
  TauCeti.IsPermInvariantOn.neg hF

/-- On a permutation-invariant domain, symmetry is equivalent to invariance under all
transpositions `Equiv.swap i j`. -/
theorem isSymmetricOn_iff_swap (hS : IsPermInvariant S) :
    IsSymmetricOn S F ↔
      ∀ ⦃x : Fin n → ℝ⦄, x ∈ S → ∀ i j : Fin n, F (x ∘ Equiv.swap i j) = F x :=
  TauCeti.isPermInvariantOn_iff_swap hS

theorem isSymmetricOn_sum_comp (S : Set (Fin n → ℝ)) (f : ℝ → ℝ) :
    IsSymmetricOn S (fun x ↦ ∑ i, f (x i)) :=
  TauCeti.isPermInvariantOn_def.mpr fun x _ σ ↦ Equiv.sum_comp σ (fun i ↦ f (x i))

theorem isSymmetric_sum_comp (f : ℝ → ℝ) :
    IsSymmetric (fun x : Fin n → ℝ ↦ ∑ i, f (x i)) :=
  isSymmetricOn_univ_iff.mp (isSymmetricOn_sum_comp Set.univ f)

/-- A function `F : (Fin n → ℝ) → ℝ` is **coordinatewise monotone** on `S` if
`x ≤ y` coordinatewise implies `F x ≤ F y` for all `x, y ∈ S`. -/
def IsCoordMonotoneOn (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin n → ℝ⦄, x ∈ S → y ∈ S → x ≤ y → F x ≤ F y

theorem isCoordMonotoneOn_def : IsCoordMonotoneOn S F ↔
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ S → y ∈ S → x ≤ y → F x ≤ F y := by rw [IsCoordMonotoneOn]

@[simp, grind =] theorem isCoordMonotoneOn_iff : IsCoordMonotoneOn S F ↔
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ S → y ∈ S → x ≤ y → F x ≤ F y := isCoordMonotoneOn_def

theorem isCoordMonotoneOn_iff_monotoneOn : IsCoordMonotoneOn S F ↔ MonotoneOn F S :=
  ⟨fun h _ hx _ hy hxy ↦ isCoordMonotoneOn_def.mp h hx hy hxy, fun h _ _ hx hy hxy ↦ h hx hy hxy⟩

theorem IsCoordMonotoneOn.le_of_le (hF : IsCoordMonotoneOn S F) {x y : Fin n → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) : F x ≤ F y := isCoordMonotoneOn_def.mp hF hx hy hxy

/-- A function `F : (Fin n → ℝ) → ℝ` is **coordinatewise antitone** on `S` if
`x ≤ y` coordinatewise implies `F y ≤ F x` for all `x, y ∈ S`. -/
def IsCoordAntitoneOn (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin n → ℝ⦄, x ∈ S → y ∈ S → x ≤ y → F y ≤ F x

theorem isCoordAntitoneOn_def : IsCoordAntitoneOn S F ↔
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ S → y ∈ S → x ≤ y → F y ≤ F x := by rw [IsCoordAntitoneOn]

@[simp, grind =] theorem isCoordAntitoneOn_iff : IsCoordAntitoneOn S F ↔
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ S → y ∈ S → x ≤ y → F y ≤ F x := isCoordAntitoneOn_def

theorem isCoordAntitoneOn_iff_antitoneOn : IsCoordAntitoneOn S F ↔ AntitoneOn F S :=
  ⟨fun h _ hx _ hy hxy ↦ isCoordAntitoneOn_def.mp h hx hy hxy, fun h _ _ hx hy hxy ↦ h hx hy hxy⟩

theorem IsCoordAntitoneOn.le_of_le (hF : IsCoordAntitoneOn S F) {x y : Fin n → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) : F y ≤ F x := isCoordAntitoneOn_def.mp hF hx hy hxy

theorem isCoordMonotoneOn_neg_iff : IsCoordMonotoneOn S (-F) ↔ IsCoordAntitoneOn S F := by
  simp [isCoordMonotoneOn_iff, isCoordAntitoneOn_iff]

theorem isCoordAntitoneOn_neg_iff : IsCoordAntitoneOn S (-F) ↔ IsCoordMonotoneOn S F := by
  simp [isCoordMonotoneOn_iff, isCoordAntitoneOn_iff]

theorem IsCoordMonotoneOn.neg (hF : IsCoordMonotoneOn S F) : IsCoordAntitoneOn S (-F) :=
  isCoordAntitoneOn_neg_iff.mpr hF

theorem IsCoordAntitoneOn.neg (hF : IsCoordAntitoneOn S F) : IsCoordMonotoneOn S (-F) :=
  isCoordMonotoneOn_neg_iff.mpr hF

private lemma mem_pi_const_update {I : Set ℝ} {x : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ I) (i : Fin n) {t : ℝ} (ht : t ∈ I) :
    Function.update x i t ∈ Set.univ.pi fun _ : Fin n ↦ I := fun j _ ↦ by
  rcases eq_or_ne j i with rfl | hji
  · simpa using ht
  · simpa [Function.update_of_ne hji] using hx j (Set.mem_univ j)

/-- On `Set.univ.pi (fun _ ↦ I)`, coordinatewise monotonicity is equivalent to monotonicity along
single-coordinate updates. -/
theorem isCoordMonotoneOn_pi_const_iff_update (I : Set ℝ) :
    IsCoordMonotoneOn (Set.univ.pi fun _ : Fin n ↦ I) F ↔
      ∀ ⦃x : Fin n → ℝ⦄, x ∈ Set.univ.pi (fun _ : Fin n ↦ I) →
        ∀ (i : Fin n) {t : ℝ}, t ∈ I → x i ≤ t → F x ≤ F (Function.update x i t) := by
  classical
  refine ⟨fun hF x hx i t ht hxt ↦ hF.le_of_le hx (mem_pi_const_update hx i ht) (fun j ↦ ?_),
    fun hupd x y hx hy hxy ↦ ?_⟩
  · rcases eq_or_ne j i with rfl | hji <;> simp [Function.update_of_ne, *]
  · suffices ∀ s : Finset (Fin n),
        s.piecewise y x ∈ Set.univ.pi (fun _ : Fin n ↦ I) ∧ F x ≤ F (s.piecewise y x) by
      simpa using (this univ).2
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using hx, by simp⟩
    | @insert a s ha ih =>
      have haI : y a ∈ I := hy a (Set.mem_univ a)
      have hle : s.piecewise y x a ≤ y a := by
        rw [Finset.piecewise_eq_of_notMem _ _ _ ha]; exact hxy a
      have hmem : (insert a s).piecewise y x ∈ Set.univ.pi (fun _ : Fin n ↦ I) := by
        rw [Finset.piecewise_insert]; exact mem_pi_const_update ih.1 a haI
      refine ⟨hmem, ih.2.trans ?_⟩
      rw [Finset.piecewise_insert]; exact hupd ih.1 a haI hle

/-- On `Set.univ.pi (fun _ ↦ I)`, coordinatewise antitonicity is equivalent to antitonicity along
single-coordinate updates. -/
theorem isCoordAntitoneOn_pi_const_iff_update (I : Set ℝ) :
    IsCoordAntitoneOn (Set.univ.pi fun _ : Fin n ↦ I) F ↔
      ∀ ⦃x : Fin n → ℝ⦄, x ∈ Set.univ.pi (fun _ : Fin n ↦ I) →
        ∀ (i : Fin n) {t : ℝ}, t ∈ I → x i ≤ t → F (Function.update x i t) ≤ F x := by
  rw [← isCoordMonotoneOn_neg_iff, isCoordMonotoneOn_pi_const_iff_update]
  simp only [Pi.neg_apply, neg_le_neg_iff]

/-- Compatibility alias for `TauCeti.IsSchurConvexOn`. -/
abbrev IsSchurConvexOn (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsSchurConvexOn S F

theorem isSchurConvexOn_def : IsSchurConvexOn S F ↔
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ S → y ∈ S → MajorizedBy x y → F x ≤ F y := by
  change TauCeti.IsSchurConvexOn S F ↔ _
  rw [TauCeti.isSchurConvexOn_def]
  exact ⟨fun h _ _ hx hy hxy ↦ h hx hy hxy, fun h _ hx _ hy hxy ↦ h hx hy hxy⟩

@[grind =]
theorem isSchurConvexOn_iff : IsSchurConvexOn S F ↔
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ S → y ∈ S → MajorizedBy x y → F x ≤ F y :=
  isSchurConvexOn_def

/-- Compatibility alias for `TauCeti.IsSchurConvex`. -/
abbrev IsSchurConvex (F : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsSchurConvex F

theorem isSchurConvex_def :
    IsSchurConvex F ↔ ∀ ⦃x y : Fin n → ℝ⦄, MajorizedBy x y → F x ≤ F y :=
  TauCeti.isSchurConvex_def

@[grind =]
theorem isSchurConvex_iff :
    IsSchurConvex F ↔ ∀ ⦃x y : Fin n → ℝ⦄, MajorizedBy x y → F x ≤ F y :=
  isSchurConvex_def

theorem isSchurConvexOn_univ_iff : IsSchurConvexOn Set.univ F ↔ IsSchurConvex F :=
  TauCeti.isSchurConvex_iff_isSchurConvexOn_univ.symm

theorem IsSchurConvex.on (hF : IsSchurConvex F) (S : Set (Fin n → ℝ)) : IsSchurConvexOn S F :=
  TauCeti.IsSchurConvex.isSchurConvexOn hF S

theorem IsSchurConvexOn.le_of_majorizedBy (hF : IsSchurConvexOn S F) {x y : Fin n → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : MajorizedBy x y) : F x ≤ F y :=
  TauCeti.isSchurConvexOn_def.mp hF hx hy hxy

theorem IsSchurConvex.le_of_majorizedBy (hF : IsSchurConvex F) {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) : F x ≤ F y :=
  TauCeti.isSchurConvex_def.mp hF hxy

/-- Compatibility alias for `TauCeti.IsSchurConcaveOn`. -/
abbrev IsSchurConcaveOn (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsSchurConcaveOn S F

theorem isSchurConcaveOn_def : IsSchurConcaveOn S F ↔
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ S → y ∈ S → MajorizedBy x y → F y ≤ F x := by
  change TauCeti.IsSchurConcaveOn S F ↔ _
  rw [TauCeti.isSchurConcaveOn_def]
  exact ⟨fun h _ _ hx hy hxy ↦ h hx hy hxy, fun h _ hx _ hy hxy ↦ h hx hy hxy⟩

@[grind =]
theorem isSchurConcaveOn_iff : IsSchurConcaveOn S F ↔
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ S → y ∈ S → MajorizedBy x y → F y ≤ F x :=
  isSchurConcaveOn_def

/-- Compatibility alias for `TauCeti.IsSchurConcave`. -/
abbrev IsSchurConcave (F : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsSchurConcave F

theorem isSchurConcave_def :
    IsSchurConcave F ↔ ∀ ⦃x y : Fin n → ℝ⦄, MajorizedBy x y → F y ≤ F x :=
  TauCeti.isSchurConcave_def

@[grind =]
theorem isSchurConcave_iff :
    IsSchurConcave F ↔ ∀ ⦃x y : Fin n → ℝ⦄, MajorizedBy x y → F y ≤ F x :=
  isSchurConcave_def

theorem isSchurConcaveOn_univ_iff : IsSchurConcaveOn Set.univ F ↔ IsSchurConcave F :=
  TauCeti.isSchurConcave_iff_isSchurConcaveOn_univ.symm

theorem IsSchurConcave.on (hF : IsSchurConcave F) (S : Set (Fin n → ℝ)) : IsSchurConcaveOn S F :=
  TauCeti.IsSchurConcave.isSchurConcaveOn hF S

theorem IsSchurConcaveOn.le_of_majorizedBy (hF : IsSchurConcaveOn S F) {x y : Fin n → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : MajorizedBy x y) : F y ≤ F x :=
  TauCeti.isSchurConcaveOn_def.mp hF hx hy hxy

theorem IsSchurConcave.le_of_majorizedBy (hF : IsSchurConcave F) {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) : F y ≤ F x :=
  TauCeti.isSchurConcave_def.mp hF hxy

/-- Negation duality between Schur-concavity and Schur-convexity on `S`. -/
theorem isSchurConcaveOn_iff_neg : IsSchurConcaveOn S F ↔ IsSchurConvexOn S (-F) :=
  TauCeti.isSchurConcaveOn_iff_neg_isSchurConvexOn

theorem isSchurConvexOn_iff_neg : IsSchurConvexOn S F ↔ IsSchurConcaveOn S (-F) :=
  TauCeti.isSchurConvexOn_iff_neg_isSchurConcaveOn

theorem isSchurConcave_iff_neg : IsSchurConcave F ↔ IsSchurConvex (-F) :=
  TauCeti.isSchurConcave_iff_neg_isSchurConvex

theorem isSchurConvex_iff_neg : IsSchurConvex F ↔ IsSchurConcave (-F) :=
  TauCeti.isSchurConvex_iff_neg_isSchurConcave

theorem IsSchurConvexOn.neg (hF : IsSchurConvexOn S F) : IsSchurConcaveOn S (-F) :=
  TauCeti.IsSchurConvexOn.neg hF

theorem IsSchurConcaveOn.neg (hF : IsSchurConcaveOn S F) : IsSchurConvexOn S (-F) :=
  TauCeti.IsSchurConcaveOn.neg hF

theorem IsSchurConvex.neg (hF : IsSchurConvex F) : IsSchurConcave (-F) :=
  TauCeti.IsSchurConvex.neg hF

theorem IsSchurConcave.neg (hF : IsSchurConcave F) : IsSchurConvex (-F) :=
  TauCeti.IsSchurConcave.neg hF

/-- Every Schur-convex function on a permutation-invariant set is symmetric on that set. -/
theorem IsSchurConvexOn.isSymmetricOn (hS : IsPermInvariant S) (hF : IsSchurConvexOn S F) :
    IsSymmetricOn S F :=
  TauCeti.IsSchurConvexOn.isPermInvariantOn hF hS

/-- Every Schur-concave function on a permutation-invariant set is symmetric on that set. -/
theorem IsSchurConcaveOn.isSymmetricOn (hS : IsPermInvariant S) (hF : IsSchurConcaveOn S F) :
    IsSymmetricOn S F :=
  TauCeti.IsSchurConcaveOn.isPermInvariantOn hF hS

theorem IsSchurConvexOn.add (hF : IsSchurConvexOn S F) (hG : IsSchurConvexOn S G) :
    IsSchurConvexOn S (F + G) :=
  TauCeti.IsSchurConvexOn.add hF hG

theorem IsSchurConvexOn.smul (hF : IsSchurConvexOn S F) {c : ℝ} (hc : 0 ≤ c) :
    IsSchurConvexOn S (fun x ↦ c * F x) :=
  TauCeti.IsSchurConvexOn.smul hF hc

theorem IsSchurConvexOn.sup (hF : IsSchurConvexOn S F) (hG : IsSchurConvexOn S G) :
    IsSchurConvexOn S (F ⊔ G) :=
  isSchurConvexOn_def.mpr fun _ _ hx hy hxy ↦
    sup_le_sup (hF.le_of_majorizedBy hx hy hxy) (hG.le_of_majorizedBy hx hy hxy)

end Predicates

/-! ### 2. Convex permutation-invariant containment and Marshall–Olkin Proposition 3.C.2 -/

section MarshallOlkin3C2

variable {n : ℕ}

/-- **Convex permutation-invariant containment under majorization (Birkhoff–Rado):**
if `S ⊆ ℝⁿ` is convex and permutation-invariant, `y ∈ S`, and `x ≺ y`, then `x ∈ S`. -/
theorem IsPermInvariant.mem_of_majorizedBy {S : Set (Fin n → ℝ)}
    (hSconv : Convex ℝ S) (hSperm : IsPermInvariant S) {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hy : y ∈ S) : x ∈ S :=
  hxy.mem_of_convex_of_isSymmetricSet hSconv hSperm hy

/-- **Marshall–Olkin Proposition 3.C.2 (Symmetric convex implies Schur-convex):**
every symmetric convex function on a permutation-invariant convex set `S ⊆ ℝⁿ` is
Schur-convex on `S`. -/
theorem isSchurConvexOn_of_convexOn_of_isSymmetricOn {S : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} (hSperm : IsPermInvariant S) (hFconv : ConvexOn ℝ S F)
    (hFsymm : IsSymmetricOn S F) : IsSchurConvexOn S F :=
  hFconv.isSchurConvexOn_of_isPermInvariantOn hSperm hFsymm

/-- **Marshall–Olkin Proposition 3.C.2 (Dual form):** every symmetric concave function on a
permutation-invariant convex set `S ⊆ ℝⁿ` is Schur-concave on `S`. -/
theorem isSchurConcaveOn_of_concaveOn_of_isSymmetricOn {S : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} (hSperm : IsPermInvariant S) (hFconc : ConcaveOn ℝ S F)
    (hFsymm : IsSymmetricOn S F) : IsSchurConcaveOn S F :=
  hFconc.isSchurConcaveOn_of_isPermInvariantOn hSperm hFsymm

/-- Globally symmetric convex functions on `Fin n → ℝ` are globally Schur-convex. -/
theorem isSchurConvex_of_convexOn_of_isSymmetric {F : (Fin n → ℝ) → ℝ}
    (hFconv : ConvexOn ℝ Set.univ F) (hFsymm : IsSymmetric F) : IsSchurConvex F :=
  isSchurConvexOn_univ_iff.mp
    (hFconv.isSchurConvexOn_of_isPermInvariantOn isPermInvariant_univ (hFsymm.on Set.univ))

/-- Globally symmetric concave functions on `Fin n → ℝ` are globally Schur-concave. -/
theorem isSchurConcave_of_concaveOn_of_isSymmetric {F : (Fin n → ℝ) → ℝ}
    (hFconc : ConcaveOn ℝ Set.univ F) (hFsymm : IsSymmetric F) : IsSchurConcave F :=
  isSchurConcaveOn_univ_iff.mp
    (hFconc.isSchurConcaveOn_of_isPermInvariantOn isPermInvariant_univ (hFsymm.on Set.univ))

/-- Separable sums `x ↦ ∑ i, f (x i)` of a convex univariate function `f` on `I` are
Schur-convex on the box `Set.univ.pi (fun _ ↦ I)`. -/
theorem isSchurConvexOn_sum_comp {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    IsSchurConvexOn (Set.univ.pi fun _ : Fin n ↦ I) (fun x ↦ ∑ i, f (x i)) := by
  have hpi : (Set.univ.pi fun _ : Fin n ↦ I) = {x : Fin n → ℝ | ∀ i, x i ∈ I} := by
    ext x; simp
  rw [show IsSchurConvexOn (Set.univ.pi fun _ : Fin n ↦ I) (fun x ↦ ∑ i, f (x i)) =
      TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ i, x i ∈ I} (fun x ↦ ∑ i, f (x i)) by
    rw [hpi]]
  exact hf.isSchurConvexOn_sum

/-- Separable sums `x ↦ ∑ i, f (x i)` of a concave univariate function `f` on `I` are
Schur-concave on the box `Set.univ.pi (fun _ ↦ I)`. -/
theorem isSchurConcaveOn_sum_comp {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) :
    IsSchurConcaveOn (Set.univ.pi fun _ : Fin n ↦ I) (fun x ↦ ∑ i, f (x i)) := by
  have hpi : (Set.univ.pi fun _ : Fin n ↦ I) = {x : Fin n → ℝ | ∀ i, x i ∈ I} := by
    ext x; simp
  rw [show IsSchurConcaveOn (Set.univ.pi fun _ : Fin n ↦ I) (fun x ↦ ∑ i, f (x i)) =
      TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ i, x i ∈ I} (fun x ↦ ∑ i, f (x i)) by
    rw [hpi]]
  exact hf.isSchurConcaveOn_sum

end MarshallOlkin3C2

/-! ### 3. Marshall–Olkin Theorem 3.A.8 (Weak majorization) and pointwise suprema -/

section MarshallOlkin3A8

variable {n : ℕ}

/-- On monotone tuples, weak supermajorization `a ≺^w b` is equivalent to prefix-sum domination
`prefixSum k b ≤ prefixSum k a` for all `k`. -/
theorem weaklySupermajorizedBy_iff_prefixSum_le_of_monotone {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) :
    WeaklySupermajorizedBy a b ↔ ∀ k : ℕ, prefixSum k b ≤ prefixSum k a := by
  rw [weaklySupermajorizedBy_iff, incSort_eq_self_of_monotone ha, incSort_eq_self_of_monotone hb]

/-- Bridge from monotone prefix-sum domination to `WeaklySupermajorizedBy`. -/
theorem weaklySupermajorizedBy_of_monotone_of_prefixSum_le {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) (h : ∀ k : ℕ, prefixSum k b ≤ prefixSum k a) :
    WeaklySupermajorizedBy a b :=
  (weaklySupermajorizedBy_iff_prefixSum_le_of_monotone ha hb).mpr h

/-- Bounded-length prefix-sum bridge to `WeaklySupermajorizedBy` for monotone tuples. -/
theorem weaklySupermajorizedBy_of_monotone_of_prefixSum_le_of_le {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) (h : ∀ k : ℕ, k ≤ n → prefixSum k b ≤ prefixSum k a) :
    WeaklySupermajorizedBy a b :=
  weaklySupermajorizedBy_of_monotone_of_prefixSum_le ha hb fun k ↦ by
    rw [← prefixSum_min k b, ← prefixSum_min k a]; exact h (min k n) (min_le_right k n)

/-- Lower-interval `∑_{i ≤ k}` bridge to `WeaklySupermajorizedBy` for monotone tuples. -/
theorem weaklySupermajorizedBy_of_monotone_of_sum_Iic_le {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) (h : ∀ k : Fin n, ∑ i ∈ Iic k, b i ≤ ∑ i ∈ Iic k, a i) :
    WeaklySupermajorizedBy a b := by
  rw [weaklySupermajorizedBy_iff_forall_fin, incSort_eq_self_of_monotone ha,
    incSort_eq_self_of_monotone hb]; exact h

theorem weaklySubmajorizedBy_iff_prefixSum_le_of_antitone {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b) :
    WeaklySubmajorizedBy a b ↔ ∀ k : ℕ, prefixSum k a ≤ prefixSum k b := by
  rw [weaklySubmajorizedBy_iff, decSort_eq_self_of_antitone ha, decSort_eq_self_of_antitone hb]

/-- Bridge from antitone prefix-sum domination to `WeaklySubmajorizedBy`. -/
theorem weaklySubmajorizedBy_of_antitone_of_prefixSum_le {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b) (h : ∀ k : ℕ, prefixSum k a ≤ prefixSum k b) :
    WeaklySubmajorizedBy a b :=
  (weaklySubmajorizedBy_iff_prefixSum_le_of_antitone ha hb).mpr h

/-- Lower-interval `∑_{i ≤ k}` bridge to `WeaklySubmajorizedBy` for antitone tuples. -/
theorem weaklySubmajorizedBy_of_antitone_of_sum_Iic_le {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b) (h : ∀ k : Fin n, ∑ i ∈ Iic k, a i ≤ ∑ i ∈ Iic k, b i) :
    WeaklySubmajorizedBy a b := by
  rw [weaklySubmajorizedBy_iff_forall_fin, decSort_eq_self_of_antitone ha,
    decSort_eq_self_of_antitone hb]; exact h

/-- **Marshall–Olkin Theorem 3.A.8 on convex permutation-invariant sets (supermajorization).** -/
theorem IsSchurConvexOn.le_of_weaklySupermajorizedBy_of_convex {S : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} (hSconv : Convex ℝ S) (hSperm : IsPermInvariant S)
    (hFschur : IsSchurConvexOn S F) (hFanti : IsCoordAntitoneOn S F) {x y : Fin n → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : WeaklySupermajorizedBy x y) : F x ≤ F y :=
  TauCeti.IsSchurConvexOn.le_of_weaklySupermajorizedBy_of_antitoneOn hFschur
    (isCoordAntitoneOn_iff_antitoneOn.mp hFanti) hSconv hSperm hx hy hxy

/-- **Marshall–Olkin Theorem 3.A.8 on convex permutation-invariant sets (submajorization).** -/
theorem IsSchurConvexOn.le_of_weaklySubmajorizedBy_of_convex {S : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} (hSconv : Convex ℝ S) (hSperm : IsPermInvariant S)
    (hFschur : IsSchurConvexOn S F) (hFmono : IsCoordMonotoneOn S F) {x y : Fin n → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : WeaklySubmajorizedBy x y) : F x ≤ F y :=
  TauCeti.IsSchurConvexOn.le_of_weaklySubmajorizedBy hFschur
    (isCoordMonotoneOn_iff_monotoneOn.mp hFmono) hSconv hSperm hx hy hxy

/-- **Marshall–Olkin Theorem 3.A.8 (Schur-concave + coordinatewise monotone,
supermajorization).** -/
theorem IsSchurConcaveOn.le_of_weaklySupermajorizedBy_of_convex {S : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} (hSconv : Convex ℝ S) (hSperm : IsPermInvariant S)
    (hFconc : IsSchurConcaveOn S F) (hFmono : IsCoordMonotoneOn S F) {x y : Fin n → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : WeaklySupermajorizedBy x y) : F y ≤ F x :=
  TauCeti.IsSchurConcaveOn.le_of_weaklySupermajorizedBy hFconc
    (isCoordMonotoneOn_iff_monotoneOn.mp hFmono) hSconv hSperm hx hy hxy

/-- **Marshall–Olkin Theorem 3.A.8 (Schur-concave + coordinatewise antitone,
submajorization).** -/
theorem IsSchurConcaveOn.le_of_weaklySubmajorizedBy_of_convex {S : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} (hSconv : Convex ℝ S) (hSperm : IsPermInvariant S)
    (hFconc : IsSchurConcaveOn S F) (hFanti : IsCoordAntitoneOn S F) {x y : Fin n → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : WeaklySubmajorizedBy x y) : F y ≤ F x :=
  TauCeti.IsSchurConcaveOn.le_of_weaklySubmajorizedBy_of_antitoneOn hFconc
    (isCoordAntitoneOn_iff_antitoneOn.mp hFanti) hSconv hSperm hx hy hxy

/-- **Marshall–Olkin Theorem 3.A.8 on boxes `Set.univ.pi (fun _ ↦ I)` (supermajorization).** -/
theorem IsSchurConvexOn.le_of_weaklySupermajorizedBy {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hI : Convex ℝ I) (hFschur : IsSchurConvexOn (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFanti : IsCoordAntitoneOn (Set.univ.pi fun _ : Fin n ↦ I) F) {x y : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ I) (hy : y ∈ Set.univ.pi fun _ : Fin n ↦ I)
    (hxy : WeaklySupermajorizedBy x y) : F x ≤ F y :=
  hFschur.le_of_weaklySupermajorizedBy_of_convex (convex_pi fun _ _ ↦ hI)
    (isPermInvariant_pi_const I) hFanti hx hy hxy

/-- **Marshall–Olkin Theorem 3.A.8 on boxes `Set.univ.pi (fun _ ↦ I)` (submajorization).** -/
theorem IsSchurConvexOn.le_of_weaklySubmajorizedBy {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hI : Convex ℝ I) (hFschur : IsSchurConvexOn (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFmono : IsCoordMonotoneOn (Set.univ.pi fun _ : Fin n ↦ I) F) {x y : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ I) (hy : y ∈ Set.univ.pi fun _ : Fin n ↦ I)
    (hxy : WeaklySubmajorizedBy x y) : F x ≤ F y :=
  hFschur.le_of_weaklySubmajorizedBy_of_convex (convex_pi fun _ _ ↦ hI)
    (isPermInvariant_pi_const I) hFmono hx hy hxy

/-- **Marshall–Olkin Theorem 3.A.8 on boxes (Schur-concave, supermajorization).** -/
theorem IsSchurConcaveOn.le_of_weaklySupermajorizedBy {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hI : Convex ℝ I) (hFconc : IsSchurConcaveOn (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFmono : IsCoordMonotoneOn (Set.univ.pi fun _ : Fin n ↦ I) F) {x y : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ I) (hy : y ∈ Set.univ.pi fun _ : Fin n ↦ I)
    (hxy : WeaklySupermajorizedBy x y) : F y ≤ F x :=
  hFconc.le_of_weaklySupermajorizedBy_of_convex (convex_pi fun _ _ ↦ hI)
    (isPermInvariant_pi_const I) hFmono hx hy hxy

/-- **Marshall–Olkin Theorem 3.A.8 on boxes (Schur-concave, submajorization).** -/
theorem IsSchurConcaveOn.le_of_weaklySubmajorizedBy {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hI : Convex ℝ I) (hFconc : IsSchurConcaveOn (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFanti : IsCoordAntitoneOn (Set.univ.pi fun _ : Fin n ↦ I) F) {x y : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ I) (hy : y ∈ Set.univ.pi fun _ : Fin n ↦ I)
    (hxy : WeaklySubmajorizedBy x y) : F y ≤ F x :=
  hFconc.le_of_weaklySubmajorizedBy_of_convex (convex_pi fun _ _ ↦ hI)
    (isPermInvariant_pi_const I) hFanti hx hy hxy

private lemma univ_pi_const_eq (I : Set ℝ) :
    (Set.univ.pi fun _ : Fin n ↦ I) = {x : Fin n → ℝ | ∀ i, x i ∈ I} := by ext x; simp

/-- Set-comprehension box version of `IsSchurConvexOn.le_of_weaklySupermajorizedBy`. -/
theorem IsSchurConvexOn.le_of_weaklySupermajorizedBy_setOf {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hI : Convex ℝ I) (hFschur : IsSchurConvexOn {x : Fin n → ℝ | ∀ i, x i ∈ I} F)
    (hFanti : IsCoordAntitoneOn {x : Fin n → ℝ | ∀ i, x i ∈ I} F) {x y : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hxy : WeaklySupermajorizedBy x y) : F x ≤ F y := by
  rw [← univ_pi_const_eq] at hFschur hFanti
  exact hFschur.le_of_weaklySupermajorizedBy hI hFanti (fun i _ ↦ hx i) (fun i _ ↦ hy i) hxy

/-- Set-comprehension box version of `IsSchurConvexOn.le_of_weaklySubmajorizedBy`. -/
theorem IsSchurConvexOn.le_of_weaklySubmajorizedBy_setOf {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hI : Convex ℝ I) (hFschur : IsSchurConvexOn {x : Fin n → ℝ | ∀ i, x i ∈ I} F)
    (hFmono : IsCoordMonotoneOn {x : Fin n → ℝ | ∀ i, x i ∈ I} F) {x y : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hxy : WeaklySubmajorizedBy x y) : F x ≤ F y := by
  rw [← univ_pi_const_eq] at hFschur hFmono
  exact hFschur.le_of_weaklySubmajorizedBy hI hFmono (fun i _ ↦ hx i) (fun i _ ↦ hy i) hxy

theorem IsSchurConvex.le_of_weaklySupermajorizedBy {F : (Fin n → ℝ) → ℝ}
    (hFschur : IsSchurConvex F) (hFanti : Antitone F) {x y : Fin n → ℝ}
    (hxy : WeaklySupermajorizedBy x y) : F x ≤ F y :=
  (hFschur.on Set.univ).le_of_weaklySupermajorizedBy_of_convex convex_univ isPermInvariant_univ
    (isCoordAntitoneOn_iff_antitoneOn.mpr (hFanti.antitoneOn Set.univ))
    (Set.mem_univ x) (Set.mem_univ y) hxy

theorem IsSchurConvex.le_of_weaklySubmajorizedBy {F : (Fin n → ℝ) → ℝ}
    (hFschur : IsSchurConvex F) (hFmono : Monotone F) {x y : Fin n → ℝ}
    (hxy : WeaklySubmajorizedBy x y) : F x ≤ F y :=
  (hFschur.on Set.univ).le_of_weaklySubmajorizedBy_of_convex convex_univ isPermInvariant_univ
    (isCoordMonotoneOn_iff_monotoneOn.mpr (hFmono.monotoneOn Set.univ))
    (Set.mem_univ x) (Set.mem_univ y) hxy

end MarshallOlkin3A8

end Convex

section ConvexOnWeakComparison

open Convex

variable {n : ℕ}

namespace ConvexOn

/-- **Symmetric convex coordinatewise-antitone weak-supermajorization comparison** on boxes. -/
theorem le_of_weaklySupermajorizedBy {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hFconv : ConvexOn ℝ (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFsymm : IsSymmetricOn (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFanti : IsCoordAntitoneOn (Set.univ.pi fun _ : Fin n ↦ I) F) {x y : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ I) (hy : y ∈ Set.univ.pi fun _ : Fin n ↦ I)
    (hxy : WeaklySupermajorizedBy x y) : F x ≤ F y :=
  (isSchurConvexOn_of_convexOn_of_isSymmetricOn (isPermInvariant_pi_const I) hFconv
    hFsymm).le_of_weaklySupermajorizedBy_of_convex hFconv.1 (isPermInvariant_pi_const I) hFanti
    hx hy hxy

/-- Set-comprehension box version of `ConvexOn.le_of_weaklySupermajorizedBy`. -/
theorem le_of_weaklySupermajorizedBy_setOf {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hFconv : ConvexOn ℝ {x : Fin n → ℝ | ∀ i, x i ∈ I} F)
    (hFsymm : IsSymmetricOn {x : Fin n → ℝ | ∀ i, x i ∈ I} F)
    (hFanti : IsCoordAntitoneOn {x : Fin n → ℝ | ∀ i, x i ∈ I} F) {x y : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hxy : WeaklySupermajorizedBy x y) : F x ≤ F y := by
  have hpi : {x : Fin n → ℝ | ∀ i, x i ∈ I} = Set.univ.pi fun _ : Fin n ↦ I := by
    ext x; simp
  rw [hpi] at hFconv hFsymm hFanti
  exact hFconv.le_of_weaklySupermajorizedBy hFsymm hFanti (fun i _ ↦ hx i) (fun i _ ↦ hy i) hxy

/-- Direct monotone partial-sum form of `ConvexOn.le_of_weaklySupermajorizedBy`. -/
theorem le_of_weaklySupermajorizedBy_of_monotone {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hFconv : ConvexOn ℝ (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFsymm : IsSymmetricOn (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFanti : IsCoordAntitoneOn (Set.univ.pi fun _ : Fin n ↦ I) F) {a b : Fin n → ℝ}
    (ha_mem : a ∈ Set.univ.pi fun _ : Fin n ↦ I) (hb_mem : b ∈ Set.univ.pi fun _ : Fin n ↦ I)
    (ha : Monotone a) (hb : Monotone b) (hsum : ∀ k : ℕ, k ≤ n → prefixSum k b ≤ prefixSum k a) :
    F a ≤ F b :=
  hFconv.le_of_weaklySupermajorizedBy hFsymm hFanti ha_mem hb_mem
    (weaklySupermajorizedBy_of_monotone_of_prefixSum_le_of_le ha hb hsum)

/-- **Symmetric convex coordinatewise-monotone weak-submajorization comparison** on boxes. -/
theorem le_of_weaklySubmajorizedBy {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hFconv : ConvexOn ℝ (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFsymm : IsSymmetricOn (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFmono : IsCoordMonotoneOn (Set.univ.pi fun _ : Fin n ↦ I) F) {x y : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ I) (hy : y ∈ Set.univ.pi fun _ : Fin n ↦ I)
    (hxy : WeaklySubmajorizedBy x y) : F x ≤ F y :=
  (isSchurConvexOn_of_convexOn_of_isSymmetricOn (isPermInvariant_pi_const I) hFconv
    hFsymm).le_of_weaklySubmajorizedBy_of_convex hFconv.1 (isPermInvariant_pi_const I) hFmono
    hx hy hxy

end ConvexOn

namespace ConcaveOn

/-- **Symmetric concave coordinatewise-monotone weak-supermajorization comparison** on boxes. -/
theorem le_of_weaklySupermajorizedBy {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hFconc : ConcaveOn ℝ (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFsymm : IsSymmetricOn (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFmono : IsCoordMonotoneOn (Set.univ.pi fun _ : Fin n ↦ I) F) {x y : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ I) (hy : y ∈ Set.univ.pi fun _ : Fin n ↦ I)
    (hxy : WeaklySupermajorizedBy x y) : F y ≤ F x :=
  neg_le_neg_iff.mp (hFconc.neg.le_of_weaklySupermajorizedBy hFsymm.neg hFmono.neg hx hy hxy)

/-- **Symmetric concave coordinatewise-antitone weak-submajorization comparison** on boxes. -/
theorem le_of_weaklySubmajorizedBy {I : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    (hFconc : ConcaveOn ℝ (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFsymm : IsSymmetricOn (Set.univ.pi fun _ : Fin n ↦ I) F)
    (hFanti : IsCoordAntitoneOn (Set.univ.pi fun _ : Fin n ↦ I) F) {x y : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ I) (hy : y ∈ Set.univ.pi fun _ : Fin n ↦ I)
    (hxy : WeaklySubmajorizedBy x y) : F y ≤ F x :=
  neg_le_neg_iff.mp (hFconc.neg.le_of_weaklySubmajorizedBy hFsymm.neg hFanti.neg hx hy hxy)

end ConcaveOn

end ConvexOnWeakComparison

namespace Convex

section MarshallOlkin3A8

variable {n : ℕ}

section Suprema

variable {ι : Type*} {S : Set (Fin n → ℝ)} {s : Finset ι} {f : ι → (Fin n → ℝ) → ℝ}

/-- Pointwise finite maximum `s.sup'` of convex functions is convex. -/
theorem convexOn_finset_sup' (hne : s.Nonempty) (hf : ∀ j ∈ s, ConvexOn ℝ S (f j)) :
    ConvexOn ℝ S (fun x ↦ s.sup' hne (fun j ↦ f j x)) := by
  have ⟨j₀, hj₀⟩ := hne
  refine ⟨(hf j₀ hj₀).1, fun x hx y hy a b ha hb hab ↦ Finset.sup'_le hne _ fun j hj ↦ ?_⟩
  have h1 := (hf j hj).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ f k x) hj) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ f k y) hj) hb))

theorem isSymmetricOn_finset_sup' (hne : s.Nonempty) (hf : ∀ j ∈ s, IsSymmetricOn S (f j)) :
    IsSymmetricOn S (fun x ↦ s.sup' hne (fun j ↦ f j x)) :=
  isSymmetricOn_def.mpr fun x hx σ ↦ le_antisymm
    (Finset.sup'_le hne _ fun j hj ↦ by
      rw [(hf j hj).comp_perm hx σ]; exact Finset.le_sup' (fun k ↦ f k x) hj)
    (Finset.sup'_le hne _ fun j hj ↦ by
      rw [← (hf j hj).comp_perm hx σ]; exact Finset.le_sup' (fun k ↦ f k (x ∘ σ)) hj)

/-- Pointwise finite maximum `s.sup'` over a permutation-closed family is symmetric on `S`. -/
theorem isSymmetricOn_finset_sup'_of_perm (hne : s.Nonempty) (hS : IsPermInvariant S)
    (hperm : ∀ ⦃x : Fin n → ℝ⦄, x ∈ S → ∀ σ : Equiv.Perm (Fin n), ∀ j ∈ s,
      ∃ k ∈ s, f j (x ∘ σ) ≤ f k x) :
    IsSymmetricOn S (fun x ↦ s.sup' hne (fun j ↦ f j x)) :=
  isSymmetricOn_def.mpr fun x hx σ ↦ le_antisymm
    (Finset.sup'_le hne _ fun j hj ↦ by
      obtain ⟨k, hks, hjk⟩ := hperm hx σ j hj; exact hjk.trans (Finset.le_sup' (fun l ↦ f l x) hks))
    (Finset.sup'_le hne _ fun j hj ↦ by
      obtain ⟨k, hks, hjk⟩ := hperm (hS.comp_perm hx σ) σ⁻¹ j hj
      have heq : (x ∘ σ) ∘ ⇑σ⁻¹ = x := by ext i; simp
      rw [heq] at hjk; exact hjk.trans (Finset.le_sup' (fun l ↦ f l (x ∘ σ)) hks))

theorem isCoordAntitoneOn_finset_sup' (hne : s.Nonempty)
    (hf : ∀ j ∈ s, IsCoordAntitoneOn S (f j)) :
    IsCoordAntitoneOn S (fun x ↦ s.sup' hne (fun j ↦ f j x)) :=
  isCoordAntitoneOn_def.mpr fun _ _ hx hy hxy ↦ Finset.sup'_le hne _ fun j hj ↦
    ((hf j hj).le_of_le hx hy hxy).trans (Finset.le_sup' (fun k ↦ f k _) hj)

theorem isCoordMonotoneOn_finset_sup' (hne : s.Nonempty)
    (hf : ∀ j ∈ s, IsCoordMonotoneOn S (f j)) :
    IsCoordMonotoneOn S (fun x ↦ s.sup' hne (fun j ↦ f j x)) :=
  isCoordMonotoneOn_def.mpr fun _ _ hx hy hxy ↦ Finset.sup'_le hne _ fun j hj ↦
    ((hf j hj).le_of_le hx hy hxy).trans (Finset.le_sup' (fun k ↦ f k _) hj)

/-- Pointwise finite maximum `s.sup'` of Schur-convex functions is Schur-convex. -/
theorem isSchurConvexOn_finset_sup' (hne : s.Nonempty) (hf : ∀ j ∈ s, IsSchurConvexOn S (f j)) :
    IsSchurConvexOn S (fun x ↦ s.sup' hne (fun j ↦ f j x)) :=
  isSchurConvexOn_def.mpr fun _ _ hx hy hxy ↦ Finset.sup'_le hne _ fun j hj ↦
    ((hf j hj).le_of_majorizedBy hx hy hxy).trans (Finset.le_sup' (fun k ↦ f k _) hj)

theorem isSchurConcaveOn_finset_inf' (hne : s.Nonempty) (hf : ∀ j ∈ s, IsSchurConcaveOn S (f j)) :
    IsSchurConcaveOn S (fun x ↦ s.inf' hne (fun j ↦ f j x)) :=
  isSchurConcaveOn_def.mpr fun _ _ hx hy hxy ↦ Finset.le_inf' hne _ fun j hj ↦
    (Finset.inf'_le (fun k ↦ f k _) hj).trans ((hf j hj).le_of_majorizedBy hx hy hxy)

/-- Pointwise finite maximum `s.sup'` of a permutation-closed family of convex functions is
Schur-convex on `S`. -/
theorem isSchurConvexOn_finset_sup'_of_convexOn (hne : s.Nonempty) (hS : IsPermInvariant S)
    (hconv : ∀ j ∈ s, ConvexOn ℝ S (f j))
    (hperm : ∀ ⦃x : Fin n → ℝ⦄, x ∈ S → ∀ σ : Equiv.Perm (Fin n), ∀ j ∈ s,
      ∃ k ∈ s, f j (x ∘ σ) ≤ f k x) :
    IsSchurConvexOn S (fun x ↦ s.sup' hne (fun j ↦ f j x)) :=
  isSchurConvexOn_of_convexOn_of_isSymmetricOn hS
    (convexOn_finset_sup' hne hconv) (isSymmetricOn_finset_sup'_of_perm hne hS hperm)

/-- Pointwise supremum `⨆ j, f j x` of a bounded-above family of convex functions is convex. -/
theorem convexOn_iSup [Nonempty ι] (hbdd : ∀ x ∈ S, BddAbove (Set.range fun j ↦ f j x))
    (hf : ∀ j : ι, ConvexOn ℝ S (f j)) : ConvexOn ℝ S (fun x ↦ ⨆ j, f j x) := by
  refine ⟨(hf (Classical.arbitrary ι)).1, fun x hx y hy a b ha hb hab ↦ ciSup_le fun j ↦ ?_⟩
  have h1 := (hf j).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd x hx) j) ha)
    (mul_le_mul_of_nonneg_left (le_ciSup (hbdd y hy) j) hb))

theorem isSymmetricOn_iSup [Nonempty ι] (hbdd : ∀ x ∈ S, BddAbove (Set.range fun j ↦ f j x))
    (hS : IsPermInvariant S) (hf : ∀ j : ι, IsSymmetricOn S (f j)) :
    IsSymmetricOn S (fun x ↦ ⨆ j, f j x) :=
  isSymmetricOn_def.mpr fun x hx σ ↦ le_antisymm
    (ciSup_le fun j ↦ by rw [(hf j).comp_perm hx σ]; exact le_ciSup (hbdd x hx) j)
    (ciSup_le fun j ↦ by
      rw [← (hf j).comp_perm hx σ]; exact le_ciSup (hbdd (x ∘ σ) (hS.comp_perm hx σ)) j)

/-- Pointwise supremum `⨆ j, f j x` over a bounded-above permutation-closed family is symmetric
on `S`. -/
theorem isSymmetricOn_iSup_of_perm [Nonempty ι]
    (hbdd : ∀ x ∈ S, BddAbove (Set.range fun j ↦ f j x)) (hS : IsPermInvariant S)
    (hperm : ∀ ⦃x : Fin n → ℝ⦄, x ∈ S → ∀ σ : Equiv.Perm (Fin n), ∀ j : ι,
      ∃ k : ι, f j (x ∘ σ) ≤ f k x) :
    IsSymmetricOn S (fun x ↦ ⨆ j, f j x) :=
  isSymmetricOn_def.mpr fun x hx σ ↦ le_antisymm
    (ciSup_le fun j ↦ by obtain ⟨k, hjk⟩ := hperm hx σ j; exact hjk.trans (le_ciSup (hbdd x hx) k))
    (ciSup_le fun j ↦ by
      obtain ⟨k, hjk⟩ := hperm (hS.comp_perm hx σ) σ⁻¹ j
      have heq : (x ∘ σ) ∘ ⇑σ⁻¹ = x := by ext i; simp
      rw [heq] at hjk; exact hjk.trans (le_ciSup (hbdd (x ∘ σ) (hS.comp_perm hx σ)) k))

theorem isCoordAntitoneOn_iSup [Nonempty ι] (hbdd : ∀ x ∈ S, BddAbove (Set.range fun j ↦ f j x))
    (hf : ∀ j : ι, IsCoordAntitoneOn S (f j)) : IsCoordAntitoneOn S (fun x ↦ ⨆ j, f j x) :=
  isCoordAntitoneOn_def.mpr fun x _ hx hy hxy ↦
    ciSup_le fun j ↦ ((hf j).le_of_le hx hy hxy).trans (le_ciSup (hbdd x hx) j)

theorem isCoordMonotoneOn_iSup [Nonempty ι] (hbdd : ∀ x ∈ S, BddAbove (Set.range fun j ↦ f j x))
    (hf : ∀ j : ι, IsCoordMonotoneOn S (f j)) : IsCoordMonotoneOn S (fun x ↦ ⨆ j, f j x) :=
  isCoordMonotoneOn_def.mpr fun _ y hx hy hxy ↦
    ciSup_le fun j ↦ ((hf j).le_of_le hx hy hxy).trans (le_ciSup (hbdd y hy) j)

/-- Pointwise supremum `⨆ j, f j x` of bounded-above Schur-convex functions is Schur-convex. -/
theorem isSchurConvexOn_iSup [Nonempty ι] (hbdd : ∀ x ∈ S, BddAbove (Set.range fun j ↦ f j x))
    (hf : ∀ j : ι, IsSchurConvexOn S (f j)) : IsSchurConvexOn S (fun x ↦ ⨆ j, f j x) :=
  isSchurConvexOn_def.mpr fun _ y hx hy hxy ↦
    ciSup_le fun j ↦ ((hf j).le_of_majorizedBy hx hy hxy).trans (le_ciSup (hbdd y hy) j)

/-- Finite-index specialization of `isSchurConvexOn_iSup`. -/
theorem isSchurConvexOn_iSup_of_finite [Nonempty ι] [Finite ι]
    (hf : ∀ j : ι, IsSchurConvexOn S (f j)) : IsSchurConvexOn S (fun x ↦ ⨆ j, f j x) :=
  isSchurConvexOn_iSup (fun _ _ ↦ (Set.finite_range _).bddAbove) hf

theorem isSchurConcaveOn_iInf [Nonempty ι] (hbdd : ∀ x ∈ S, BddBelow (Set.range fun j ↦ f j x))
    (hf : ∀ j : ι, IsSchurConcaveOn S (f j)) : IsSchurConcaveOn S (fun x ↦ ⨅ j, f j x) :=
  isSchurConcaveOn_def.mpr fun _ y hx hy hxy ↦
    le_ciInf fun j ↦ (ciInf_le (hbdd y hy) j).trans ((hf j).le_of_majorizedBy hx hy hxy)

/-- Pointwise supremum `⨆ j, f j x` of a bounded-above permutation-closed family of convex
functions is Schur-convex on `S`. -/
theorem isSchurConvexOn_iSup_of_convexOn [Nonempty ι]
    (hbdd : ∀ x ∈ S, BddAbove (Set.range fun j ↦ f j x)) (hS : IsPermInvariant S)
    (hconv : ∀ j : ι, ConvexOn ℝ S (f j))
    (hperm : ∀ ⦃x : Fin n → ℝ⦄, x ∈ S → ∀ σ : Equiv.Perm (Fin n), ∀ j : ι,
      ∃ k : ι, f j (x ∘ σ) ≤ f k x) :
    IsSchurConvexOn S (fun x ↦ ⨆ j, f j x) :=
  isSchurConvexOn_of_convexOn_of_isSymmetricOn hS
    (convexOn_iSup hbdd hconv) (isSymmetricOn_iSup_of_perm hbdd hS hperm)

end Suprema

end MarshallOlkin3A8

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive witness:** the Euclidean squared norm `x ↦ ∑ i, x i ^ 2` is globally Schur-convex on
`Fin n → ℝ` for every dimension `n`. -/
theorem sum_sq_isSchurConvex {n : ℕ} : IsSchurConvex (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) := by
  have hsq : ConvexOn ℝ (Set.univ : Set ℝ) (fun t : ℝ ↦ t ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hdiff : a • x ^ 2 + b • y ^ 2 - (a • x + b • y) ^ 2 = a * b * (x - y) ^ 2 := by
      simp only [smul_eq_mul]
      calc
        a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hpi := isSchurConvexOn_sum_comp (n := n) hsq
  rw [show (Set.univ.pi fun _ : Fin n ↦ (Set.univ : Set ℝ)) = Set.univ by ext; simp] at hpi
  exact isSchurConvexOn_univ_iff.mp hpi

/-- Active strict-inequality witness for `sum_sq_isSchurConvex` on `Fin 2`:
`![1, 1] ≺ ![0, 2]` with `1² + 1² < 0² + 2²`. -/
theorem sum_sq_strict_fin2 :
    MajorizedBy ![1, 1] ![0, 2] ∧
      ∑ i : Fin 2, (![(1 : ℝ), 1] i) ^ 2 < ∑ i : Fin 2, (![(0 : ℝ), 2] i) ^ 2 := by
  refine ⟨by rw [majorizedBy_fin2_iff]; norm_num, ?_⟩
  simp [Fin.sum_univ_two]; norm_num

/-- **Positive benchmark on `(0, ∞)^n`:** `x ↦ ∑ i, (x i)⁻¹` is Schur-convex on `(0, ∞)^n`. -/
theorem sum_inv_isSchurConvexOn_Ioi {n : ℕ} :
    IsSchurConvexOn (Set.univ.pi fun _ : Fin n ↦ Set.Ioi (0 : ℝ)) (fun x ↦ ∑ i, (x i)⁻¹) := by
  have hinv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t⁻¹) := by
    refine ⟨convex_Ioi 0, fun x (hx : 0 < x) y (hy : 0 < y) a b ha hb hab ↦ ?_⟩
    have hpos : 0 < a * x + b * y := by
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; simpa [hab] using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
    simp only [smul_eq_mul, inv_eq_one_div]
    rw [div_le_iff₀ hpos]
    have hmul : (a * (1 / x) + b * (1 / y)) * (a * x + b * y) =
        a ^ 2 + b ^ 2 + a * b * (x / y + y / x) := by field_simp; ring
    have hxy : 2 ≤ x / y + y / x := by
      have h0 : 0 ≤ (x - y) ^ 2 / (x * y) := div_nonneg (sq_nonneg _) (mul_pos hx hy).le
      linarith [show x / y + y / x - 2 = (x - y) ^ 2 / (x * y) by field_simp; ring]
    have hprod : (a + b) ^ 2 ≤ a ^ 2 + b ^ 2 + a * b * (x / y + y / x) := by
      nlinarith [mul_nonneg ha hb]
    linarith [show (a + b) ^ 2 = 1 by rw [hab, one_pow]]
  exact isSchurConvexOn_sum_comp hinv

/-- **Positive benchmark for Marshall–Olkin Theorem 3.A.8 on `(0, ∞)^n`:**
`x ≺^w y` on `(0, ∞)^n` implies `∑ i, (x i)⁻¹ ≤ ∑ i, (y i)⁻¹`. -/
theorem sum_inv_le_of_weaklySupermajorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
    (hy : y ∈ Set.univ.pi fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
    (hxy : WeaklySupermajorizedBy x y) :
    ∑ i, (x i)⁻¹ ≤ ∑ i, (y i)⁻¹ := by
  have hanti : IsCoordAntitoneOn (Set.univ.pi fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
      (fun z ↦ ∑ i, (z i)⁻¹) :=
    isCoordAntitoneOn_def.mpr fun u v hu _ huv ↦
      sum_le_sum fun i _ ↦ inv_anti₀ (hu i (Set.mem_univ i)) (huv i)
  exact sum_inv_isSchurConvexOn_Ioi.le_of_weaklySupermajorizedBy (convex_Ioi 0) hanti hx hy hxy

/-- **Sharpness 1 (Symmetry alone fails Schur-convexity):**
`F x = -(∑ i, x i ^ 2)` is symmetric on `Fin 2 → ℝ` yet not Schur-convex. -/
theorem exists_isSymmetric_not_isSchurConvex_fin2 :
    ∃ F : (Fin 2 → ℝ) → ℝ, IsSymmetric F ∧ ¬ IsSchurConvex F := by
  refine ⟨fun x ↦ -(∑ i : Fin 2, x i ^ 2),
    isSymmetricOn_univ_iff.mp ((isSymmetric_sum_comp (fun t : ℝ ↦ t ^ 2)).on Set.univ).neg,
    fun h ↦ ?_⟩
  linarith [h.le_of_majorizedBy sum_sq_strict_fin2.1, sum_sq_strict_fin2.2]

/-- **Sharpness 2 (Convexity alone fails Schur-convexity):**
the first-coordinate projection `F x = x 0` is convex on `Fin 2 → ℝ` yet not Schur-convex. -/
theorem exists_convexOn_not_isSchurConvex_fin2 :
    ∃ F : (Fin 2 → ℝ) → ℝ, ConvexOn ℝ Set.univ F ∧ ¬ IsSchurConvex F := by
  refine ⟨fun x ↦ x 0, ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩, fun h ↦ ?_⟩
  have hmaj : MajorizedBy ![1, 1] ![0, 2] := by rw [majorizedBy_fin2_iff]; norm_num
  have hle := h.le_of_majorizedBy hmaj
  norm_num at hle

/-- **Sharpness 3 (Dropping coordinatewise antitonicity breaks Theorem 3.A.8 on `(0, ∞)²`):**
`F x = x 0 ^ 2 + x 1 ^ 2` is convex, symmetric, and Schur-convex on `(0, ∞)²`, yet
`![2, 2] ≺^w ![1, 1]` with `F ![1, 1] < F ![2, 2]`. -/
theorem exists_isSchurConvex_not_le_of_weaklySupermajorizedBy_fin2 :
    ∃ F : (Fin 2 → ℝ) → ℝ,
      IsSchurConvexOn (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)) F ∧
      ∃ x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
        ∃ y ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
          WeaklySupermajorizedBy x y ∧ F y < F x :=
  ⟨fun x ↦ ∑ i : Fin 2, x i ^ 2, sum_sq_isSchurConvex.on _,
    ![2, 2], fun i _ ↦ by fin_cases i <;> norm_num,
    ![1, 1], fun i _ ↦ by fin_cases i <;> norm_num,
    by rw [weaklySupermajorizedBy_fin2_iff]; norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- **Sharpness 4 (Dropping convexity of `I` breaks Theorem 3.A.8 on `I²`):**
for `I = {1, 3, 4}`, there exists a Schur-convex and coordinatewise antitone function on `I²`
such that `![3, 3] ≺^w ![1, 4]` yet `F ![1, 4] < F ![3, 3]`. -/
theorem exists_nonconvex_box_not_le_of_weaklySupermajorizedBy_fin2 :
    ∃ (I : Set ℝ) (F : (Fin 2 → ℝ) → ℝ),
      IsSchurConvexOn (Set.univ.pi fun _ : Fin 2 ↦ I) F ∧
      IsCoordAntitoneOn (Set.univ.pi fun _ : Fin 2 ↦ I) F ∧
      ∃ x ∈ Set.univ.pi (fun _ : Fin 2 ↦ I),
        ∃ y ∈ Set.univ.pi (fun _ : Fin 2 ↦ I),
          WeaklySupermajorizedBy x y ∧ F y < F x := by
  let I : Set ℝ := {1, 3, 4}
  let S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ I
  let F : (Fin 2 → ℝ) → ℝ := fun z ↦
    if z 0 + z 1 ≤ 4 then 2 else if z 0 + z 1 = 6 then 1 else 0
  have hmem : ∀ z ∈ S, (z 0 = 1 ∨ z 0 = 3 ∨ z 0 = 4) ∧ (z 1 = 1 ∨ z 1 = 3 ∨ z 1 = 4) :=
    fun z hz ↦ ⟨hz 0 (Set.mem_univ 0), hz 1 (Set.mem_univ 1)⟩
  refine ⟨I, F, ?_, ?_, ![3, 3], fun i _ ↦ by fin_cases i <;> simp [I],
    ![1, 4], fun i _ ↦ by fin_cases i <;> simp [I],
    by rw [weaklySupermajorizedBy_fin2_iff]; norm_num, by simp [F]; norm_num⟩
  · refine isSchurConvexOn_def.mpr fun u v _ _ huv ↦ ?_
    have hsum : u 0 + u 1 = v 0 + v 1 := by simpa [Fin.sum_univ_two] using huv.sum_eq
    simp only [F, hsum, le_rfl]
  · refine isCoordAntitoneOn_def.mpr fun u v hu hv huv ↦ ?_
    have hsum_le : u 0 + u 1 ≤ v 0 + v 1 := add_le_add (huv 0) (huv 1)
    by_cases hv4 : v 0 + v 1 ≤ 4
    · have hu4 : u 0 + u 1 ≤ 4 := hsum_le.trans hv4
      simp [F, hv4, hu4]
    · by_cases hv6 : v 0 + v 1 = 6
      · have hv3 : v 0 = 3 ∧ v 1 = 3 := by
          rcases hmem v hv with ⟨h0 | h0 | h0, h1 | h1 | h1⟩ <;>
            simp only [h0, h1] at hv6 <;> norm_num at hv6; exact ⟨h0, h1⟩
        rcases le_or_gt (u 0 + u 1) 4 with hu4 | hu4
        · simp [F, hv6, hu4]; norm_num
        · have hu_eq : u 0 + u 1 = 6 := by
            rcases hmem u hu with ⟨h0 | h0 | h0, h1 | h1 | h1⟩ <;>
              linarith [huv 0, huv 1, hv3.1, hv3.2]
          simp [F, hv6, hu_eq]
      · have hFnonneg : 0 ≤ F u := by dsimp only [F]; split_ifs <;> norm_num
        simpa [F, hv4, hv6] using hFnonneg

end Witnesses

end Convex
