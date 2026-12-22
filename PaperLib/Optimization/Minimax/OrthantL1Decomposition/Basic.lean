/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Defs.Basic

import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Sign-Orthant Partitions and Exact $\ell_1$ Decompositions

Reusable optimization infrastructure for partitioning arbitrary feasible sets `S : Set E` along the
coordinate sign orthants of a map `r : E → J → ℝ`, linearizing the finite-dimensional $\ell_1$
norm on each sign-orthant region and its topological closure, and attaining exact supremum
decompositions:

1. **Sign support vectors and sign maps**: `PaperLib.Optimization.signSupport`,
   `PaperLib.Optimization.signVecOf`, and finiteness of `signSupport J` for `[Finite J]`
   (`PaperLib.Optimization.finite_signSupport`).
2. **Finite-dimensional $\ell_1$ norm**: `PaperLib.Optimization.l1Norm`, nonnegativity,
   zero/negation invariance, continuity (`PaperLib.Optimization.continuous_l1Norm`), and
   identification with `PiLp 1` (`PaperLib.Optimization.l1Norm_eq_piLp`).
3. **Sign-orthant partition of feasible sets**: `PaperLib.Optimization.orthantRegion`, set
   inclusion, self-membership via `signVecOf`, exhaustive union
   (`PaperLib.Optimization.iUnion_orthantRegion_eq`), and pairwise disjointness
   (`PaperLib.Optimization.pairwiseDisjoint_orthantRegion`).
4. **Exact $\ell_1$ supremum decomposition and compact-closure attainment**: linearization of
   `l1Norm (r x)` on `orthantRegion S r s` and on `closure (orthantRegion S r s)`, exact `sSup`
   decomposition over nonempty orthant regions
   (`PaperLib.Optimization.sSup_l1Norm_eq_sSup_orthantRegion`), compactness and extreme-value
   attainment on closures (`PaperLib.Optimization.isCompact_closure_orthantRegion`,
   `PaperLib.Optimization.exists_isMaxOn_closure_orthantRegion`), exact `sSup` decomposition over
   nonempty closures (`PaperLib.Optimization.sSup_l1Norm_eq_sSup_closure_orthantRegion`), and a
   `Fin 2` box counterexample showing that closure is necessary for maximum attainment
   (`PaperLib.Optimization.exists_not_isMaxOn_orthantRegion_box`).

## Main definitions

- `PaperLib.Optimization.signSupport`: ternary sign vectors `s : J → ℝ` in `{-1, 0, 1}`.
- `PaperLib.Optimization.signVecOf`: coordinatewise sign vector `j ↦ Real.sign (y j)`.
- `PaperLib.Optimization.l1Norm`: finite-dimensional $\ell_1$ norm `∑ j, |y j|`.
- `PaperLib.Optimization.orthantRegion`: sign-orthant cell
  `{ x ∈ S | ∀ j, Real.sign (r x j) = s j }`.

## Main results

- `PaperLib.Optimization.signSupport_def`, `PaperLib.Optimization.mem_signSupport_iff`,
  `PaperLib.Optimization.finite_signSupport`.
- `PaperLib.Optimization.signVecOf_def`, `PaperLib.Optimization.signVecOf_apply`,
  `PaperLib.Optimization.signVecOf_mem_signSupport`.
- `PaperLib.Optimization.l1Norm_def`, `PaperLib.Optimization.l1Norm_nonneg`,
  `PaperLib.Optimization.l1Norm_zero`, `PaperLib.Optimization.l1Norm_neg`,
  `PaperLib.Optimization.continuous_l1Norm`, `PaperLib.Optimization.l1Norm_eq_piLp`.
- `PaperLib.Optimization.orthantRegion_def`, `PaperLib.Optimization.mem_orthantRegion_iff`,
  `PaperLib.Optimization.orthantRegion_subset`, `PaperLib.Optimization.mem_orthantRegion_self`,
  `PaperLib.Optimization.sign_mem_signSupport_of_nonempty`,
  `PaperLib.Optimization.iUnion_orthantRegion_eq`,
  `PaperLib.Optimization.disjoint_orthantRegion_of_ne`,
  `PaperLib.Optimization.pairwiseDisjoint_orthantRegion`.
- `PaperLib.Optimization.l1Norm_eq_sum_of_mem_orthantRegion`,
  `PaperLib.Optimization.sSup_l1Norm_eq_sSup_orthantRegion`.
- `PaperLib.Optimization.closure_orthantRegion_subset`,
  `PaperLib.Optimization.isCompact_closure_orthantRegion`,
  `PaperLib.Optimization.l1Norm_eq_sum_of_mem_closure_orthantRegion`,
  `PaperLib.Optimization.exists_isMaxOn_closure_orthantRegion`,
  `PaperLib.Optimization.sSup_l1Norm_eq_sSup_closure_orthantRegion`.
- `PaperLib.Optimization.exists_not_isMaxOn_orthantRegion_box`.

## References

- A. Ben-Tal and A. Nemirovski, *Robust convex optimization*, Mathematics of Operations Research
  23(4) (1998), 769--805, doi:10.1287/moor.23.4.769.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
- D. G. Luenberger and Y. Ye, *Linear and Nonlinear Programming*, 3rd ed., Springer, 2008,
  doi:10.1007/978-0-387-74503-9.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
* Cameron Khanpour, Samuel Talkington, Mathieu Dahan, Daniel K. Molzahn, *Zero-Sum Power Factor
  Games*, arXiv:2608.20298 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### Sign support vectors and coordinatewise sign maps -/

section SignSupport

variable {J : Type*}

/-- The set of ternary sign vectors `s : J → ℝ` taking values in `{-1, 0, 1}`. -/
@[expose] def signSupport (J : Type*) : Set (J → ℝ) :=
  { s | ∀ j, s j ∈ ({-1, 0, 1} : Set ℝ) }

/-- Definitional equality for `PaperLib.Optimization.signSupport`. -/
theorem signSupport_def (J : Type*) :
    signSupport J = { s : J → ℝ | ∀ j, s j ∈ ({-1, 0, 1} : Set ℝ) } :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.signSupport`. -/
@[grind =]
theorem mem_signSupport_iff (s : J → ℝ) :
    s ∈ signSupport J ↔ ∀ j, s j ∈ ({-1, 0, 1} : Set ℝ) :=
  Iff.rfl

/-- Finiteness of `PaperLib.Optimization.signSupport J` when the index type `J` is finite. -/
theorem finite_signSupport [Finite J] :
    (signSupport J).Finite := by
  have heq : signSupport J = Set.univ.pi (fun _ : J ↦ ({-1, 0, 1} : Set ℝ)) := by
    ext s
    simp [mem_signSupport_iff]
  rw [heq]
  let _ : Finite ({-1, 0, 1} : Set ℝ) :=
    (((Set.finite_singleton (1 : ℝ)).insert 0).insert (-1)).to_subtype
  exact Set.finite_coe_iff.mp
    (Finite.of_equiv _ (Equiv.Set.univPi (fun _ : J ↦ ({-1, 0, 1} : Set ℝ))).symm)

/-- Coordinatewise sign vector `j ↦ Real.sign (y j)` associated with `y : J → ℝ`. -/
@[expose] noncomputable def signVecOf (y : J → ℝ) : J → ℝ :=
  fun j ↦ Real.sign (y j)

/-- Definitional equality for `PaperLib.Optimization.signVecOf`. -/
theorem signVecOf_def (y : J → ℝ) :
    signVecOf y = fun j ↦ Real.sign (y j) :=
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.signVecOf`. -/
@[grind =]
theorem signVecOf_apply (y : J → ℝ) (j : J) :
    signVecOf y j = Real.sign (y j) :=
  rfl

/-- Every coordinatewise sign vector `signVecOf y` belongs to `signSupport J`. -/
theorem signVecOf_mem_signSupport (y : J → ℝ) :
    signVecOf y ∈ signSupport J := by
  intro j
  rcases lt_trichotomy (y j) 0 with hj | hj | hj
  · simp [signVecOf_apply, Real.sign_of_neg hj]
  · simp [signVecOf_apply, hj]
  · simp [signVecOf_apply, Real.sign_of_pos hj]

end SignSupport

/-! ### Finite-dimensional $\ell_1$ norm -/

section L1Norm

variable {J : Type*} [Fintype J]

/-- The finite-dimensional $\ell_1$ norm `∑ j, |y j|` on `J → ℝ`. -/
@[expose] def l1Norm (y : J → ℝ) : ℝ :=
  ∑ j, |y j|

/-- Definitional equality for `PaperLib.Optimization.l1Norm`. -/
theorem l1Norm_def (y : J → ℝ) :
    l1Norm y = ∑ j, |y j| :=
  rfl

/-- Nonnegativity of `PaperLib.Optimization.l1Norm`. -/
@[simp]
theorem l1Norm_nonneg (y : J → ℝ) :
    0 ≤ l1Norm y :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell_1$ norm of the zero vector vanishes. -/
@[simp, grind =]
theorem l1Norm_zero :
    l1Norm (0 : J → ℝ) = 0 := by
  simp [l1Norm_def]

/-- Negation invariance of `PaperLib.Optimization.l1Norm`. -/
@[simp, grind =]
theorem l1Norm_neg (y : J → ℝ) :
    l1Norm (-y) = l1Norm y := by
  simp [l1Norm_def]

/-- Continuity of `PaperLib.Optimization.l1Norm` with respect to the product topology on `J → ℝ`. -/
@[fun_prop]
theorem continuous_l1Norm :
    Continuous (l1Norm (J := J)) := by
  change Continuous (fun y : J → ℝ ↦ ∑ j, |y j|)
  exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).abs

/-- Identification of `PaperLib.Optimization.l1Norm y` with the norm on `PiLp 1 (fun _ : J ↦ ℝ)`. -/
theorem l1Norm_eq_piLp (y : J → ℝ) :
    l1Norm y = ‖WithLp.toLp 1 y‖ := by
  rw [PiLp.norm_eq_of_L1, l1Norm_def]
  simp only [Real.norm_eq_abs]

end L1Norm

/-! ### Sign-orthant region partitions -/

section OrthantPartition

variable {E J : Type*}

/-- The sign-orthant region `{ x ∈ S | ∀ j, Real.sign (r x j) = s j }` of a set `S : Set E`
under `r : E → J → ℝ` at sign vector `s : J → ℝ`. -/
@[expose] def orthantRegion (S : Set E) (r : E → J → ℝ) (s : J → ℝ) : Set E :=
  { x ∈ S | ∀ j, Real.sign (r x j) = s j }

/-- Definitional equality for `PaperLib.Optimization.orthantRegion`. -/
theorem orthantRegion_def (S : Set E) (r : E → J → ℝ) (s : J → ℝ) :
    orthantRegion S r s = { x ∈ S | ∀ j, Real.sign (r x j) = s j } :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.orthantRegion`. -/
@[grind =]
theorem mem_orthantRegion_iff (S : Set E) (r : E → J → ℝ) (s : J → ℝ) (x : E) :
    x ∈ orthantRegion S r s ↔ x ∈ S ∧ ∀ j, Real.sign (r x j) = s j :=
  Iff.rfl

/-- Every sign-orthant region `orthantRegion S r s` is a subset of `S`. -/
theorem orthantRegion_subset (S : Set E) (r : E → J → ℝ) (s : J → ℝ) :
    orthantRegion S r s ⊆ S :=
  fun _ hx ↦ hx.1

/-- Every point `x ∈ S` belongs to its own sign-orthant region
`orthantRegion S r (signVecOf (r x))`. -/
theorem mem_orthantRegion_self {S : Set E} {r : E → J → ℝ} {x : E} (hx : x ∈ S) :
    x ∈ orthantRegion S r (signVecOf (r x)) :=
  ⟨hx, fun _ ↦ rfl⟩

/-- Any sign vector `s` with nonempty `orthantRegion S r s` belongs to `signSupport J`. -/
theorem sign_mem_signSupport_of_nonempty {S : Set E} {r : E → J → ℝ} {s : J → ℝ}
    (hne : (orthantRegion S r s).Nonempty) :
    s ∈ signSupport J := by
  obtain ⟨x, hx⟩ := hne
  have hs : s = signVecOf (r x) := funext fun j ↦ (hx.2 j).symm
  rw [hs]
  exact signVecOf_mem_signSupport (r x)

/-- Exhaustive partition of `S` as the union of `orthantRegion S r s` over `s ∈ signSupport J`. -/
theorem iUnion_orthantRegion_eq (S : Set E) (r : E → J → ℝ) :
    (⋃ s ∈ signSupport J, orthantRegion S r s) = S := by
  ext x
  simp only [Set.mem_iUnion, mem_orthantRegion_iff, exists_prop]
  refine ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦
    ⟨signVecOf (r x), signVecOf_mem_signSupport (r x), hx, fun _ ↦ rfl⟩⟩

/-- Distinct sign vectors index disjoint orthant regions. -/
theorem disjoint_orthantRegion_of_ne (S : Set E) (r : E → J → ℝ)
    {s₁ s₂ : J → ℝ} (hne : s₁ ≠ s₂) :
    Disjoint (orthantRegion S r s₁) (orthantRegion S r s₂) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (funext fun j ↦ ?_)
  exact (hx₁.2 j).symm.trans (hx₂.2 j)

/-- The sign-orthant regions indexed by `signSupport J` are pairwise disjoint. -/
theorem pairwiseDisjoint_orthantRegion (S : Set E) (r : E → J → ℝ) :
    (signSupport J).PairwiseDisjoint (orthantRegion S r) :=
  fun _ _ _ _ hne ↦ disjoint_orthantRegion_of_ne S r hne

end OrthantPartition

/-! ### Exact $\ell_1$ decompositions and compact-closure attainment -/

section ExactDecomposition

private lemma abs_eq_sign_mul (t : ℝ) : |t| = Real.sign t * t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht, neg_one_mul]
  · simp
  · rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]

variable {E J : Type*} [Fintype J]

/-- On `orthantRegion S r s`, the $\ell_1$ norm `l1Norm (r x)` equals the linear combination
`∑ j, s j * r x j`. -/
theorem l1Norm_eq_sum_of_mem_orthantRegion {S : Set E} {r : E → J → ℝ} {s : J → ℝ} {x : E}
    (hx : x ∈ orthantRegion S r s) :
    l1Norm (r x) = ∑ j, s j * r x j := by
  rw [l1Norm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hx.2 j, abs_eq_sign_mul]

private lemma sSup_l1Norm_eq_sSup_family (S : Set E) (r : E → J → ℝ) (R : (J → ℝ) → Set E)
    (hS : S.Nonempty) (hbdd : BddAbove ((fun x ↦ l1Norm (r x)) '' S))
    (hsub : ∀ s ∈ signSupport J, R s ⊆ S)
    (hself : ∀ x ∈ S, x ∈ R (signVecOf (r x)))
    (heq : ∀ s ∈ signSupport J, ∀ x ∈ R s, l1Norm (r x) = ∑ j, s j * r x j) :
    sSup ((fun x ↦ l1Norm (r x)) '' S) =
      sSup ((fun s ↦ sSup ((fun x ↦ ∑ j, s j * r x j) '' R s)) ''
        { s ∈ signSupport J | (orthantRegion S r s).Nonempty }) := by
  let T : Set (J → ℝ) := { s ∈ signSupport J | (orthantRegion S r s).Nonempty }
  let g : (J → ℝ) → ℝ := fun s ↦ sSup ((fun x ↦ ∑ j, s j * r x j) '' R s)
  have hS_img_ne : ((fun x ↦ l1Norm (r x)) '' S).Nonempty := hS.image _
  obtain ⟨x₀, hx₀⟩ := hS
  have hT_ne : T.Nonempty :=
    ⟨signVecOf (r x₀), signVecOf_mem_signSupport (r x₀), ⟨x₀, mem_orthantRegion_self hx₀⟩⟩
  have himg_sub : ∀ s ∈ T, (fun x ↦ ∑ j, s j * r x j) '' R s ⊆ (fun x ↦ l1Norm (r x)) '' S := by
    rintro s hs _ ⟨x, hxR, rfl⟩
    exact ⟨x, hsub s hs.1 hxR, heq s hs.1 x hxR⟩
  have hle_sup : ∀ s ∈ T, g s ≤ sSup ((fun x ↦ l1Norm (r x)) '' S) := by
    intro s hs
    obtain ⟨x_s, hx_s⟩ := hs.2
    have hxRs : x_s ∈ R s := by
      have hseq : signVecOf (r x_s) = s := funext fun j ↦ hx_s.2 j
      simpa [hseq] using hself x_s hx_s.1
    exact csSup_le_csSup hbdd ⟨_, ⟨x_s, hxRs, rfl⟩⟩ (himg_sub s hs)
  refine le_antisymm ?_ (csSup_le (Set.Nonempty.image g hT_ne) ?_)
  · refine csSup_le hS_img_ne ?_
    rintro _ ⟨x, hxS, rfl⟩
    set s := signVecOf (r x)
    have hsT : s ∈ T := ⟨signVecOf_mem_signSupport (r x), ⟨x, mem_orthantRegion_self hxS⟩⟩
    have h1 : l1Norm (r x) ≤ g s := by
      rw [heq s hsT.1 x (hself x hxS)]
      exact le_csSup (hbdd.mono (himg_sub s hsT)) ⟨x, hself x hxS, rfl⟩
    have h2 : g s ≤ sSup (g '' T) :=
      le_csSup ⟨sSup ((fun x ↦ l1Norm (r x)) '' S), fun _ ⟨s', hs', hgs'⟩ ↦ hgs' ▸ hle_sup s' hs'⟩
        ⟨s, hsT, rfl⟩
    exact h1.trans h2
  · rintro _ ⟨s, hs, rfl⟩
    exact hle_sup s hs

/-- Exact `sSup` decomposition of `x ↦ l1Norm (r x)` over `S` into the suprema of the linearized
objectives `x ↦ ∑ j, s j * r x j` over the nonempty sign-orthant regions `orthantRegion S r s`. -/
theorem sSup_l1Norm_eq_sSup_orthantRegion {S : Set E} {r : E → J → ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove ((fun x ↦ l1Norm (r x)) '' S)) :
    sSup ((fun x ↦ l1Norm (r x)) '' S) =
      sSup ((fun s ↦ sSup ((fun x ↦ ∑ j, s j * r x j) '' orthantRegion S r s)) ''
        { s ∈ signSupport J | (orthantRegion S r s).Nonempty }) :=
  sSup_l1Norm_eq_sSup_family S r (orthantRegion S r) hS hbdd
    (fun s _ ↦ orthantRegion_subset S r s)
    (fun _ hx ↦ mem_orthantRegion_self hx)
    (fun _ _ _ hx ↦ l1Norm_eq_sum_of_mem_orthantRegion hx)

end ExactDecomposition

section TopologicalClosure

variable {E J : Type*} [TopologicalSpace E]

/-- When `S` is compact in a Hausdorff space `E`, the closure of every sign-orthant region
`orthantRegion S r s` remains contained in `S`. -/
theorem closure_orthantRegion_subset [T2Space E] {S : Set E} (hS : IsCompact S)
    (r : E → J → ℝ) (s : J → ℝ) :
    closure (orthantRegion S r s) ⊆ S :=
  closure_minimal (orthantRegion_subset S r s) hS.isClosed

/-- Compactness of `closure (orthantRegion S r s)` when `S` is compact in a Hausdorff space `E`. -/
theorem isCompact_closure_orthantRegion [T2Space E] {S : Set E} (hS : IsCompact S)
    (r : E → J → ℝ) (s : J → ℝ) :
    IsCompact (closure (orthantRegion S r s)) :=
  hS.of_isClosed_subset isClosed_closure (closure_orthantRegion_subset hS r s)

/-- By continuity of `r`, the linear identity `l1Norm (r x) = ∑ j, s j * r x j` extends from
`orthantRegion S r s` to its topological closure. -/
theorem l1Norm_eq_sum_of_mem_closure_orthantRegion [Fintype J]
    {S : Set E} {r : E → J → ℝ} (hr : Continuous r) {s : J → ℝ} {x : E}
    (hx : x ∈ closure (orthantRegion S r s)) :
    l1Norm (r x) = ∑ j, s j * r x j := by
  have hclosed : IsClosed { y : E | l1Norm (r y) = ∑ j, s j * r y j } :=
    isClosed_eq (continuous_l1Norm.comp hr)
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hr))
  exact closure_minimal (fun _ hy ↦ l1Norm_eq_sum_of_mem_orthantRegion hy) hclosed hx

/-- Attainment of the maximum of the linearized objective `y ↦ ∑ j, s j * r y j` on the closure
`closure (orthantRegion S r s)` when `S` is compact in a Hausdorff space `E`, `r` is continuous,
and `orthantRegion S r s` is nonempty. -/
theorem exists_isMaxOn_closure_orthantRegion [T2Space E] [Fintype J]
    {S : Set E} (hS : IsCompact S) {r : E → J → ℝ} (hr : Continuous r)
    {s : J → ℝ} (hne : (orthantRegion S r s).Nonempty) :
    ∃ x ∈ closure (orthantRegion S r s),
      IsMaxOn (fun y ↦ ∑ j, s j * r y j) (closure (orthantRegion S r s)) x := by
  have hcont : Continuous (fun y ↦ ∑ j, s j * r y j) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hr)
  exact (isCompact_closure_orthantRegion hS r s).exists_isMaxOn hne.closure hcont.continuousOn

/-- Exact `sSup` decomposition of `x ↦ l1Norm (r x)` over a compact set `S` into the suprema of
the linearized objectives `x ↦ ∑ j, s j * r x j` over the nonempty closures
`closure (orthantRegion S r s)`. -/
theorem sSup_l1Norm_eq_sSup_closure_orthantRegion [T2Space E] [Fintype J]
    {S : Set E} (hS : IsCompact S) {r : E → J → ℝ} (hr : Continuous r) :
    sSup ((fun x ↦ l1Norm (r x)) '' S) =
      sSup ((fun s ↦ sSup ((fun x ↦ ∑ j, s j * r x j) '' closure (orthantRegion S r s))) ''
        { s ∈ signSupport J | (orthantRegion S r s).Nonempty }) := by
  by_cases hS_ne : S.Nonempty
  · have hbdd : BddAbove ((fun x ↦ l1Norm (r x)) '' S) :=
      (hS.image (continuous_l1Norm.comp hr)).bddAbove
    exact sSup_l1Norm_eq_sSup_family S r (fun s ↦ closure (orthantRegion S r s)) hS_ne hbdd
      (fun s _ ↦ closure_orthantRegion_subset hS r s)
      (fun _ hx ↦ subset_closure (mem_orthantRegion_self hx))
      (fun _ _ _ hx ↦ l1Norm_eq_sum_of_mem_closure_orthantRegion hr hx)
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    subst hS_ne
    have hempty : { s ∈ signSupport J | (orthantRegion (∅ : Set E) r s).Nonempty } = ∅ := by
      ext s
      simp only [Set.nonempty_def, mem_orthantRegion_iff, Set.mem_empty_iff_false, false_and,
        exists_false, and_false, Set.ofPred_false]
    rw [hempty]
    simp

end TopologicalClosure

/-! ### Non-closed orthant region counterexample on `Fin 2` -/

section Counterexample

private lemma pos_of_sign_eq_one {t : ℝ} (ht : Real.sign t = 1) : 0 < t := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · rw [Real.sign_of_neg hlt] at ht
    norm_num at ht
  · rw [Real.sign_zero] at ht
    norm_num at ht

/-- Even when `S` is the compact unit box `[0, 1]^2` and `r` is a continuous affine map on
`Fin 2 → ℝ`, a nonempty sign-orthant region `orthantRegion S r s` need not be closed and the
linearized objective `y ↦ ∑ j, s j * r y j` need not attain its maximum on `orthantRegion S r s`. -/
theorem exists_not_isMaxOn_orthantRegion_box :
    ∃ (r : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ)) (s : Fin 2 → ℝ),
      IsCompact (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) ∧
      Continuous r ∧
      s ∈ signSupport (Fin 2) ∧
      (orthantRegion (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) r s).Nonempty ∧
      ¬ ∃ x ∈ orthantRegion (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) r s,
        IsMaxOn (fun y ↦ ∑ j, s j * r y j)
          (orthantRegion (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) r s) x := by
  let S : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x j ↦ if j = 0 then 2 * x 0 else -x 0
      map_add' := fun x y ↦ by
        ext j
        fin_cases j <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext j
        fin_cases j
        · simp; ring
        · simp }
  let r : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x j ↦ if j = 0 then 2 * x 0 else 1 - x 0
      linear := L
      map_vadd' := fun p v ↦ by
        ext j
        fin_cases j
        · simp [L]; ring
        · simp [L]; ring }
  let s : Fin 2 → ℝ := fun _ ↦ 1
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hr_cont : Continuous r := by
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · exact Continuous.congr (f := fun x : Fin 2 → ℝ ↦ 2 * x 0) (by fun_prop)
        fun x ↦ by simp [r]
    · exact Continuous.congr (f := fun x : Fin 2 → ℝ ↦ 1 - x 0) (by fun_prop)
        fun x ↦ by simp [r]
  have hs_mem : s ∈ signSupport (Fin 2) := (mem_signSupport_iff s).2 fun _ ↦ by simp [s]
  have hmem_iff : ∀ x : Fin 2 → ℝ, x ∈ orthantRegion S r s ↔
      (0 < x 0 ∧ x 0 < 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
    intro x
    simp only [mem_orthantRegion_iff, S, Set.mem_univ_pi, Set.mem_Icc, Fin.forall_fin_two]
    constructor
    · rintro ⟨⟨_, hx1⟩, hs0, hs1⟩
      have h0 : 0 < x 0 := by
        have hpos := pos_of_sign_eq_one (by simpa [s] using hs0)
        simp only [r, AffineMap.coe_mk, ↓reduceIte] at hpos
        linarith
      have h1 : x 0 < 1 := by
        have hpos := pos_of_sign_eq_one (by simpa [s] using hs1)
        simp only [r, AffineMap.coe_mk, Fin.isValue, one_ne_zero, ↓reduceIte] at hpos
        linarith
      exact ⟨⟨h0, h1⟩, hx1⟩
    · rintro ⟨⟨h0, h1⟩, hx1⟩
      refine ⟨⟨⟨h0.le, h1.le⟩, hx1⟩, ?_, ?_⟩
      · have hpos : 0 < r x 0 := by simp [r]; linarith
        exact Real.sign_of_pos hpos
      · have hpos : 0 < r x 1 := by simp [r]; linarith
        exact Real.sign_of_pos hpos
  have hne : (orthantRegion S r s).Nonempty :=
    ⟨fun _ ↦ 1 / 2, (hmem_iff _).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  refine ⟨r, s, hS_comp, hr_cont, hs_mem, hne, ?_⟩
  rintro ⟨x, hx, hmax⟩
  obtain ⟨⟨hx0_pos, hx0_lt⟩, _⟩ := (hmem_iff x).mp hx
  let y : Fin 2 → ℝ := fun _ ↦ (x 0 + 1) / 2
  have hy : y ∈ orthantRegion S r s := by
    rw [hmem_iff]
    dsimp [y]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hle : (∑ j : Fin 2, s j * r y j) ≤ ∑ j : Fin 2, s j * r x j := hmax hy
  simp only [Fin.sum_univ_two, s, r, AffineMap.coe_mk, one_mul, y] at hle
  norm_num at hle
  linarith

end Counterexample

end PaperLib.Optimization

end
