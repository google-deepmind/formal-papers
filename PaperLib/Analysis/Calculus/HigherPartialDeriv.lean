/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
public import TauCeti.Analysis.Calculus.IteratedFDeriv.SymmetricFinite

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Higher-Order Partial Derivatives

This module develops multi-index coordinate partial derivatives on `(Fin d → 𝕜) → F` and mixed
product-space partial derivatives on `(Fin d → 𝕜) × 𝕜 → F` on top of
`TauCeti.iteratedFDerivAlong` and finite-$C^n$ Schwarz symmetry from
`TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList` / `SymmetricFinite`:

1. **Coordinate partial derivatives indexed by `MultiIndex d`**:
   `MultiIndex.partialDeriv`, `MultiIndex.iterPartialDeriv`, regularity order reduction, Schwarz
   commutativity `MultiIndex.partialDeriv_iterPartialDeriv`, algebraic differentiation rules, and
   exact monomial evaluation `MultiIndex.iterPartialDeriv_monomial` /
   `MultiIndex.iterPartialDeriv_monomial_at_zero`.
2. **Mixed partial derivatives on `(Fin d → 𝕜) × 𝕜 → F` and implicit-function derivatives**:
   `MultiIndex.partialCoordX`, `MultiIndex.partialCoordY`, `MultiIndex.mixedPartialDeriv`,
   commutativity and regularity rules, the section chain rule
   `MultiIndex.partialDeriv_comp_section`, and `ContDiffAt.implicitFunction_partialDeriv`.

## Main declarations

* `MultiIndex.partialDeriv`, `MultiIndex.iterPartialDeriv`, `MultiIndex.contDiffAt_partialDeriv`,
  `MultiIndex.contDiffAt_iterPartialDeriv`, `MultiIndex.partialDeriv_iterPartialDeriv`,
  `MultiIndex.iterPartialDeriv_add`, `MultiIndex.iterPartialDeriv_monomial`,
  `MultiIndex.iterPartialDeriv_monomial_at_zero`.
* `MultiIndex.partialCoordX`, `MultiIndex.partialCoordY`, `MultiIndex.mixedPartialDeriv`,
  `MultiIndex.partialCoordX_mixedPartialDeriv`, `MultiIndex.partialCoordY_mixedPartialDeriv`,
  `MultiIndex.partialDeriv_comp_section`, `ContDiffAt.implicitFunction_partialDeriv`.

## References

* Shaul Zemel, *On Higher Partial Derivatives of Implicit Functions and their Combinatorics*,
  arXiv:2212.10172 (2022) (source licensed under CC BY 4.0).
-/

open Filter Set
open scoped ContDiff Nat Topology

public section

/-! ### 1. Coordinate Partial Derivatives Indexed by `MultiIndex` -/

section CoordinatePartialDeriv

namespace MultiIndex

private lemma count_flatMap_replicate {α : Type*} [BEq α] [LawfulBEq α] (w : α)
    {ι : Type*} (l : List ι) (c : ι → ℕ) (v : ι → α) :
    (l.flatMap fun i ↦ List.replicate (c i) (v i)).count w =
      (l.map fun i ↦ if v i == w then c i else 0).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, List.map_cons,
      List.sum_cons, ih]

private lemma length_flatMap_replicate {α ι : Type*} (l : List ι) (c : ι → ℕ) (v : ι → α) :
    (l.flatMap fun i ↦ List.replicate (c i) (v i)).length = (l.map c).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.flatMap_cons, ih]

private def coordDirList (𝕜 : Type*) [One 𝕜] [Zero 𝕜] {d : ℕ} (α : MultiIndex d) :
    List (Fin d → 𝕜) :=
  (List.finRange d).flatMap fun i ↦ List.replicate (α i) (Pi.single i (1 : 𝕜))

private lemma length_coordDirList (𝕜 : Type*) [One 𝕜] [Zero 𝕜] {d : ℕ} (α : MultiIndex d) :
    (coordDirList 𝕜 α).length = α.degree := by
  rw [coordDirList, length_flatMap_replicate, ← Fin.sum_univ_def, degree_def]

private lemma coordDirList_add_perm (𝕜 : Type*) [One 𝕜] [Zero 𝕜] {d : ℕ} (α β : MultiIndex d) :
    (coordDirList 𝕜 α ++ coordDirList 𝕜 β).Perm (coordDirList 𝕜 (α + β)) := by
  classical
  rw [List.perm_iff_count]
  intro w
  simp only [coordDirList, List.count_append, count_flatMap_replicate]
  induction (List.finRange d) with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    split_ifs <;> omega

private lemma coordDirList_zero (𝕜 : Type*) [One 𝕜] [Zero 𝕜] {d : ℕ} :
    coordDirList 𝕜 (0 : MultiIndex d) = [] := by
  simp [coordDirList]

private lemma coordDirList_single (𝕜 : Type*) [One 𝕜] [Zero 𝕜] {d : ℕ} (i : Fin d) (k : ℕ) :
    coordDirList 𝕜 (Pi.single i k) = List.replicate k (Pi.single i (1 : 𝕜)) := by
  have hmem : ∀ l : List (Fin d), l.Nodup → i ∈ l →
      (l.flatMap fun j ↦ List.replicate ((Pi.single i k : Fin d → ℕ) j) (Pi.single j (1 : 𝕜))) =
        List.replicate k (Pi.single i (1 : 𝕜)) := by
    intro l hnd hi
    induction l with
    | nil => cases hi
    | cons j l ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp hi with rfl | hil
      · have hzero :
            (l.flatMap fun j' ↦
              List.replicate ((Pi.single i k : Fin d → ℕ) j') (Pi.single j' (1 : 𝕜))) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro j' hj'
          have hne : j' ≠ i := fun h ↦ hnd.1 (h ▸ hj')
          simp [Pi.single_eq_of_ne hne]
        simp [hzero]
      · have hne : j ≠ i := fun h ↦ hnd.1 (h ▸ hil)
        simp [Pi.single_eq_of_ne hne, ih hnd.2 hil]
  exact hmem (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {d : ℕ}

/-- First-order coordinate partial derivative $\partial_i g(x) = D g(x)(e_i)$ of
`g : (Fin d → 𝕜) → F` in coordinate `i : Fin d`. -/
@[expose] noncomputable def partialDeriv (i : Fin d) (g : (Fin d → 𝕜) → F)
    (x : Fin d → 𝕜) : F :=
  fderiv 𝕜 g x (Pi.single i (1 : 𝕜))

/-- Unfolding formula for `MultiIndex.partialDeriv`. -/
theorem partialDeriv_def (i : Fin d) (g : (Fin d → 𝕜) → F) (x : Fin d → 𝕜) :
    partialDeriv i g x = fderiv 𝕜 g x (Pi.single i (1 : 𝕜)) :=
  rfl

/-- `MultiIndex.partialDeriv` is the one-direction case of `TauCeti.iteratedFDerivAlong`. -/
theorem partialDeriv_eq_iteratedFDerivAlong (i : Fin d) (g : (Fin d → 𝕜) → F) :
    partialDeriv i g = TauCeti.iteratedFDerivAlong 𝕜 [Pi.single i (1 : 𝕜)] g := by
  ext x
  simp [partialDeriv_def, TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]

/-- Iterated coordinate partial derivative $\partial^\alpha g$ of `g : (Fin d → 𝕜) → F`
indexed by a multi-index `α : MultiIndex d`. -/
noncomputable def iterPartialDeriv (α : MultiIndex d) (g : (Fin d → 𝕜) → F) :
    (Fin d → 𝕜) → F :=
  TauCeti.iteratedFDerivAlong 𝕜 (coordDirList 𝕜 α) g

/-- The zero-order iterated partial derivative is the function itself. -/
@[simp, grind =]
theorem iterPartialDeriv_zero (g : (Fin d → 𝕜) → F) :
    iterPartialDeriv (0 : MultiIndex d) g = g := by
  simp [iterPartialDeriv, coordDirList_zero, TauCeti.iteratedFDerivAlong_nil]

/-- Iterating coordinate partial differentiation along a single coordinate `i` `k` times. -/
theorem iterPartialDeriv_single (i : Fin d) (k : ℕ) (g : (Fin d → 𝕜) → F) :
    iterPartialDeriv (Pi.single i k) g = (partialDeriv i)^[k] g := by
  rw [iterPartialDeriv, coordDirList_single]
  induction k with
  | zero => simp [TauCeti.iteratedFDerivAlong_nil]
  | succ k ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply']
    ext x
    rw [TauCeti.iteratedFDerivAlong_cons_apply, ih]
    rfl

/-- First-order iterated partial derivative in coordinate `i` equals `partialDeriv i`. -/
@[simp, grind =]
theorem iterPartialDeriv_single_one (i : Fin d) (g : (Fin d → 𝕜) → F) :
    iterPartialDeriv (Pi.single i 1) g = partialDeriv i g := by
  simp [iterPartialDeriv_single]

/-- `MultiIndex.partialDeriv` depends only on the germ of `g` at `x`. -/
theorem partialDeriv_congr_of_eventuallyEq {i : Fin d} {g₁ g₂ : (Fin d → 𝕜) → F}
    {x : Fin d → 𝕜} (h : g₁ =ᶠ[𝓝 x] g₂) :
    partialDeriv i g₁ x = partialDeriv i g₂ x := by
  simp only [partialDeriv_def, Filter.EventuallyEq.fderiv_eq (𝕜 := 𝕜) h]

/-- `MultiIndex.iterPartialDeriv` depends only on the germ of `g` at `x`. -/
theorem iterPartialDeriv_congr_of_eventuallyEq {α : MultiIndex d} {g₁ g₂ : (Fin d → 𝕜) → F}
    {x : Fin d → 𝕜} (h : g₁ =ᶠ[𝓝 x] g₂) :
    iterPartialDeriv α g₁ x = iterPartialDeriv α g₂ x :=
  (h.iteratedFDerivAlong (𝕜 := 𝕜) (coordDirList 𝕜 α)).eq_of_nhds

/-- Pointwise `ContDiffAt` order reduction for `MultiIndex.partialDeriv`. -/
theorem contDiffAt_partialDeriv {i : Fin d} {g : (Fin d → 𝕜) → F} {x : Fin d → 𝕜}
    {m n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g x) (hmn : m + 1 ≤ n) :
    ContDiffAt 𝕜 m (partialDeriv i g) x := by
  rw [partialDeriv_eq_iteratedFDerivAlong]
  exact hg.iteratedFDerivAlong [Pi.single i (1 : 𝕜)] (by simpa using hmn)

/-- Pointwise `ContDiffAt` order reduction for `MultiIndex.iterPartialDeriv`. -/
theorem contDiffAt_iterPartialDeriv {α : MultiIndex d} {g : (Fin d → 𝕜) → F} {x : Fin d → 𝕜}
    {m n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g x) (hmn : m + (α.degree : ℕ) ≤ n) :
    ContDiffAt 𝕜 m (iterPartialDeriv α g) x := by
  rw [iterPartialDeriv]
  exact hg.iteratedFDerivAlong (coordDirList 𝕜 α) (by rwa [length_coordDirList])

/-- Schwarz composition rule: `iterPartialDeriv α (iterPartialDeriv β g) x` equals
`iterPartialDeriv (α + β) g x` when `g` has `C^{minSmoothness 𝕜 (α.degree + β.degree)}`
regularity at `x`. -/
theorem iterPartialDeriv_add {α β : MultiIndex d} {g : (Fin d → 𝕜) → F} {x : Fin d → 𝕜}
    {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g x)
    (hn : minSmoothness 𝕜 (α.degree + β.degree) ≤ n) :
    iterPartialDeriv α (iterPartialDeriv β g) x = iterPartialDeriv (α + β) g x := by
  rw [iterPartialDeriv, iterPartialDeriv, ← TauCeti.iteratedFDerivAlong_append, iterPartialDeriv]
  refine (coordDirList_add_perm 𝕜 α β).iteratedFDerivAlong_eq_of_contDiffAt hg ?_
  simpa [List.length_append, length_coordDirList] using hn

/-- Applying `partialDeriv i` to `iterPartialDeriv α g` adds `Pi.single i 1` to `α`. -/
theorem partialDeriv_iterPartialDeriv {i : Fin d} {α : MultiIndex d} {g : (Fin d → 𝕜) → F}
    {x : Fin d → 𝕜} {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g x)
    (hn : minSmoothness 𝕜 (α.degree + 1) ≤ n) :
    partialDeriv i (iterPartialDeriv α g) x = iterPartialDeriv (α + Pi.single i 1) g x := by
  rw [← iterPartialDeriv_single_one (𝕜 := 𝕜) i, add_comm]
  refine iterPartialDeriv_add hg ?_
  simpa [degree_single, add_comm] using hn

/-- Applying `iterPartialDeriv α` to `partialDeriv i g` adds `Pi.single i 1` to `α`. -/
theorem iterPartialDeriv_partialDeriv {i : Fin d} {α : MultiIndex d} {g : (Fin d → 𝕜) → F}
    {x : Fin d → 𝕜} {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g x)
    (hn : minSmoothness 𝕜 (α.degree + 1) ≤ n) :
    iterPartialDeriv α (partialDeriv i g) x = iterPartialDeriv (α + Pi.single i 1) g x := by
  rw [← iterPartialDeriv_single_one (𝕜 := 𝕜) i]
  exact iterPartialDeriv_add hg (by simpa [degree_single] using hn)

/-- Mixed second partial derivatives commute when `minSmoothness 𝕜 2 ≤ n`. -/
theorem partialDeriv_comm {i j : Fin d} {g : (Fin d → 𝕜) → F} {x : Fin d → 𝕜} {n : WithTop ℕ∞}
    (hg : ContDiffAt 𝕜 n g x) (hn : minSmoothness 𝕜 2 ≤ n) :
    partialDeriv i (partialDeriv j g) x = partialDeriv j (partialDeriv i g) x :=
  TauCeti.fderiv_fderiv_apply_comm hg hn (Pi.single j (1 : 𝕜)) (Pi.single i (1 : 𝕜))

section AlgebraicRules

@[simp]
theorem partialDeriv_const (i : Fin d) (c : F) (x : Fin d → 𝕜) :
    partialDeriv i (fun _ : Fin d → 𝕜 ↦ c) x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_coord (i j : Fin d) (x : Fin d → 𝕜) :
    partialDeriv i (fun u : Fin d → 𝕜 ↦ u j) x = if j = i then 1 else 0 := by
  have hL : (fun u : Fin d → 𝕜 ↦ u j) = (ContinuousLinearMap.proj (R := 𝕜) j :
      (Fin d → 𝕜) →L[𝕜] 𝕜) := rfl
  rw [partialDeriv_def, hL, ContinuousLinearMap.fderiv]
  simp [Pi.single_apply]

theorem partialDeriv_add {i : Fin d} {g₁ g₂ : (Fin d → 𝕜) → F} {x : Fin d → 𝕜}
    (h₁ : DifferentiableAt 𝕜 g₁ x) (h₂ : DifferentiableAt 𝕜 g₂ x) :
    partialDeriv i (fun u ↦ g₁ u + g₂ u) x = partialDeriv i g₁ x + partialDeriv i g₂ x := by
  simp only [partialDeriv_def, fderiv_fun_add h₁ h₂, add_apply]

theorem partialDeriv_sub {i : Fin d} {g₁ g₂ : (Fin d → 𝕜) → F} {x : Fin d → 𝕜}
    (h₁ : DifferentiableAt 𝕜 g₁ x) (h₂ : DifferentiableAt 𝕜 g₂ x) :
    partialDeriv i (fun u ↦ g₁ u - g₂ u) x = partialDeriv i g₁ x - partialDeriv i g₂ x := by
  simp only [partialDeriv_def, fderiv_fun_sub h₁ h₂, sub_apply]

theorem partialDeriv_neg {i : Fin d} {g : (Fin d → 𝕜) → F} {x : Fin d → 𝕜} :
    partialDeriv i (fun u ↦ -g u) x = -partialDeriv i g x := by
  simp only [partialDeriv_def, fderiv_fun_neg, neg_apply]

theorem partialDeriv_const_smul {i : Fin d} {c : 𝕜} {g : (Fin d → 𝕜) → F} {x : Fin d → 𝕜}
    (hg : DifferentiableAt 𝕜 g x) :
    partialDeriv i (fun u ↦ c • g u) x = c • partialDeriv i g x := by
  have hcs : fderiv 𝕜 (fun u ↦ c • g u) x = c • fderiv 𝕜 g x :=
    (hg.hasFDerivAt.const_smul c).fderiv
  rw [partialDeriv_def, partialDeriv_def, hcs, smul_apply]

theorem partialDeriv_smul {i : Fin d} {ψ : (Fin d → 𝕜) → 𝕜} {g : (Fin d → 𝕜) → F} {x : Fin d → 𝕜}
    (hψ : DifferentiableAt 𝕜 ψ x) (hg : DifferentiableAt 𝕜 g x) :
    partialDeriv i (fun u ↦ ψ u • g u) x =
      ψ x • partialDeriv i g x + partialDeriv i ψ x • g x := by
  simp only [partialDeriv_def, fderiv_fun_smul hψ hg, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]

theorem partialDeriv_mul {i : Fin d} {g₁ g₂ : (Fin d → 𝕜) → 𝕜} {x : Fin d → 𝕜}
    (h₁ : DifferentiableAt 𝕜 g₁ x) (h₂ : DifferentiableAt 𝕜 g₂ x) :
    partialDeriv i (fun u ↦ g₁ u * g₂ u) x =
      g₁ x * partialDeriv i g₂ x + partialDeriv i g₁ x * g₂ x := by
  simpa [smul_eq_mul] using partialDeriv_smul h₁ h₂

theorem partialDeriv_const_mul {i : Fin d} {c : 𝕜} {g : (Fin d → 𝕜) → 𝕜} {x : Fin d → 𝕜}
    (hg : DifferentiableAt 𝕜 g x) :
    partialDeriv i (fun u ↦ c * g u) x = c * partialDeriv i g x := by
  simpa [smul_eq_mul] using partialDeriv_const_smul (c := c) hg

theorem partialDeriv_pow {i : Fin d} {g : (Fin d → 𝕜) → 𝕜} {x : Fin d → 𝕜}
    (hg : DifferentiableAt 𝕜 g x) (k : ℕ) :
    partialDeriv i (fun u ↦ (g u) ^ k) x = (k : 𝕜) * (g x) ^ (k - 1) * partialDeriv i g x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : DifferentiableAt 𝕜 (fun u ↦ (g u) ^ k) x := hg.pow k
    simp only [pow_succ', partialDeriv_mul hg hpow, ih]
    rcases k with _ | k
    · simp
    · simp only [Nat.cast_succ, Nat.add_sub_cancel]
      ring

theorem partialDeriv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {i : Fin d}
    {g : ι → (Fin d → 𝕜) → 𝕜} {x : Fin d → 𝕜} (hg : ∀ a ∈ s, DifferentiableAt 𝕜 (g a) x) :
    partialDeriv i (fun u ↦ ∏ a ∈ s, g a u) x =
      ∑ a ∈ s, partialDeriv i (g a) x * ∏ b ∈ s.erase a, g b x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    have ha : DifferentiableAt 𝕜 (g a) x := hg a (Finset.mem_insert_self a s)
    have hs : ∀ b ∈ s, DifferentiableAt 𝕜 (g b) x := fun b hb ↦
      hg b (Finset.mem_insert_of_mem hb)
    have hprod : DifferentiableAt 𝕜 (fun u ↦ ∏ b ∈ s, g b u) x :=
      (HasFDerivAt.finsetProd fun b hb ↦ (hs b hb).hasFDerivAt).differentiableAt
    have hfn : (fun u ↦ ∏ b ∈ insert a s, g b u) = fun u ↦ g a u * ∏ b ∈ s, g b u := by
      ext u
      exact Finset.prod_insert has
    rw [hfn, partialDeriv_mul ha hprod, ih hs, Finset.sum_insert has, Finset.erase_insert has,
      Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hab : a ≠ b := fun h ↦ has (h ▸ hb)
    rw [Finset.erase_insert_of_ne hab, Finset.prod_insert (by simp [has])]
    ring

theorem partialDeriv_finset_sum {ι : Type*} (s : Finset ι) {i : Fin d}
    {g : ι → (Fin d → 𝕜) → F} {x : Fin d → 𝕜} (hg : ∀ a ∈ s, DifferentiableAt 𝕜 (g a) x) :
    partialDeriv i (fun u ↦ ∑ a ∈ s, g a u) x = ∑ a ∈ s, partialDeriv i (g a) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    have ha : DifferentiableAt 𝕜 (g a) x := hg a (Finset.mem_insert_self a s)
    have hs : ∀ b ∈ s, DifferentiableAt 𝕜 (g b) x := fun b hb ↦
      hg b (Finset.mem_insert_of_mem hb)
    have hsum : DifferentiableAt 𝕜 (fun u ↦ ∑ b ∈ s, g b u) x :=
      DifferentiableAt.fun_sum hs
    have hfn : (fun u ↦ ∑ b ∈ insert a s, g b u) = fun u ↦ g a u + ∑ b ∈ s, g b u := by
      ext u
      exact Finset.sum_insert has
    rw [hfn, partialDeriv_add ha hsum, ih hs, Finset.sum_insert has]

theorem partialDeriv_inv {i : Fin d} {g : (Fin d → 𝕜) → 𝕜} {x : Fin d → 𝕜}
    (hg : DifferentiableAt 𝕜 g x) (hx : g x ≠ 0) :
    partialDeriv i (fun u ↦ (g u)⁻¹) x = -(partialDeriv i g x) / (g x) ^ 2 := by
  have hinv : HasFDerivAt (fun u ↦ (g u)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight 𝕜 𝕜 (g x)⁻¹ (g x)⁻¹).comp (fderiv 𝕜 g x)) x :=
    (hasFDerivAt_inv' hx).comp x hg.hasFDerivAt
  rw [partialDeriv_def, hinv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, partialDeriv_def]
  field_simp

theorem partialDeriv_div {i : Fin d} {g₁ g₂ : (Fin d → 𝕜) → 𝕜} {x : Fin d → 𝕜}
    (h₁ : DifferentiableAt 𝕜 g₁ x) (h₂ : DifferentiableAt 𝕜 g₂ x) (hx : g₂ x ≠ 0) :
    partialDeriv i (fun u ↦ g₁ u / g₂ u) x =
      (partialDeriv i g₁ x * g₂ x - g₁ x * partialDeriv i g₂ x) / (g₂ x) ^ 2 := by
  have hfn : (fun u ↦ g₁ u / g₂ u) = fun u ↦ g₁ u * (g₂ u)⁻¹ := by
    ext u
    exact div_eq_mul_inv (g₁ u) (g₂ u)
  have hinv : DifferentiableAt 𝕜 (fun u ↦ (g₂ u)⁻¹) x := h₂.inv hx
  rw [hfn, partialDeriv_mul h₁ hinv, partialDeriv_inv h₂ hx]
  field_simp
  ring

private lemma iteratedFDerivAlong_const_smul_at (v : List (Fin d → 𝕜)) (c : 𝕜)
    (g : (Fin d → 𝕜) → F) (x : Fin d → 𝕜) (n : WithTop ℕ∞) (hg : ContDiffAt 𝕜 n g x)
    (hv : (v.length : ℕ∞ω) ≤ n) :
    TauCeti.iteratedFDerivAlong 𝕜 v (fun u ↦ c • g u) x =
      c • TauCeti.iteratedFDerivAlong 𝕜 v g x := by
  induction v generalizing x n with
  | nil => simp [TauCeti.iteratedFDerivAlong_nil]
  | cons w v ih =>
    have hn' : (v.length : ℕ∞ω) + 1 ≤ n := by
      simpa only [List.length_cons, Nat.cast_succ] using hv
    have hev : (fun u ↦ TauCeti.iteratedFDerivAlong 𝕜 v (fun z ↦ c • g z) u) =ᶠ[𝓝 x]
        fun u ↦ c • TauCeti.iteratedFDerivAlong 𝕜 v g u := by
      have hvc : ContDiffAt 𝕜 ((v.length : ℕ) + 1 : ℕ) g x := hg.of_le (by exact_mod_cast hn')
      filter_upwards [hvc.eventually (by simp)] with y hy
      exact ih y _ hy (by norm_cast; omega)
    have hdiff : DifferentiableAt 𝕜 (TauCeti.iteratedFDerivAlong 𝕜 v g) x :=
      (hg.iteratedFDerivAlong v (m := 1) (by
        simpa [add_comm] using hn')).differentiableAt one_ne_zero
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      hev.fderiv_eq]
    have hcs : (fun u ↦ c • TauCeti.iteratedFDerivAlong 𝕜 v g u) =
        c • TauCeti.iteratedFDerivAlong 𝕜 v g := rfl
    rw [hcs, fderiv_const_smul hdiff, smul_apply]

theorem iterPartialDeriv_const_smul {α : MultiIndex d} {c : 𝕜} {g : (Fin d → 𝕜) → F}
    {x : Fin d → 𝕜} {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g x)
    (hn : (α.degree : ℕ∞ω) ≤ n) :
    iterPartialDeriv α (fun u ↦ c • g u) x = c • iterPartialDeriv α g x :=
  iteratedFDerivAlong_const_smul_at (coordDirList 𝕜 α) c g x n hg
    (by rwa [length_coordDirList])

theorem iterPartialDeriv_const_mul {α : MultiIndex d} {c : 𝕜} {g : (Fin d → 𝕜) → 𝕜}
    {x : Fin d → 𝕜} {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g x)
    (hn : (α.degree : ℕ∞ω) ≤ n) :
    iterPartialDeriv α (fun u ↦ c * g u) x = c * iterPartialDeriv α g x := by
  simpa [smul_eq_mul] using iterPartialDeriv_const_smul (c := c) hg hn

private lemma iteratedFDerivAlong_finset_sum_at {ι : Type*} (s : Finset ι)
    (v : List (Fin d → 𝕜)) (g : ι → (Fin d → 𝕜) → F) (x : Fin d → 𝕜) (n : WithTop ℕ∞)
    (hg : ∀ a ∈ s, ContDiffAt 𝕜 n (g a) x) (hv : (v.length : ℕ∞ω) ≤ n) :
    TauCeti.iteratedFDerivAlong 𝕜 v (fun u ↦ ∑ a ∈ s, g a u) x =
      ∑ a ∈ s, TauCeti.iteratedFDerivAlong 𝕜 v (g a) x := by
  induction v generalizing x n with
  | nil => simp [TauCeti.iteratedFDerivAlong_nil]
  | cons w v ih =>
    have hn' : (v.length : ℕ∞ω) + 1 ≤ n := by
      simpa only [List.length_cons, Nat.cast_succ] using hv
    have hev : (fun u ↦ TauCeti.iteratedFDerivAlong 𝕜 v (fun z ↦ ∑ a ∈ s, g a z) u) =ᶠ[𝓝 x]
        fun u ↦ ∑ a ∈ s, TauCeti.iteratedFDerivAlong 𝕜 v (g a) u := by
      have hvc : ∀ a ∈ s, ContDiffAt 𝕜 ((v.length : ℕ) + 1 : ℕ) (g a) x := fun a ha ↦
        (hg a ha).of_le (by exact_mod_cast hn')
      have h_all : ∀ᶠ y in 𝓝 x, ∀ a ∈ s,
          ContDiffAt 𝕜 ((v.length : ℕ) + 1 : ℕ) (g a) y :=
        (eventually_all_finset s).mpr fun a ha ↦ (hvc a ha).eventually (by simp)
      filter_upwards [h_all] with y hy
      exact ih y _ hy (by norm_cast; omega)
    have hdiff : ∀ a ∈ s, DifferentiableAt 𝕜 (TauCeti.iteratedFDerivAlong 𝕜 v (g a)) x :=
      fun a ha ↦ ((hg a ha).iteratedFDerivAlong v (m := 1) (by
        simpa [add_comm] using hn')).differentiableAt one_ne_zero
    rw [TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq]
    have h_fsum : fderiv 𝕜 (fun u ↦ ∑ a ∈ s, TauCeti.iteratedFDerivAlong 𝕜 v (g a) u) x =
        ∑ a ∈ s, fderiv 𝕜 (TauCeti.iteratedFDerivAlong 𝕜 v (g a)) x :=
      fderiv_fun_sum hdiff
    simp [h_fsum, TauCeti.iteratedFDerivAlong_cons_apply]

theorem iterPartialDeriv_finset_sum {ι : Type*} (s : Finset ι) {α : MultiIndex d}
    {g : ι → (Fin d → 𝕜) → F} {x : Fin d → 𝕜} {n : WithTop ℕ∞}
    (hg : ∀ a ∈ s, ContDiffAt 𝕜 n (g a) x) (hn : (α.degree : ℕ∞ω) ≤ n) :
    iterPartialDeriv α (fun u ↦ ∑ a ∈ s, g a u) x = ∑ a ∈ s, iterPartialDeriv α (g a) x :=
  iteratedFDerivAlong_finset_sum_at s (coordDirList 𝕜 α) g x n hg
    (by rwa [length_coordDirList])

end AlgebraicRules

section MonomialDeriv

private lemma partialDeriv_monomial (i : Fin d) (β : MultiIndex d) (x : Fin d → 𝕜) :
    partialDeriv i (fun u : Fin d → 𝕜 ↦ monomial u β) x =
      (β i : 𝕜) * monomial x (β - Pi.single i 1) := by
  classical
  have hsplit : (fun u : Fin d → 𝕜 ↦ monomial u β) =
      fun u ↦ (u i) ^ (β i) * ∏ j ∈ Finset.univ.erase i, (u j) ^ (β j) := by
    ext u
    exact monomial_eq_mul_prod_erase u β i
  have hproj : ∀ j : Fin d, ContDiff 𝕜 ⊤ (fun u : Fin d → 𝕜 ↦ (u j) ^ (β j)) := fun j ↦
    (contDiff_apply 𝕜 (fun _ : Fin d ↦ 𝕜) j).pow (β j)
  have h1 : DifferentiableAt 𝕜 (fun u : Fin d → 𝕜 ↦ (u i) ^ (β i)) x :=
    (hproj i).differentiable (by simp) x
  have h2 : DifferentiableAt 𝕜
      (fun u : Fin d → 𝕜 ↦ ∏ j ∈ Finset.univ.erase i, (u j) ^ (β j)) x :=
    (HasFDerivAt.finsetProd fun j _ ↦ ((hproj j).differentiable (by simp) x).hasFDerivAt)
      |>.differentiableAt
  have hd2 : partialDeriv i
      (fun u : Fin d → 𝕜 ↦ ∏ j ∈ Finset.univ.erase i, (u j) ^ (β j)) x = 0 := by
    rw [partialDeriv_finset_prod _ fun j _ ↦ (hproj j).differentiable (by simp) x]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hc : DifferentiableAt 𝕜 (fun u : Fin d → 𝕜 ↦ u j) x :=
      differentiableAt_pi.mp differentiableAt_id j
    rw [partialDeriv_pow hc (β j), partialDeriv_coord]
    simp [hji]
  have hd1 : partialDeriv i (fun u : Fin d → 𝕜 ↦ (u i) ^ (β i)) x =
      (β i : 𝕜) * (x i) ^ (β i - 1) := by
    have hc : DifferentiableAt 𝕜 (fun u : Fin d → 𝕜 ↦ u i) x :=
      differentiableAt_pi.mp differentiableAt_id i
    rw [partialDeriv_pow hc (β i), partialDeriv_coord]
    simp
  rw [hsplit, partialDeriv_mul h1 h2, hd2, hd1, mul_zero, zero_add]
  have hmono : monomial x (β - Pi.single i 1) =
      (x i) ^ (β i - 1) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (β j) := by
    rw [monomial_eq_mul_prod_erase x (β - Pi.single i 1) i]
    simp only [Pi.sub_apply, Pi.single_eq_same]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Pi.single_eq_of_ne hji]
  rw [hmono]
  ring

private lemma iterate_partialDeriv_monomial (i : Fin d) (k : ℕ) (β : MultiIndex d)
    (x : Fin d → 𝕜) :
    (partialDeriv i)^[k] (fun u : Fin d → 𝕜 ↦ monomial u β) x =
      ((β i).descFactorial k : 𝕜) * monomial x (β - Pi.single i k) := by
  induction k generalizing x with
  | zero =>
    have hsub0 : β - 0 = β := by ext j; simp
    simp [hsub0]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hev : (partialDeriv i)^[k] (fun u : Fin d → 𝕜 ↦ monomial u β) =
        fun u ↦ ((β i).descFactorial k : 𝕜) * monomial u (β - Pi.single i k) := by
      ext u
      exact ih u
    rw [hev]
    have hdiff : DifferentiableAt 𝕜 (fun u : Fin d → 𝕜 ↦ monomial u (β - Pi.single i k)) x :=
      (contDiff_monomial (𝕜 := 𝕜) (n := ⊤) (β - Pi.single i k)).differentiable (by simp) x
    rw [partialDeriv_const_mul hdiff, partialDeriv_monomial]
    have hsub : (β - Pi.single i k) - Pi.single i 1 = β - Pi.single i (k + 1) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [Nat.sub_sub]
      · simp [Pi.single_eq_of_ne hji]
    rw [hsub, Pi.sub_apply, Pi.single_eq_same, ← mul_assoc, ← Nat.cast_mul,
      mul_comm ((β i).descFactorial k), ← Nat.descFactorial_succ]

/-- Explicit formula for any iterated coordinate partial derivative of a monomial `u ↦ u^β` at
an arbitrary point `x : Fin d → 𝕜`. -/
theorem iterPartialDeriv_monomial (α β : MultiIndex d) (x : Fin d → 𝕜) :
    iterPartialDeriv α (fun u : Fin d → 𝕜 ↦ monomial u β) x =
      (∏ i : Fin d, ((β i).descFactorial (α i) : 𝕜)) * monomial x (β - α) := by
  classical
  have haux : ∀ (s : Finset (Fin d)) (γ : MultiIndex d), (∀ i ∉ s, γ i = 0) →
      ∀ x : Fin d → 𝕜,
      iterPartialDeriv γ (fun u : Fin d → 𝕜 ↦ monomial u β) x =
        (∏ i ∈ s, ((β i).descFactorial (γ i) : 𝕜)) * monomial x (β - γ) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro γ hγ x
      have h0 : γ = 0 := funext fun i ↦ hγ i (Finset.notMem_empty i)
      subst h0
      have hsub0 : β - 0 = β := by ext j; simp
      simp [hsub0]
    | @insert i s his ih =>
      intro γ hγ x
      let γ' : MultiIndex d := fun j ↦ if j = i then 0 else γ j
      have hγ' : ∀ j ∉ s, γ' j = 0 := by
        intro j hj
        by_cases hji : j = i
        · simp [γ', hji]
        · have hj_not : j ∉ insert i s := fun hmem ↦
            (Finset.mem_insert.mp hmem).elim hji hj
          simp [γ', hji, hγ j hj_not]
      have hsplit : γ = Pi.single i (γ i) + γ' := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [γ']
        · simp [γ', hji]
      have hmono : ContDiffAt 𝕜 (⊤ : ℕ∞ω) (fun u : Fin d → 𝕜 ↦ monomial u β) x :=
        (contDiff_monomial (𝕜 := 𝕜) (n := ⊤) β).contDiffAt
      have hsub_add : iterPartialDeriv (Pi.single i (γ i) + γ')
          (fun u : Fin d → 𝕜 ↦ monomial u β) x =
          iterPartialDeriv (Pi.single i (γ i))
            (iterPartialDeriv γ' (fun u : Fin d → 𝕜 ↦ monomial u β)) x :=
        (iterPartialDeriv_add hmono (by simp)).symm
      rw [hsplit, hsub_add, iterPartialDeriv_single]
      have hfun : iterPartialDeriv γ' (fun u : Fin d → 𝕜 ↦ monomial u β) =
          fun u ↦ (∏ j ∈ s, ((β j).descFactorial (γ' j) : 𝕜)) * monomial u (β - γ') := by
        ext u
        exact ih γ' hγ' u
      rw [hfun]
      have hcomm : (partialDeriv i)^[γ i]
          (fun u ↦ (∏ j ∈ s, ((β j).descFactorial (γ' j) : 𝕜)) * monomial u (β - γ')) x =
          (∏ j ∈ s, ((β j).descFactorial (γ' j) : 𝕜)) *
            (partialDeriv i)^[γ i] (fun u ↦ monomial u (β - γ')) x := by
        rw [← iterPartialDeriv_single (𝕜 := 𝕜) i (γ i),
          ← iterPartialDeriv_single (𝕜 := 𝕜) i (γ i)]
        exact iterPartialDeriv_const_mul
          ((contDiff_monomial (𝕜 := 𝕜) (n := ⊤) (β - γ')).contDiffAt) (by simp)
      rw [hcomm, iterate_partialDeriv_monomial]
      have hsub : (β - γ') - Pi.single i (γ i) = β - (Pi.single i (γ i) + γ') := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [γ']
        · simp [γ', Pi.single_eq_of_ne hji]
      have hfac : (β - γ') i = β i := by simp [γ']
      have hprod : ∏ j ∈ s, ((β j).descFactorial (γ' j) : 𝕜) =
          ∏ j ∈ s, ((β j).descFactorial (γ j) : 𝕜) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := fun h ↦ his (h ▸ hj)
        simp [γ', hji]
      have hprod' :
          ∏ j ∈ s, ((β j).descFactorial ((Pi.single i (γ i) + γ' : MultiIndex d) j) : 𝕜) =
            ∏ j ∈ s, ((β j).descFactorial (γ j) : 𝕜) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := fun h ↦ his (h ▸ hj)
        simp [γ', hji]
      rw [hsub, hfac, hprod, Finset.prod_insert his, hprod']
      simp only [Pi.add_apply, Pi.single_eq_same, γ', ↓reduceIte, add_zero]
      ring
  simpa using haux Finset.univ α (fun _ h ↦ absurd (Finset.mem_univ _) h) x

/-- Evaluating $\partial^\alpha (u \mapsto u^\beta)$ at $0$ returns $\alpha!$ if $\alpha = \beta$
and $0$ otherwise. -/
theorem iterPartialDeriv_monomial_at_zero (α β : MultiIndex d) :
    iterPartialDeriv α (fun u : Fin d → 𝕜 ↦ monomial u β) (0 : Fin d → 𝕜) =
      if α = β then (α.factorial : 𝕜) else 0 := by
  rw [iterPartialDeriv_monomial, monomial_zero_left]
  by_cases h1 : α = β
  · subst h1
    have hsub0 : α - α = 0 := by ext j; simp
    simp [factorial_def, hsub0, Nat.descFactorial_self]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : β - α = 0
    · have hnot : ¬ α ≤ β := by
        intro hle
        apply h1
        ext i
        exact le_antisymm (hle i) (Nat.sub_eq_zero_iff_le.mp (congrFun h2 i))
      rw [le_iff] at hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      have hz : (β i).descFactorial (α i) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hi
      have hp : (∏ j : Fin d, ((β j).descFactorial (α j) : 𝕜)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz])
      rw [hp, zero_mul]
    · simp [h2]

end MonomialDeriv

end MultiIndex

end CoordinatePartialDeriv

/-! ### 2. Mixed Partial Derivatives on `(Fin d → 𝕜) × 𝕜 → F` and Implicit Functions -/

section MixedPartialDeriv

namespace MultiIndex

private def mixedDirList (𝕜 : Type*) [One 𝕜] [Zero 𝕜] {d : ℕ} (I : MultiIndex d) (r : ℕ) :
    List ((Fin d → 𝕜) × 𝕜) :=
  List.replicate r ((0 : Fin d → 𝕜), (1 : 𝕜)) ++
    (List.finRange d).flatMap fun i ↦ List.replicate (I i) (Pi.single i (1 : 𝕜), (0 : 𝕜))

private lemma length_mixedDirList (𝕜 : Type*) [One 𝕜] [Zero 𝕜] {d : ℕ} (I : MultiIndex d)
    (r : ℕ) :
    (mixedDirList 𝕜 I r).length = r + I.degree := by
  rw [mixedDirList, List.length_append, List.length_replicate, length_flatMap_replicate,
    ← Fin.sum_univ_def, degree_def]

private lemma mixedDirList_add_perm (𝕜 : Type*) [One 𝕜] [Zero 𝕜] {d : ℕ} (I J : MultiIndex d)
    (r s : ℕ) :
    (mixedDirList 𝕜 I r ++ mixedDirList 𝕜 J s).Perm (mixedDirList 𝕜 (I + J) (r + s)) := by
  classical
  rw [List.perm_iff_count]
  intro w
  simp only [mixedDirList, List.count_append]
  have hr : List.count w (List.replicate r ((0 : Fin d → 𝕜), (1 : 𝕜))) +
      List.count w (List.replicate s ((0 : Fin d → 𝕜), (1 : 𝕜))) =
      List.count w (List.replicate (r + s) ((0 : Fin d → 𝕜), (1 : 𝕜))) := by
    simp only [List.count_replicate]
    split_ifs <;> omega
  have hI :
      List.count w ((List.finRange d).flatMap fun i ↦
        List.replicate (I i) (Pi.single i (1 : 𝕜), (0 : 𝕜))) +
      List.count w ((List.finRange d).flatMap fun i ↦
        List.replicate (J i) (Pi.single i (1 : 𝕜), (0 : 𝕜))) =
      List.count w ((List.finRange d).flatMap fun i ↦
        List.replicate ((I + J) i) (Pi.single i (1 : 𝕜), (0 : 𝕜))) := by
    simp only [count_flatMap_replicate]
    induction (List.finRange d) with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
      split_ifs <;> omega
  omega

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {d : ℕ}

/-- Coordinate partial derivative $\partial_{x_i} g(x, y)$ of `g : (Fin d → 𝕜) × 𝕜 → F` in the
`i`-th `x`-coordinate. -/
@[expose] noncomputable def partialCoordX (i : Fin d) (g : (Fin d → 𝕜) × 𝕜 → F)
    (p : (Fin d → 𝕜) × 𝕜) : F :=
  fderiv 𝕜 g p (Pi.single i (1 : 𝕜), (0 : 𝕜))

/-- Partial derivative $\partial_y g(x, y)$ of `g : (Fin d → 𝕜) × 𝕜 → F` in the `y`-coordinate. -/
@[expose] noncomputable def partialCoordY (g : (Fin d → 𝕜) × 𝕜 → F) (p : (Fin d → 𝕜) × 𝕜) : F :=
  fderiv 𝕜 g p ((0 : Fin d → 𝕜), (1 : 𝕜))

theorem partialCoordX_def (i : Fin d) (g : (Fin d → 𝕜) × 𝕜 → F) (p : (Fin d → 𝕜) × 𝕜) :
    partialCoordX i g p = fderiv 𝕜 g p (Pi.single i (1 : 𝕜), (0 : 𝕜)) :=
  rfl

theorem partialCoordY_def (g : (Fin d → 𝕜) × 𝕜 → F) (p : (Fin d → 𝕜) × 𝕜) :
    partialCoordY g p = fderiv 𝕜 g p ((0 : Fin d → 𝕜), (1 : 𝕜)) :=
  rfl

/-- Mixed partial derivative $g_{I y^r}$ on `(Fin d → 𝕜) × 𝕜 → F`. -/
noncomputable def mixedPartialDeriv (I : MultiIndex d) (r : ℕ) (g : (Fin d → 𝕜) × 𝕜 → F) :
    (Fin d → 𝕜) × 𝕜 → F :=
  TauCeti.iteratedFDerivAlong 𝕜 (mixedDirList 𝕜 I r) g

@[simp, grind =]
theorem mixedPartialDeriv_zero_zero (g : (Fin d → 𝕜) × 𝕜 → F) :
    mixedPartialDeriv (0 : MultiIndex d) 0 g = g := by
  have hnil : mixedDirList 𝕜 (0 : MultiIndex d) 0 = [] := by
    simp only [mixedDirList, List.replicate_zero, List.nil_append, Pi.zero_apply]
    exact List.flatMap_eq_nil_iff.mpr (by simp)
  rw [mixedPartialDeriv, hnil, TauCeti.iteratedFDerivAlong_nil]

@[simp, grind =]
theorem mixedPartialDeriv_zero_one (g : (Fin d → 𝕜) × 𝕜 → F) :
    mixedPartialDeriv (0 : MultiIndex d) 1 g = partialCoordY g := by
  have hlist : mixedDirList 𝕜 (0 : MultiIndex d) 1 = [((0 : Fin d → 𝕜), (1 : 𝕜))] := by
    simp only [mixedDirList, List.replicate_one, Pi.zero_apply]
    have hnil : ((List.finRange d).flatMap fun i ↦
        List.replicate 0 (Pi.single i (1 : 𝕜), (0 : 𝕜))) = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ _ ↦ rfl
    rw [hnil, List.append_nil]
  ext p
  rw [mixedPartialDeriv, hlist, TauCeti.iteratedFDerivAlong_cons_apply,
    TauCeti.iteratedFDerivAlong_nil, partialCoordY_def]

@[simp, grind =]
theorem partialCoordY_mixedPartialDeriv (I : MultiIndex d) (r : ℕ)
    (g : (Fin d → 𝕜) × 𝕜 → F) :
    partialCoordY (mixedPartialDeriv I r g) = mixedPartialDeriv I (r + 1) g := by
  ext p
  simp only [mixedPartialDeriv, mixedDirList, List.replicate_succ, List.cons_append,
    TauCeti.iteratedFDerivAlong_cons_apply, partialCoordY_def]

@[simp, grind =]
theorem mixedPartialDeriv_single_one_zero (i : Fin d) (g : (Fin d → 𝕜) × 𝕜 → F) :
    mixedPartialDeriv (Pi.single i 1) 0 g = partialCoordX i g := by
  have hmap :
      ((List.finRange d).flatMap fun j ↦
        List.replicate ((Pi.single i 1 : Fin d → ℕ) j) (Pi.single j (1 : 𝕜), (0 : 𝕜))) =
        [(Pi.single i (1 : 𝕜), (0 : 𝕜))] := by
    have hmem : ∀ l : List (Fin d), l.Nodup → i ∈ l →
        (l.flatMap fun j ↦
          List.replicate ((Pi.single i 1 : Fin d → ℕ) j) (Pi.single j (1 : 𝕜), (0 : 𝕜))) =
          [(Pi.single i (1 : 𝕜), (0 : 𝕜))] := by
      intro l hnd hi
      induction l with
      | nil => cases hi
      | cons j l ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons]
        rcases List.mem_cons.mp hi with hij | hil
        · have hzero :
              (l.flatMap fun j' ↦
                List.replicate ((Pi.single i 1 : Fin d → ℕ) j')
                  (Pi.single j' (1 : 𝕜), (0 : 𝕜))) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro j' hj'
            have hne : j' ≠ i := fun h ↦ hnd.1 (hij ▸ h ▸ hj')
            simp [Pi.single_eq_of_ne hne]
          rw [hzero, List.append_nil, ← hij, Pi.single_eq_same]
          rfl
        · have hne : j ≠ i := fun h ↦ hnd.1 (h ▸ hil)
          simp [Pi.single_eq_of_ne hne, ih hnd.2 hil]
    exact hmem (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i)
  ext p
  simp [mixedPartialDeriv, mixedDirList, hmap, TauCeti.iteratedFDerivAlong_cons_apply,
    TauCeti.iteratedFDerivAlong_nil, partialCoordX_def]

theorem partialCoordX_congr_of_eventuallyEq {i : Fin d} {g₁ g₂ : (Fin d → 𝕜) × 𝕜 → F}
    {p : (Fin d → 𝕜) × 𝕜} (h : g₁ =ᶠ[𝓝 p] g₂) :
    partialCoordX i g₁ p = partialCoordX i g₂ p := by
  simp only [partialCoordX_def, Filter.EventuallyEq.fderiv_eq (𝕜 := 𝕜) h]

theorem partialCoordY_congr_of_eventuallyEq {g₁ g₂ : (Fin d → 𝕜) × 𝕜 → F}
    {p : (Fin d → 𝕜) × 𝕜} (h : g₁ =ᶠ[𝓝 p] g₂) :
    partialCoordY g₁ p = partialCoordY g₂ p := by
  simp only [partialCoordY_def, Filter.EventuallyEq.fderiv_eq (𝕜 := 𝕜) h]

theorem mixedPartialDeriv_congr_of_eventuallyEq {I : MultiIndex d} {r : ℕ}
    {g₁ g₂ : (Fin d → 𝕜) × 𝕜 → F} {p : (Fin d → 𝕜) × 𝕜} (h : g₁ =ᶠ[𝓝 p] g₂) :
    mixedPartialDeriv I r g₁ p = mixedPartialDeriv I r g₂ p :=
  (h.iteratedFDerivAlong (𝕜 := 𝕜) (mixedDirList 𝕜 I r)).eq_of_nhds

theorem contDiffAt_partialCoordX {i : Fin d} {g : (Fin d → 𝕜) × 𝕜 → F} {p : (Fin d → 𝕜) × 𝕜}
    {m n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g p) (hmn : m + 1 ≤ n) :
    ContDiffAt 𝕜 m (partialCoordX i g) p := by
  rw [← mixedPartialDeriv_single_one_zero (𝕜 := 𝕜) i, mixedPartialDeriv]
  exact hg.iteratedFDerivAlong _ (by simpa [length_mixedDirList] using hmn)

theorem contDiffAt_partialCoordY {g : (Fin d → 𝕜) × 𝕜 → F} {p : (Fin d → 𝕜) × 𝕜}
    {m n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g p) (hmn : m + 1 ≤ n) :
    ContDiffAt 𝕜 m (partialCoordY g) p := by
  rw [← mixedPartialDeriv_zero_one (𝕜 := 𝕜), mixedPartialDeriv]
  exact hg.iteratedFDerivAlong _ (by simpa [length_mixedDirList] using hmn)

theorem contDiffAt_mixedPartialDeriv {I : MultiIndex d} {r : ℕ} {g : (Fin d → 𝕜) × 𝕜 → F}
    {p : (Fin d → 𝕜) × 𝕜} {m n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g p)
    (hmn : m + (I.degree + r : ℕ) ≤ n) :
    ContDiffAt 𝕜 m (mixedPartialDeriv I r g) p := by
  rw [mixedPartialDeriv]
  exact hg.iteratedFDerivAlong _ (by rwa [length_mixedDirList, add_comm r I.degree])

theorem mixedPartialDeriv_add {I J : MultiIndex d} {r s : ℕ} {g : (Fin d → 𝕜) × 𝕜 → F}
    {p : (Fin d → 𝕜) × 𝕜} {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g p)
    (hn : minSmoothness 𝕜 (I.degree + r + (J.degree + s)) ≤ n) :
    mixedPartialDeriv I r (mixedPartialDeriv J s g) p =
      mixedPartialDeriv (I + J) (r + s) g p := by
  rw [mixedPartialDeriv, mixedPartialDeriv, ← TauCeti.iteratedFDerivAlong_append,
    mixedPartialDeriv]
  refine (mixedDirList_add_perm 𝕜 I J r s).iteratedFDerivAlong_eq_of_contDiffAt hg ?_
  have hlen : (mixedDirList 𝕜 I r ++ mixedDirList 𝕜 J s).length =
      I.degree + r + (J.degree + s) := by
    simp only [List.length_append, length_mixedDirList]
    omega
  rwa [hlen]

theorem partialCoordX_mixedPartialDeriv {i : Fin d} {I : MultiIndex d} {r : ℕ}
    {g : (Fin d → 𝕜) × 𝕜 → F} {p : (Fin d → 𝕜) × 𝕜} {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g p)
    (hn : minSmoothness 𝕜 (I.degree + r + 1) ≤ n) :
    partialCoordX i (mixedPartialDeriv I r g) p =
      mixedPartialDeriv (I + Pi.single i 1) r g p := by
  rw [← mixedPartialDeriv_single_one_zero (𝕜 := 𝕜) i, add_comm I]
  simpa using mixedPartialDeriv_add (I := Pi.single i 1) (J := I) (r := 0) (s := r) hg
    (by simpa [degree_single, add_comm, add_assoc] using hn)

theorem mixedPartialDeriv_partialCoordX {i : Fin d} {I : MultiIndex d} {r : ℕ}
    {g : (Fin d → 𝕜) × 𝕜 → F} {p : (Fin d → 𝕜) × 𝕜} {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g p)
    (hn : minSmoothness 𝕜 (I.degree + r + 1) ≤ n) :
    mixedPartialDeriv I r (partialCoordX i g) p =
      mixedPartialDeriv (I + Pi.single i 1) r g p := by
  rw [← mixedPartialDeriv_single_one_zero (𝕜 := 𝕜) i]
  exact mixedPartialDeriv_add (I := I) (J := Pi.single i 1) (r := r) (s := 0) hg
    (by simpa [degree_single] using hn)

theorem mixedPartialDeriv_partialCoordY {I : MultiIndex d} {r : ℕ}
    {g : (Fin d → 𝕜) × 𝕜 → F} {p : (Fin d → 𝕜) × 𝕜} {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g p)
    (hn : minSmoothness 𝕜 (I.degree + r + 1) ≤ n) :
    mixedPartialDeriv I r (partialCoordY g) p = mixedPartialDeriv I (r + 1) g p := by
  rw [← mixedPartialDeriv_zero_one (𝕜 := 𝕜)]
  simpa using mixedPartialDeriv_add (I := I) (J := 0) (r := r) (s := 1) hg (by simpa using hn)

theorem partialCoordX_eq_partialDeriv_slice {i : Fin d} {g : (Fin d → 𝕜) × 𝕜 → F}
    {x : Fin d → 𝕜} {y : 𝕜} (hg : DifferentiableAt 𝕜 g (x, y)) :
    partialCoordX i g (x, y) = partialDeriv i (fun u ↦ g (u, y)) x := by
  have hsec : HasFDerivAt (fun u : Fin d → 𝕜 ↦ (u, y))
      (ContinuousLinearMap.inl 𝕜 (Fin d → 𝕜) 𝕜) x :=
    hasFDerivAt_id x |>.prodMk (hasFDerivAt_const y x)
  have hcomp := hg.hasFDerivAt.comp x hsec
  have hfn : (g ∘ fun u ↦ (u, y)) = fun u ↦ g (u, y) := rfl
  rw [hfn] at hcomp
  rw [partialDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, partialCoordX_def]

theorem partialCoordY_eq_deriv_slice {g : (Fin d → 𝕜) × 𝕜 → F}
    {x : Fin d → 𝕜} {y : 𝕜} (hg : DifferentiableAt 𝕜 g (x, y)) :
    partialCoordY g (x, y) = deriv (fun v ↦ g (x, v)) y := by
  have hsec : HasFDerivAt (fun v : 𝕜 ↦ (x, v)) (ContinuousLinearMap.inr 𝕜 (Fin d → 𝕜) 𝕜) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hcomp := hg.hasFDerivAt.comp y hsec
  have hfn : (g ∘ fun v ↦ (x, v)) = fun v ↦ g (x, v) := rfl
  rw [hfn] at hcomp
  rw [← fderiv_apply_one_eq_deriv, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, partialCoordY_def]

/-- Section chain rule: differentiating `u ↦ g (u, ψ u)` along coordinate `x_i` yields
`∂_{x_i} g (x, ψ x) + ∂_i ψ x • ∂_y g (x, ψ x)`. -/
theorem partialDeriv_comp_section {i : Fin d} {g : (Fin d → 𝕜) × 𝕜 → F} {ψ : (Fin d → 𝕜) → 𝕜}
    {x : Fin d → 𝕜} (hg : DifferentiableAt 𝕜 g (x, ψ x)) (hψ : DifferentiableAt 𝕜 ψ x) :
    partialDeriv i (fun u ↦ g (u, ψ u)) x =
      partialCoordX i g (x, ψ x) + partialDeriv i ψ x • partialCoordY g (x, ψ x) := by
  have hpair : HasFDerivAt (fun u ↦ (u, ψ u))
      ((ContinuousLinearMap.id 𝕜 (Fin d → 𝕜)).prod (fderiv 𝕜 ψ x)) x :=
    (hasFDerivAt_id x).prodMk hψ.hasFDerivAt
  have hcomp := hg.hasFDerivAt.comp x hpair
  have hfn : (g ∘ fun u ↦ (u, ψ u)) = fun u ↦ g (u, ψ u) := rfl
  rw [hfn] at hcomp
  rw [partialDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  have hsplit : (Pi.single i (1 : 𝕜), fderiv 𝕜 ψ x (Pi.single i (1 : 𝕜))) =
      (Pi.single i (1 : 𝕜), (0 : 𝕜)) + partialDeriv i ψ x • ((0 : Fin d → 𝕜), (1 : 𝕜)) := by
    ext j <;> simp [partialDeriv_def]
  rw [hsplit, map_add, map_smul, partialCoordX_def, partialCoordY_def]

/-- Scalar specialization of `partialDeriv_comp_section`. -/
theorem partialDeriv_comp_section_scalar {i : Fin d} {g : (Fin d → 𝕜) × 𝕜 → 𝕜}
    {ψ : (Fin d → 𝕜) → 𝕜} {x : Fin d → 𝕜} (hg : DifferentiableAt 𝕜 g (x, ψ x))
    (hψ : DifferentiableAt 𝕜 ψ x) :
    partialDeriv i (fun u ↦ g (u, ψ u)) x =
      partialCoordX i g (x, ψ x) + partialCoordY g (x, ψ x) * partialDeriv i ψ x := by
  rw [partialDeriv_comp_section hg hψ, smul_eq_mul, mul_comm]

private lemma mixedPartialDeriv_eq_iterPartialDeriv_zero_aux {r : ℕ} {g : (Fin d → 𝕜) × 𝕜 → F}
    {x : Fin d → 𝕜} {y : 𝕜} {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g (x, y))
    (hr : (r : ℕ∞ω) ≤ n) :
    mixedPartialDeriv 0 r g (x, y) = iteratedDeriv r (fun v ↦ g (x, v)) y := by
  induction r generalizing y n with
  | zero => simp
  | succ r ih =>
    have hr' : (r : ℕ∞ω) + 1 ≤ n := by simpa using hr
    have hg1 : ContDiffAt 𝕜 ((r : ℕ) + 1 : ℕ) g (x, y) := hg.of_le (by exact_mod_cast hr')
    have hev : (fun v ↦ mixedPartialDeriv 0 r g (x, v)) =ᶠ[𝓝 y]
        fun v ↦ iteratedDeriv r (fun w ↦ g (x, w)) v := by
      have ht : ContinuousAt (fun v : 𝕜 ↦ (x, v)) y :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [ht.eventually (hg1.eventually (by simp))] with v hv
      exact ih hv (by norm_cast; omega)
    have hm_diff : DifferentiableAt 𝕜 (mixedPartialDeriv 0 r g) (x, y) :=
      (contDiffAt_mixedPartialDeriv hg (m := 1) (by simpa [add_comm] using hr')).differentiableAt
        one_ne_zero
    rw [← partialCoordY_mixedPartialDeriv, partialCoordY_eq_deriv_slice hm_diff,
      hev.deriv_eq, iteratedDeriv_succ]

private lemma iteratedFDerivAlong_map_inl {v : List (Fin d → 𝕜)} {H : (Fin d → 𝕜) × 𝕜 → F}
    {x : Fin d → 𝕜} {y : 𝕜} (hH : ContDiffAt 𝕜 (v.length : ℕ) H (x, y)) :
    TauCeti.iteratedFDerivAlong 𝕜 (v.map fun w ↦ (w, (0 : 𝕜))) H (x, y) =
      TauCeti.iteratedFDerivAlong 𝕜 v (fun u ↦ H (u, y)) x := by
  induction v generalizing x with
  | nil => simp [TauCeti.iteratedFDerivAlong_nil]
  | cons w v ih =>
    have ht : ContinuousAt (fun u : Fin d → 𝕜 ↦ (u, y)) x :=
      continuousAt_id.prodMk continuousAt_const
    have hHv : ∀ᶠ u in 𝓝 x, ContDiffAt 𝕜 (v.length : ℕ) H (u, y) := by
      filter_upwards [ht.eventually (hH.eventually (by simp))] with u hu
      exact hu.of_le (by norm_cast; simp)
    have hev :
        (fun u ↦ TauCeti.iteratedFDerivAlong 𝕜 (v.map fun z ↦ (z, (0 : 𝕜))) H (u, y)) =ᶠ[𝓝 x]
          fun u ↦ TauCeti.iteratedFDerivAlong 𝕜 v (fun z ↦ H (z, y)) u := by
      filter_upwards [hHv] with u hu
      exact ih hu
    have hdiff : DifferentiableAt 𝕜
        (TauCeti.iteratedFDerivAlong 𝕜 (v.map fun z ↦ (z, (0 : 𝕜))) H) (x, y) := by
      refine (hH.iteratedFDerivAlong _ (m := 1) ?_).differentiableAt one_ne_zero
      simp [List.length_cons, add_comm]
    have hsec : HasFDerivAt (fun u : Fin d → 𝕜 ↦ (u, y))
        (ContinuousLinearMap.inl 𝕜 (Fin d → 𝕜) 𝕜) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have hcomp := hdiff.hasFDerivAt.comp x hsec
    have hfn : (TauCeti.iteratedFDerivAlong 𝕜 (v.map fun z ↦ (z, (0 : 𝕜))) H ∘
        fun u ↦ (u, y)) =
        fun u ↦ TauCeti.iteratedFDerivAlong 𝕜 (v.map fun z ↦ (z, (0 : 𝕜))) H (u, y) := rfl
    rw [hfn] at hcomp
    rw [List.map_cons, TauCeti.iteratedFDerivAlong_cons_apply,
      TauCeti.iteratedFDerivAlong_cons_apply, ← hev.fderiv_eq,
      hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

/-- Identification of `mixedPartialDeriv I r g (x, y)` with `iterPartialDeriv I` of the
`r`-th `y`-derivative at `(x, y)` under `minSmoothness 𝕜 (I.degree + r) ≤ n`. -/
theorem mixedPartialDeriv_eq_iterPartialDeriv_iteratedDeriv {I : MultiIndex d} {r : ℕ}
    {g : (Fin d → 𝕜) × 𝕜 → F} {x : Fin d → 𝕜} {y : 𝕜} {n : WithTop ℕ∞}
    (hg : ContDiffAt 𝕜 n g (x, y)) (hn : minSmoothness 𝕜 (I.degree + r) ≤ n) :
    mixedPartialDeriv I r g (x, y) =
      iterPartialDeriv I (fun u ↦ iteratedDeriv r (fun v ↦ g (u, v)) y) x := by
  have hcomm : mixedPartialDeriv I r g (x, y) =
      mixedPartialDeriv I 0 (mixedPartialDeriv 0 r g) (x, y) := by
    rw [mixedPartialDeriv_add (I := I) (J := 0) (r := 0) (s := r) hg (by simpa using hn),
      add_zero, zero_add]
  rw [hcomm]
  have hg_slice : ContDiffAt 𝕜 (I.degree : ℕ) (mixedPartialDeriv 0 r g) (x, y) := by
    refine contDiffAt_mixedPartialDeriv hg ?_
    simpa [add_comm] using le_minSmoothness.trans hn
  have hev_slice : (fun u ↦ mixedPartialDeriv 0 r g (u, y)) =ᶠ[𝓝 x]
      fun u ↦ iteratedDeriv r (fun v ↦ g (u, v)) y := by
    have ht : ContinuousAt (fun u : Fin d → 𝕜 ↦ (u, y)) x :=
      continuousAt_id.prodMk continuousAt_const
    have hg' : ContDiffAt 𝕜 ((I.degree + r : ℕ) : ℕ∞ω) g (x, y) :=
      hg.of_le (le_minSmoothness.trans hn)
    have hne_top : ((I.degree + r : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by
      intro h
      exact ENat.natCast_ne_top (I.degree + r) (WithTop.coe_inj.mp h)
    filter_upwards [ht.eventually (hg'.eventually hne_top)] with u hu
    exact mixedPartialDeriv_eq_iterPartialDeriv_zero_aux hu (by norm_cast; omega)
  have hlist : mixedDirList 𝕜 I 0 =
      (coordDirList 𝕜 I).map (fun w ↦ (w, (0 : 𝕜))) := by
    simp only [mixedDirList, List.replicate_zero, List.nil_append, coordDirList, List.map_flatMap,
      List.map_replicate]
  rw [mixedPartialDeriv, hlist, iteratedFDerivAlong_map_inl
    (by simpa [length_coordDirList] using hg_slice)]
  exact iterPartialDeriv_congr_of_eventuallyEq hev_slice

/-- Mixed partial derivative of a product monomial `(x, y) ↦ x^J * y^k` at `(0, 0)`. -/
theorem mixedPartialDeriv_monomial_at_zero (I J : MultiIndex d) (r k : ℕ) :
    mixedPartialDeriv I r (fun p : (Fin d → 𝕜) × 𝕜 ↦ monomial p.1 J * p.2 ^ k)
      ((0 : Fin d → 𝕜), (0 : 𝕜)) =
      if I = J ∧ r = k then (I.factorial * r.factorial : 𝕜) else 0 := by
  have hsmooth : ContDiffAt 𝕜 (⊤ : ℕ∞ω)
      (fun p : (Fin d → 𝕜) × 𝕜 ↦ monomial p.1 J * p.2 ^ k) (0, 0) :=
    ((contDiff_monomial (𝕜 := 𝕜) (n := ⊤) J).comp contDiff_fst).mul
      ((contDiff_snd.pow k) : ContDiff 𝕜 ⊤ _) |>.contDiffAt
  rw [mixedPartialDeriv_eq_iterPartialDeriv_iteratedDeriv hsmooth (by simp)]
  have hpoly : (fun u : Fin d → 𝕜 ↦
      iteratedDeriv r (fun v : 𝕜 ↦ monomial u J * v ^ k) 0) =
      fun u ↦ (if r = k then (r.factorial : 𝕜) else 0) * monomial u J := by
    ext u
    rw [iteratedDeriv_const_mul_field (monomial u J) (fun v : 𝕜 ↦ v ^ k)]
    have hpow : ∀ m (y : 𝕜), iteratedDeriv m (fun v : 𝕜 ↦ v ^ k) y =
        (k.descFactorial m : 𝕜) * y ^ (k - m) := by
      intro m
      induction m with
      | zero => intro y; simp
      | succ m ih =>
        intro y
        rw [iteratedDeriv_succ]
        have hfn : iteratedDeriv m (fun v : 𝕜 ↦ v ^ k) =
            fun v : 𝕜 ↦ (k.descFactorial m : 𝕜) * v ^ (k - m) := funext ih
        have hderiv : deriv (fun v : 𝕜 ↦ v ^ (k - m)) y =
            ((k - m : ℕ) : 𝕜) * y ^ (k - m - 1) := by
          simp
        rw [hfn, deriv_const_mul _ (differentiableAt_id.pow (k - m)), hderiv,
          ← mul_assoc, ← Nat.cast_mul, mul_comm (k.descFactorial m), ← Nat.descFactorial_succ,
          Nat.sub_sub]
    rw [hpow r 0]
    rcases Nat.lt_trichotomy r k with hlt | rfl | hgt
    · have hne : r ≠ k := Nat.ne_of_lt hlt
      have hpos : k - r ≠ 0 := by omega
      simp [hne, zero_pow hpos]
    · simp [Nat.descFactorial_self, mul_comm]
    · have hne : r ≠ k := Nat.ne_of_gt hgt
      have h0 : k.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
      simp [hne, h0]
  rw [hpoly, iterPartialDeriv_const_mul ((contDiff_monomial (𝕜 := 𝕜) (n := ⊤) J).contDiffAt)
    (by simp), iterPartialDeriv_monomial_at_zero]
  by_cases hI : I = J <;> by_cases hr : r = k <;> simp [hI, hr, mul_comm]

end MultiIndex

end MixedPartialDeriv

section ImplicitDerivative

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

open MultiIndex

namespace ContDiffAt

/-- When `partialCoordY f p ≠ 0` for `f : (Fin d → 𝕜) × 𝕜 → 𝕜`, the vertical differential
`fderiv 𝕜 f p ∘L .inr 𝕜 (Fin d → 𝕜) 𝕜` is an invertible continuous linear map `𝕜 →L[𝕜] 𝕜`. -/
theorem isInvertible_comp_inr_of_partialCoordY_ne_zero
    {f : (Fin d → 𝕜) × 𝕜 → 𝕜} {p : (Fin d → 𝕜) × 𝕜} (hy : partialCoordY f p ≠ 0) :
    (fderiv 𝕜 f p ∘L .inr 𝕜 (Fin d → 𝕜) 𝕜).IsInvertible := by
  let a : 𝕜 := partialCoordY f p
  let e : 𝕜 ≃L[𝕜] 𝕜 := ContinuousLinearEquiv.ofContinuousLinearMap
    (a • ContinuousLinearMap.id 𝕜 𝕜) (a⁻¹ • ContinuousLinearMap.id 𝕜 𝕜)
    (by ext; simp [a, inv_mul_cancel₀ hy])
    (by ext; simp [a, mul_inv_cancel₀ hy])
  refine ⟨e, ?_⟩
  ext
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, e]
  change (a • ContinuousLinearMap.id 𝕜 𝕜) 1 = fderiv 𝕜 f p (0, 1)
  simp [a, partialCoordY_def]

/-- First partial derivative formula for Mathlib's `ContDiffAt.implicitFunction`:
`∂_i y(x₀) = -(∂_{x_i} f (x₀, y₀) / ∂_y f (x₀, y₀))`. -/
theorem implicitFunction_partialDeriv {f : (Fin d → 𝕜) × 𝕜 → 𝕜}
    {p : (Fin d → 𝕜) × 𝕜} {n : ℕ∞ω} (cdf : ContDiffAt 𝕜 n f p) (pn : n ≠ 0)
    (if₂ : (fderiv 𝕜 f p ∘L .inr 𝕜 (Fin d → 𝕜) 𝕜).IsInvertible) (i : Fin d) :
    partialDeriv i (cdf.implicitFunction pn if₂) p.1 =
      -(partialCoordX i f p / partialCoordY f p) := by
  have hy_diff : DifferentiableAt 𝕜 (cdf.implicitFunction pn if₂) p.1 :=
    (cdf.hasStrictFDerivAt_implicitFunction pn if₂).hasFDerivAt.differentiableAt
  have hf_diff : DifferentiableAt 𝕜 f p := cdf.differentiableAt pn
  have hp_eq : (p.1, cdf.implicitFunction pn if₂ p.1) = p := by
    rw [cdf.implicitFunction_apply_self pn if₂]
  have hcomp_zero : partialDeriv i (fun u ↦ f (u, cdf.implicitFunction pn if₂ u)) p.1 = 0 := by
    have hev : (fun u ↦ f (u, cdf.implicitFunction pn if₂ u)) =ᶠ[𝓝 p.1] fun _ ↦ f p :=
      cdf.eventually_apply_implicitFunction pn if₂
    rw [partialDeriv_congr_of_eventuallyEq hev, partialDeriv_const]
  rw [partialDeriv_comp_section_scalar (hp_eq.symm ▸ hf_diff) hy_diff, hp_eq] at hcomp_zero
  have hy_ne : partialCoordY f p ≠ 0 := by
    intro h0
    have hL : (fderiv 𝕜 f p ∘L .inr 𝕜 (Fin d → 𝕜) 𝕜) 1 = 0 := by
      simpa [partialCoordY_def] using h0
    exact one_ne_zero ((injective_iff_map_eq_zero _).mp if₂.injective 1 hL)
  rw [eq_neg_iff_add_eq_zero, div_eq_mul_inv]
  have h1 : partialDeriv i (cdf.implicitFunction pn if₂) p.1 * partialCoordY f p +
      partialCoordX i f p = 0 := by
    linear_combination hcomp_zero
  calc
    partialDeriv i (cdf.implicitFunction pn if₂) p.1 + partialCoordX i f p * (partialCoordY f p)⁻¹
        = (partialDeriv i (cdf.implicitFunction pn if₂) p.1 * partialCoordY f p +
            partialCoordX i f p) * (partialCoordY f p)⁻¹ := by
          field_simp
    _ = 0 := by rw [h1, zero_mul]

/-- Neighborhood version of `ContDiffAt.implicitFunction_partialDeriv` in a neighborhood of `p.1`,
ensuring both nonvanishing of `∂_y f(x, y(x))` and the quotient derivative identity. -/
theorem eventually_implicitFunction_partialDeriv
    {f : (Fin d → 𝕜) × 𝕜 → 𝕜} {p : (Fin d → 𝕜) × 𝕜} {n : ℕ∞ω}
    (cdf : ContDiffAt 𝕜 n f p) (pn : n ≠ 0)
    (if₂ : (fderiv 𝕜 f p ∘L .inr 𝕜 (Fin d → 𝕜) 𝕜).IsInvertible) (i : Fin d) :
    ∀ᶠ x in 𝓝 p.1,
      partialCoordY f (x, cdf.implicitFunction pn if₂ x) ≠ 0 ∧
        partialDeriv i (cdf.implicitFunction pn if₂) x =
          -(partialCoordX i f (x, cdf.implicitFunction pn if₂ x) /
            partialCoordY f (x, cdf.implicitFunction pn if₂ x)) := by
  let y := cdf.implicitFunction pn if₂
  have h1n : (1 : ℕ∞ω) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr pn
  have hy_c1 : ContDiffAt 𝕜 1 y p.1 := (cdf.contDiffAt_implicitFunction pn if₂).of_le h1n
  have hf_c1 : ContDiffAt 𝕜 1 f p := cdf.of_le h1n
  have hy_nhd : ∀ᶠ x in 𝓝 p.1, ContDiffAt 𝕜 1 y x := hy_c1.eventually (by simp)
  have hf_nhd : ∀ᶠ q in 𝓝 p, ContDiffAt 𝕜 1 f q := hf_c1.eventually (by simp)
  have hy_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p := cdf.eventually_apply_implicitFunction pn if₂
  have hcont_y : ContinuousAt y p.1 := hy_c1.continuousAt
  have hpair_cont : ContinuousAt (fun x ↦ (x, y x)) p.1 := continuousAt_id.prodMk hcont_y
  have hpair_self : (p.1, y p.1) = p := by
    dsimp [y]
    rw [cdf.implicitFunction_apply_self pn if₂]
  have hf_nhd_self : ∀ᶠ q in 𝓝 (p.1, y p.1), ContDiffAt 𝕜 1 f q := by
    rwa [hpair_self]
  have hf_nhd_x : ∀ᶠ x in 𝓝 p.1, ContDiffAt 𝕜 1 f (x, y x) :=
    hpair_cont.tendsto hf_nhd_self
  have hy_ne0 : partialCoordY f p ≠ 0 := by
    intro h0
    have hL : (fderiv 𝕜 f p ∘L .inr 𝕜 (Fin d → 𝕜) 𝕜) 1 = 0 := by
      simpa [partialCoordY_def] using h0
    exact one_ne_zero ((injective_iff_map_eq_zero _).mp if₂.injective 1 hL)
  have hy_ne0' : partialCoordY f (p.1, y p.1) ≠ 0 := by
    rwa [hpair_self]
  have hcont_fy : ContinuousAt (partialCoordY f) p :=
    (contDiffAt_partialCoordY hf_c1 (m := 0) (by simp)).continuousAt
  have hcont_fy' : ContinuousAt (partialCoordY f) (p.1, y p.1) := by
    rwa [hpair_self]
  have hfy_ne : ∀ᶠ x in 𝓝 p.1, partialCoordY f (x, y x) ≠ 0 :=
    (ContinuousAt.comp (g := partialCoordY f) (f := fun x ↦ (x, y x))
      hcont_fy' hpair_cont).eventually_ne hy_ne0'
  have hev_const : ∀ᶠ x in 𝓝 p.1, (fun u ↦ f (u, y u)) =ᶠ[𝓝 x] fun _ ↦ f p :=
    eventually_eventuallyEq_nhds.mpr hy_eq
  filter_upwards [hy_nhd, hf_nhd_x, hfy_ne, hev_const] with x hyx hfx hne hconst
  refine ⟨hne, ?_⟩
  have hcomp_zero : partialDeriv i (fun u ↦ f (u, y u)) x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hconst, partialDeriv_const]
  rw [partialDeriv_comp_section_scalar (hfx.differentiableAt one_ne_zero)
    (hyx.differentiableAt one_ne_zero)] at hcomp_zero
  change partialDeriv i y x = -(partialCoordX i f (x, y x) / partialCoordY f (x, y x))
  rw [eq_neg_iff_add_eq_zero]
  field_simp [hne]
  linear_combination hcomp_zero

end ContDiffAt

end ImplicitDerivative

/-! ### 4. Concrete Domain Witnesses -/

section Witnesses

namespace MultiIndex

/-- Non-degenerate mixed second partial derivative check on `(Fin 2 → ℝ) × ℝ → ℝ`. -/
theorem exists_nondegenerate_mixedPartialDeriv :
    ∃ g : (Fin 2 → ℝ) × ℝ → ℝ,
      mixedPartialDeriv ![1, 1] 1 g (0, 0) = 1 := by
  refine ⟨fun p ↦ monomial p.1 ![1, 1] * p.2 ^ 1, ?_⟩
  rw [mixedPartialDeriv_monomial_at_zero]
  simp [factorial_def]

/-- Non-degenerate implicit-function partial derivative witness for $f(x_0, x_1, y) =
x_0 + 2 x_1 + y^2 + y$ at $((0, 0), 0)$. -/
theorem exists_nondegenerate_implicitFunction_partialDeriv :
    ∃ f : (Fin 2 → ℝ) × ℝ → ℝ,
      partialCoordY f (0, 0) = 1 ∧
      partialCoordX 0 f (0, 0) = 1 ∧
      partialCoordX 1 f (0, 0) = 2 := by
  let f : (Fin 2 → ℝ) × ℝ → ℝ := fun p ↦ p.1 0 + 2 * p.1 1 + p.2 ^ 2 + p.2
  have hc0 : DifferentiableAt ℝ (fun u : Fin 2 → ℝ ↦ u 0) 0 :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hc1 : DifferentiableAt ℝ (fun u : Fin 2 → ℝ ↦ u 1) 0 :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hd : DifferentiableAt ℝ f (0, 0) := by
    fun_prop
  refine ⟨f, ?_, ?_, ?_⟩
  · have hfn : (fun v : ℝ ↦ f (0, v)) = fun v ↦ v ^ 2 + v := by
      ext v
      simp [f]
    rw [partialCoordY_eq_deriv_slice hd, hfn]
    norm_num
  · have hfn : (fun u : Fin 2 → ℝ ↦ f (u, 0)) = fun u ↦ u 0 + 2 * u 1 := by
      ext u
      simp [f]
    rw [partialCoordX_eq_partialDeriv_slice hd, hfn,
      partialDeriv_add hc0 (hc1.const_mul 2),
      partialDeriv_const_mul hc1,
      partialDeriv_coord, partialDeriv_coord]
    norm_num
  · have hfn : (fun u : Fin 2 → ℝ ↦ f (u, 0)) = fun u ↦ u 0 + 2 * u 1 := by
      ext u
      simp [f]
    rw [partialCoordX_eq_partialDeriv_slice hd, hfn,
      partialDeriv_add hc0 (hc1.const_mul 2),
      partialDeriv_const_mul hc1,
      partialDeriv_coord, partialDeriv_coord]
    norm_num

end MultiIndex

end Witnesses

end
