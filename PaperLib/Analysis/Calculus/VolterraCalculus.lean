/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Time-Ordered Operator Products and Volterra Functional Calculus

Foundational infrastructure for non-commutative time-ordered products and functional
differentiation with respect to conjugate-complex path perturbations on `[0, t]`:

1. **Time-ordered products (`VolterraCalculus.timeInsert`, `VolterraCalculus.timeSort`,
   `VolterraCalculus.timeOrder`)**: insertion sort in descending order of real time coordinates
   followed by product evaluation in any ring `A`, permutation invariance for pairwise-distinct
   times (`VolterraCalculus.timeOrder_perm`) and equal-time-equal-value lists
   (`VolterraCalculus.timeOrder_perm_of_eq_snd`), chronological factorization rules
   (`VolterraCalculus.timeOrder_cons_of_le`, `VolterraCalculus.timeOrder_cons_of_gt`,
   `VolterraCalculus.timeOrder_cons_of_lt`, `VolterraCalculus.timeOrder_append_of_gt`,
   `VolterraCalculus.timeOrder_ofFn_of_antitone`), submultiplicative norm estimates
   (`VolterraCalculus.norm_timeOrder_le`, `VolterraCalculus.norm_timeOrder_le_of_ne_nil`,
   `VolterraCalculus.norm_timeOrder_le_of_norm_one`), and continuity away from equal-time
   diagonals (`VolterraCalculus.continuousOn_timeOrder`).
2. **Volterra functional derivatives (`VolterraCalculus.HasVolterraDerivAt`)**: directional
   Gâteaux-type derivative at `z : ℝ → ℂ` along continuous test variations `η : ℝ → ℂ` represented
   against `starRingEnd ℂ (η s)` on `[0, t]`, uniqueness on `(0, t)` and `[0, t]`
   (`VolterraCalculus.HasVolterraDerivAt.eqOn_Ioo`,
   `VolterraCalculus.HasVolterraDerivAt.eqOn_Icc`), linearity and continuous linear operator
   composition, term-by-term differentiation of uniformly convergent series
   (`VolterraCalculus.hasVolterraDerivAt_tsum`,
   `VolterraCalculus.hasVolterraDerivAt_tsum_of_const_deriv`), conjugate-linear integral and
   multivariate cube-monomial differentiation (`VolterraCalculus.hasVolterraDerivAt_cubeMonomial`,
   `VolterraCalculus.hasVolterraDerivAt_cubeMonomial_symm`), and concrete benchmark witnesses.

## Main declarations

* `VolterraCalculus.timeInsert`, `VolterraCalculus.timeSort`, `VolterraCalculus.timeOrder`,
  `VolterraCalculus.timeOrder_def`, `VolterraCalculus.timeOrder_nil`,
  `VolterraCalculus.timeOrder_singleton`, `VolterraCalculus.timeOrder_perm`,
  `VolterraCalculus.timeOrder_perm_of_eq_snd`, `VolterraCalculus.timeOrder_cons_of_le`,
  `VolterraCalculus.timeOrder_cons_of_gt`, `VolterraCalculus.timeOrder_cons_of_lt`,
  `VolterraCalculus.timeOrder_append_of_gt`, `VolterraCalculus.timeOrder_ofFn_of_antitone`,
  `VolterraCalculus.norm_timeOrder_le`, `VolterraCalculus.norm_timeOrder_le_of_ne_nil`,
  `VolterraCalculus.norm_timeOrder_le_of_norm_one`, `VolterraCalculus.continuousOn_timeOrder`.
* `VolterraCalculus.HasVolterraDerivAt`, `VolterraCalculus.hasVolterraDerivAt_iff`,
  `VolterraCalculus.HasVolterraDerivAt.continuousOn`,
  `VolterraCalculus.HasVolterraDerivAt.hasDerivAt`,
  `VolterraCalculus.HasVolterraDerivAt.congr_deriv`,
  `VolterraCalculus.HasVolterraDerivAt.eqOn_Ioo`,
  `VolterraCalculus.HasVolterraDerivAt.eqOn_Icc`, `VolterraCalculus.hasVolterraDerivAt_zero`,
  `VolterraCalculus.hasVolterraDerivAt_const`, `VolterraCalculus.HasVolterraDerivAt.add`,
  `VolterraCalculus.HasVolterraDerivAt.sub`, `VolterraCalculus.HasVolterraDerivAt.neg`,
  `VolterraCalculus.HasVolterraDerivAt.const_smul`, `VolterraCalculus.HasVolterraDerivAt.clm_apply`,
  `VolterraCalculus.hasVolterraDerivAt_finset_sum`, `VolterraCalculus.hasVolterraDerivAt_tsum`,
  `VolterraCalculus.hasVolterraDerivAt_tsum_of_const_deriv`,
  `VolterraCalculus.hasVolterraDerivAt_integral_conj_smul`,
  `VolterraCalculus.hasVolterraDerivAt_cubeMonomial`,
  `VolterraCalculus.hasVolterraDerivAt_cubeMonomial_symm`,
  `VolterraCalculus.hasVolterraDerivAt_benchmark_pos`,
  `VolterraCalculus.not_hasVolterraDerivAt_benchmark_neg`,
  `VolterraCalculus.timeOrder_matrix_witness`.

## References

* Zhenning Cai, Quanhui Zhu, *A General First- and Second-Order Numerical Solver for
  Non-Markovian Quantum State Diffusion*, arXiv:2607.25427 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ComplexConjugate ENNReal NNReal

namespace VolterraCalculus

/-! ### 1. Time-Ordered Operator Products -/

section TimeOrder

/-- Insert a time-tagged element `(t, a)` into a list of time-tagged elements sorted in
descending order of time, placing `(t, a)` before `(s, b)` iff `s ≤ t`. -/
def timeInsert {A : Type*} (p : ℝ × A) : List (ℝ × A) → List (ℝ × A)
  | [] => [p]
  | q :: qs => if q.1 ≤ p.1 then p :: q :: qs else q :: timeInsert p qs

@[simp, grind =]
theorem timeInsert_nil {A : Type*} (p : ℝ × A) : timeInsert p [] = [p] := rfl

/-- Unfolding equation for `VolterraCalculus.timeInsert` on a cons list. -/
theorem timeInsert_cons {A : Type*} (p q : ℝ × A) (qs : List (ℝ × A)) :
    timeInsert p (q :: qs) =
      if q.1 ≤ p.1 then p :: q :: qs else q :: timeInsert p qs := rfl

/-- If the head of `qs` has time `q.1 ≤ p.1`, `timeInsert p` prepends `p`. -/
theorem timeInsert_cons_of_le {A : Type*} {p q : ℝ × A} (qs : List (ℝ × A))
    (h : q.1 ≤ p.1) : timeInsert p (q :: qs) = p :: q :: qs := by
  simp [timeInsert, h]

/-- If the head of `qs` has time `p.1 < q.1`, `timeInsert p` recurses into the tail. -/
theorem timeInsert_cons_of_lt {A : Type*} {p q : ℝ × A} (qs : List (ℝ × A))
    (h : p.1 < q.1) : timeInsert p (q :: qs) = q :: timeInsert p qs := by
  simp [timeInsert, not_le.mpr h]

/-- Inserting an element preserves list membership up to permutation. -/
theorem perm_timeInsert {A : Type*} (p : ℝ × A) (xs : List (ℝ × A)) :
    (timeInsert p xs).Perm (p :: xs) := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    dsimp [timeInsert]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons q ih).trans (List.Perm.swap p q qs)

/-- `timeInsert` preserves descending order of the first coordinate. -/
theorem pairwise_timeInsert {A : Type*} {p : ℝ × A} {xs : List (ℝ × A)}
    (hxs : xs.Pairwise (fun x y ↦ y.1 ≤ x.1)) :
    (timeInsert p xs).Pairwise (fun x y ↦ y.1 ≤ x.1) := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    dsimp [timeInsert]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hxs⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h
      · exact (List.rel_of_pairwise_cons hxs hy').trans h
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih (List.pairwise_cons.mp hxs).2⟩
      have hy' := (perm_timeInsert p qs).mem_iff.mp hy
      rcases List.mem_cons.mp hy' with rfl | hy''
      · exact le_of_lt (lt_of_not_ge h)
      · exact List.rel_of_pairwise_cons hxs hy''

/-- Sort a list of time-tagged elements in descending order of their `ℝ` time coordinate via
insertion sort. -/
def timeSort {A : Type*} (xs : List (ℝ × A)) : List (ℝ × A) :=
  xs.foldr timeInsert []

@[simp, grind =]
theorem timeSort_nil {A : Type*} : timeSort ([] : List (ℝ × A)) = [] := rfl

@[simp, grind =]
theorem timeSort_cons {A : Type*} (p : ℝ × A) (xs : List (ℝ × A)) :
    timeSort (p :: xs) = timeInsert p (timeSort xs) := rfl

/-- Definitional relation between `VolterraCalculus.timeSort` and `List.foldr`. -/
theorem timeSort_eq_foldr {A : Type*} (xs : List (ℝ × A)) :
    timeSort xs = xs.foldr timeInsert [] := rfl

/-- `timeSort xs` is a permutation of `xs`. -/
theorem perm_timeSort {A : Type*} (xs : List (ℝ × A)) : (timeSort xs).Perm xs := by
  induction xs with
  | nil => simp
  | cons p xs ih => exact (perm_timeInsert p (timeSort xs)).trans (ih.cons p)

/-- `timeSort xs` is sorted in descending order of the `ℝ` time coordinate. -/
theorem pairwise_timeSort {A : Type*} (xs : List (ℝ × A)) :
    (timeSort xs).Pairwise (fun x y ↦ y.1 ≤ x.1) := by
  induction xs with
  | nil => simp
  | cons p xs ih => exact pairwise_timeInsert ih

/-- Two permutations whose equal-time entries have equal second coordinates produce the exact
same `timeSort` output. -/
theorem timeSort_perm_eq_of_eq_snd {A : Type*} {l₁ l₂ : List (ℝ × A)} (hperm : l₁.Perm l₂)
    (heq : ∀ p ∈ l₁, ∀ q ∈ l₁, p.1 = q.1 → p.2 = q.2) :
    timeSort l₁ = timeSort l₂ := by
  set s₁ := timeSort l₁
  set s₂ := timeSort l₂
  have hs_perm : s₁.Perm s₂ := (perm_timeSort l₁).trans (hperm.trans (perm_timeSort l₂).symm)
  refine hs_perm.eq_of_pairwise ?_ (pairwise_timeSort l₁) (pairwise_timeSort l₂)
  intro a b ha hb hab hba
  have h1 : a.1 = b.1 := le_antisymm hba hab
  have ha' : a ∈ l₁ := (perm_timeSort l₁).mem_iff.mp ha
  have hb' : b ∈ l₁ := (perm_timeSort l₁).mem_iff.mp (hs_perm.symm.mem_iff.mp hb)
  exact Prod.ext h1 (heq a ha' b hb' h1)

/-- Two permutations with pairwise distinct time coordinates produce the exact same
`timeSort` output. -/
theorem timeSort_perm_eq {A : Type*} {l₁ l₂ : List (ℝ × A)} (hperm : l₁.Perm l₂)
    (hnodup : (l₁.map Prod.fst).Nodup) : timeSort l₁ = timeSort l₂ := by
  refine timeSort_perm_eq_of_eq_snd hperm fun p hp q hq hpq ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp (List.pairwise_map.mp hnodup) i j hi hj hlt) hpq
    · exact (List.pairwise_iff_getElem.mp (List.pairwise_map.mp hnodup) j i hj hi hlt) hpq.symm
  subst hij
  rfl

/-- Time-ordered product of a list of time-tagged elements `(t, a)` in a ring `A`, defined by
sorting in descending order of time `t` via `timeInsert` and taking the product of the second
coordinates. -/
def timeOrder {A : Type*} [Ring A] (xs : List (ℝ × A)) : A :=
  ((xs.foldr timeInsert []).map Prod.snd).prod

/-- Definitional equation for `VolterraCalculus.timeOrder`. -/
theorem timeOrder_def {A : Type*} [Ring A] (xs : List (ℝ × A)) :
    timeOrder xs = ((xs.foldr timeInsert []).map Prod.snd).prod := rfl

@[simp, grind =]
theorem timeOrder_nil {A : Type*} [Ring A] : timeOrder ([] : List (ℝ × A)) = 1 := rfl

@[simp, grind =]
theorem timeOrder_singleton {A : Type*} [Ring A] (t : ℝ) (a : A) :
    timeOrder [(t, a)] = a := by
  simp [timeOrder]

/-- Permutation invariance of `timeOrder` when all time coordinates are pairwise distinct. -/
theorem timeOrder_perm {A : Type*} [Ring A] {l₁ l₂ : List (ℝ × A)}
    (hperm : l₁.Perm l₂) (hnodup : (l₁.map Prod.fst).Nodup) :
    timeOrder l₁ = timeOrder l₂ := by
  simp only [timeOrder, ← timeSort_eq_foldr, timeSort_perm_eq hperm hnodup]

/-- Permutation invariance of `timeOrder` when equal-time entries carry identical second
coordinates. -/
theorem timeOrder_perm_of_eq_snd {A : Type*} [Ring A] {l₁ l₂ : List (ℝ × A)}
    (hperm : l₁.Perm l₂) (heq : ∀ p ∈ l₁, ∀ q ∈ l₁, p.1 = q.1 → p.2 = q.2) :
    timeOrder l₁ = timeOrder l₂ := by
  simp only [timeOrder, ← timeSort_eq_foldr, timeSort_perm_eq_of_eq_snd hperm heq]

/-- Prepending an element `(t, a)` whose time dominates all times in `xs` multiplies on the
left. -/
theorem timeOrder_cons_of_le {A : Type*} [Ring A] (t : ℝ) (a : A) (xs : List (ℝ × A))
    (h : ∀ p ∈ xs, p.1 ≤ t) : timeOrder ((t, a) :: xs) = a * timeOrder xs := by
  have hmem : ∀ p ∈ timeSort xs, p.1 ≤ t :=
    fun p hp ↦ h p ((perm_timeSort xs).mem_iff.mp hp)
  have hins : timeInsert (t, a) (timeSort xs) = (t, a) :: timeSort xs := by
    cases hxs : timeSort xs with
    | nil => rfl
    | cons q qs =>
      have hq : q.1 ≤ t := hmem q (hxs ▸ List.mem_cons_self)
      exact timeInsert_cons_of_le qs hq
  simp only [timeOrder, ← timeSort_eq_foldr, timeSort_cons, hins, List.map_cons, List.prod_cons]

/-- Prepending an element `(t, a)` strictly later than all times in `xs` multiplies on the
left. -/
theorem timeOrder_cons_of_gt {A : Type*} [Ring A] (t : ℝ) (a : A) (xs : List (ℝ × A))
    (h : ∀ p ∈ xs, p.1 < t) : timeOrder ((t, a) :: xs) = a * timeOrder xs :=
  timeOrder_cons_of_le t a xs (fun p hp ↦ le_of_lt (h p hp))

private lemma timeInsert_eq_append_of_lt {A : Type*} {p : ℝ × A} {ys : List (ℝ × A)}
    (h : ∀ q ∈ ys, p.1 < q.1) : timeInsert p ys = ys ++ [p] := by
  induction ys with
  | nil => rfl
  | cons q qs ih =>
    have hq : p.1 < q.1 := h q List.mem_cons_self
    rw [timeInsert_cons_of_lt qs hq, ih (fun r hr ↦ h r (List.mem_cons_of_mem q hr)),
      List.cons_append]

/-- Prepending an element `(s, a)` strictly earlier than all times in `xs` multiplies on the
right. -/
theorem timeOrder_cons_of_lt {A : Type*} [Ring A] (s : ℝ) (a : A) (xs : List (ℝ × A))
    (h : ∀ p ∈ xs, s < p.1) : timeOrder ((s, a) :: xs) = timeOrder xs * a := by
  have hmem : ∀ q ∈ timeSort xs, s < q.1 :=
    fun q hq ↦ h q ((perm_timeSort xs).mem_iff.mp hq)
  rw [timeOrder, ← timeSort_eq_foldr, timeSort_cons, timeInsert_eq_append_of_lt hmem]
  simp [timeOrder, ← timeSort_eq_foldr]

private lemma timeInsert_append_of_le {A : Type*} {p : ℝ × A} {us zs : List (ℝ × A)}
    (h : ∀ q ∈ zs, q.1 ≤ p.1) : timeInsert p (us ++ zs) = timeInsert p us ++ zs := by
  induction us with
  | nil =>
    cases zs with
    | nil => rfl
    | cons q qs =>
      have hq : q.1 ≤ p.1 := h q List.mem_cons_self
      simp [timeInsert, hq]
  | cons u us ih =>
    dsimp [timeInsert]
    split_ifs
    · rfl
    · rw [ih, List.cons_append]

private lemma foldr_timeInsert_eq_append {A : Type*} (xs zs : List (ℝ × A))
    (h : ∀ p ∈ xs, ∀ q ∈ zs, q.1 ≤ p.1) :
    xs.foldr timeInsert zs = xs.foldr timeInsert [] ++ zs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldr_cons]
    rw [ih (fun x hx q hq ↦ h x (List.mem_cons_of_mem p hx) q hq)]
    exact timeInsert_append_of_le (fun q hq ↦ h p List.mem_cons_self q hq)

/-- Chronological concatenation: if every element of `xs` has time strictly greater than every
element of `ys`, then `timeOrder (xs ++ ys) = timeOrder xs * timeOrder ys`. -/
theorem timeOrder_append_of_gt {A : Type*} [Ring A] (xs ys : List (ℝ × A))
    (h : ∀ p ∈ xs, ∀ q ∈ ys, q.1 < p.1) :
    timeOrder (xs ++ ys) = timeOrder xs * timeOrder ys := by
  have hle : ∀ p ∈ xs, ∀ q ∈ ys.foldr timeInsert [], q.1 ≤ p.1 := by
    intro p hp q hq
    have hq' : q ∈ ys := (perm_timeSort ys).mem_iff.mp hq
    exact le_of_lt (h p hp q hq')
  simp only [timeOrder, List.foldr_append, foldr_timeInsert_eq_append xs _ hle, List.map_append,
    List.prod_append]

/-- When a `Fin k`-indexed family of times `τ` is antitone (`j > i → τ j ≤ τ i`), `timeOrder`
evaluates to the ordered list product `(List.ofFn a).prod`. -/
theorem timeOrder_ofFn_of_antitone {A : Type*} [Ring A] {k : ℕ} (τ : Fin k → ℝ) (a : Fin k → A)
    (hτ : ∀ i j : Fin k, i < j → τ j ≤ τ i) :
    timeOrder (List.ofFn fun j : Fin k ↦ (τ j, a j)) = (List.ofFn a).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons]
    rw [timeOrder_cons_of_le]
    · congr 1
      exact ih (fun j ↦ τ j.succ) (fun j ↦ a j.succ)
        (fun i j hij ↦ hτ i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
    · intro p hp
      rcases List.mem_ofFn.mp hp with ⟨j, rfl⟩
      exact hτ 0 j.succ (Fin.succ_pos j)

private lemma norm_list_prod_le {A : Type*} [NormedRing A] (l : List A) :
    ‖l.prod‖ ≤ max 1 ‖(1 : A)‖ * (l.map norm).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons]
    calc
      ‖a * l.prod‖ ≤ ‖a‖ * ‖l.prod‖ := norm_mul_le a l.prod
      _ ≤ ‖a‖ * (max 1 ‖(1 : A)‖ * (l.map norm).prod) :=
        mul_le_mul_of_nonneg_left ih (norm_nonneg a)
      _ = max 1 ‖(1 : A)‖ * (‖a‖ * (l.map norm).prod) := by ring

private lemma norm_list_prod_le_of_ne_nil {A : Type*} [NormedRing A] (l : List A)
    (hl : l ≠ []) : ‖l.prod‖ ≤ (l.map norm).prod := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      simp only [List.prod_cons, List.map_cons]
      calc
        ‖a * (b :: l').prod‖ ≤ ‖a‖ * ‖(b :: l').prod‖ := norm_mul_le a _
        _ ≤ ‖a‖ * ((b :: l').map norm).prod :=
          mul_le_mul_of_nonneg_left (ih (List.cons_ne_nil b l')) (norm_nonneg a)

/-- Norm bound for `timeOrder xs` in any `NormedRing A`, accounting for `‖(1 : A)‖` on empty
lists (e.g. `‖(1 : H →L[ℂ] H)‖ = 0` when `H` is subsingleton). -/
theorem norm_timeOrder_le {A : Type*} [NormedRing A] (xs : List (ℝ × A)) :
    ‖timeOrder xs‖ ≤ max 1 ‖(1 : A)‖ * (xs.map fun p ↦ ‖p.2‖).prod := by
  have hperm : ((timeSort xs).map fun p ↦ ‖p.2‖).Perm (xs.map fun p ↦ ‖p.2‖) :=
    (perm_timeSort xs).map (fun p ↦ ‖p.2‖)
  have hprod : ((timeSort xs).map Prod.snd |>.map norm).prod =
      (xs.map fun p ↦ ‖p.2‖).prod := by
    rw [List.map_map]
    exact hperm.prod_eq
  simpa only [timeOrder, ← timeSort_eq_foldr, hprod] using
    norm_list_prod_le ((timeSort xs).map Prod.snd)

/-- Sharp submultiplicative norm bound for `timeOrder xs` on any nonempty list `xs` in a
`NormedRing A` without requiring `NormOneClass A`. -/
theorem norm_timeOrder_le_of_ne_nil {A : Type*} [NormedRing A] (xs : List (ℝ × A))
    (hxs : xs ≠ []) : ‖timeOrder xs‖ ≤ (xs.map fun p ↦ ‖p.2‖).prod := by
  have hne : (timeSort xs).map Prod.snd ≠ [] := by
    intro h
    have h1 : timeSort xs = [] := List.map_eq_nil_iff.mp h
    have hlen := (perm_timeSort xs).length_eq
    rw [h1, List.length_nil] at hlen
    exact hxs (List.eq_nil_of_length_eq_zero hlen.symm)
  have hperm : ((timeSort xs).map fun p ↦ ‖p.2‖).Perm (xs.map fun p ↦ ‖p.2‖) :=
    (perm_timeSort xs).map (fun p ↦ ‖p.2‖)
  have hprod : ((timeSort xs).map Prod.snd |>.map norm).prod =
      (xs.map fun p ↦ ‖p.2‖).prod := by
    rw [List.map_map]
    exact hperm.prod_eq
  simpa only [timeOrder, ← timeSort_eq_foldr, hprod] using
    norm_list_prod_le_of_ne_nil ((timeSort xs).map Prod.snd) hne

/-- Sharp submultiplicative norm bound for `timeOrder xs` when `‖(1 : A)‖ = 1`. -/
theorem norm_timeOrder_le_of_norm_one {A : Type*} [NormedRing A] [NormOneClass A]
    (xs : List (ℝ × A)) : ‖timeOrder xs‖ ≤ (xs.map fun p ↦ ‖p.2‖).prod := by
  simpa using norm_timeOrder_le xs

private lemma continuousWithinAt_list_prod_ofFn {X A : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [Monoid A] [ContinuousMul A] {k : ℕ} {f : Fin k → X → A}
    {S : Set X} {x₀ : X} (hf : ∀ j, ContinuousWithinAt (f j) S x₀) :
    ContinuousWithinAt (fun x ↦ (List.ofFn fun j : Fin k ↦ f j x).prod) S x₀ := by
  induction k with
  | zero => simp [continuousWithinAt_const]
  | succ k ih =>
    simp_rw [List.ofFn_succ, List.prod_cons]
    exact (hf 0).mul (ih fun j ↦ hf j.succ)

/-- Continuity of `x ↦ timeOrder (List.ofFn fun i : Fin k ↦ (t i x, op i x))` on any set `S`
where the time coordinates `t i x` are pairwise distinct. -/
theorem continuousOn_timeOrder {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [Ring A] [ContinuousMul A] {k : ℕ} {t : Fin k → X → ℝ} {op : Fin k → X → A} {S : Set X}
    (ht : ∀ i, ContinuousOn (t i) S) (hop : ∀ i, ContinuousOn (op i) S)
    (hpair : ∀ x ∈ S, Pairwise (fun i j ↦ t i x ≠ t j x)) :
    ContinuousOn (fun x ↦ timeOrder (List.ofFn fun i : Fin k ↦ (t i x, op i x))) S := by
  intro x₀ hx₀
  let σ : Equiv.Perm (Fin k) := Tuple.sortDesc (fun i ↦ t i x₀)
  have hanti : Antitone (fun j : Fin k ↦ t (σ j) x₀) :=
    Tuple.antitone_sortDesc (fun i ↦ t i x₀)
  have hstrict : ∀ i j : Fin k, i < j → t (σ j) x₀ < t (σ i) x₀ := by
    intro i j hij
    exact lt_of_le_of_ne (hanti hij.le) (fun h ↦ hpair x₀ hx₀ (σ.injective.ne hij.ne) h.symm)
  let U : Set X := S ∩ {x | ∀ i j : Fin k, i < j → t (σ j) x < t (σ i) x}
  have hU_nhds : U ∈ 𝓝[S] x₀ := by
    have hsub : U = S ∩ ⋂ p ∈ (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)),
        {x | t (σ p.2) x < t (σ p.1) x} := by
      ext x
      simp [U]
    rw [hsub]
    refine Filter.inter_mem self_mem_nhdsWithin
      ((Filter.biInter_mem (Finset.finite_toSet _)).mpr fun p hp ↦ ?_)
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hcont_sub : ContinuousWithinAt (fun x ↦ t (σ p.1) x - t (σ p.2) x) S x₀ :=
      (ht (σ p.1) x₀ hx₀).sub (ht (σ p.2) x₀ hx₀)
    have hpos : 0 < t (σ p.1) x₀ - t (σ p.2) x₀ := sub_pos.mpr (hstrict p.1 p.2 hp')
    have hev : ∀ᶠ x in 𝓝[S] x₀, 0 < t (σ p.1) x - t (σ p.2) x :=
      hcont_sub.eventually (Ioi_mem_nhds hpos)
    exact hev.mono fun x hx ↦ sub_pos.mp hx
  have hcont_prod : ContinuousWithinAt (fun x ↦ (List.ofFn fun j : Fin k ↦ op (σ j) x).prod)
      S x₀ :=
    continuousWithinAt_list_prod_ofFn fun j ↦ hop (σ j) x₀ hx₀
  refine hcont_prod.congr_of_eventuallyEq (Filter.Eventually.mono hU_nhds fun x hx ↦ ?_) ?_
  · dsimp only
    have hperm : (List.ofFn fun i : Fin k ↦ (t i x, op i x)).Perm
        (List.ofFn fun j : Fin k ↦ (t (σ j) x, op (σ j) x)) :=
      (σ.ofFn_comp_perm (fun i ↦ (t i x, op i x))).symm
    have hnodup : ((List.ofFn fun i : Fin k ↦ (t i x, op i x)).map Prod.fst).Nodup := by
      rw [List.map_ofFn]
      exact List.nodup_ofFn.mpr fun _ _ hij ↦ by_contra fun hne ↦ hpair x hx.1 hne hij
    rw [timeOrder_perm hperm hnodup]
    exact timeOrder_ofFn_of_antitone (fun j ↦ t (σ j) x) (fun j ↦ op (σ j) x)
      (fun i j hij ↦ le_of_lt (hx.2 i j hij))
  · have hperm0 : (List.ofFn fun i : Fin k ↦ (t i x₀, op i x₀)).Perm
        (List.ofFn fun j : Fin k ↦ (t (σ j) x₀, op (σ j) x₀)) :=
      (σ.ofFn_comp_perm (fun i ↦ (t i x₀, op i x₀))).symm
    have hnodup0 : ((List.ofFn fun i : Fin k ↦ (t i x₀, op i x₀)).map Prod.fst).Nodup := by
      rw [List.map_ofFn]
      exact List.nodup_ofFn.mpr fun _ _ hij ↦ by_contra fun hne ↦ hpair x₀ hx₀ hne hij
    rw [timeOrder_perm hperm0 hnodup0]
    exact timeOrder_ofFn_of_antitone (fun j ↦ t (σ j) x₀) (fun j ↦ op (σ j) x₀)
      (fun i j hij ↦ hanti hij.le)

end TimeOrder

/-! ### 2. Volterra Functional Derivative -/

section VolterraDeriv

/-- Volterra functional derivative of `F : (ℝ → ℂ) → E` at `z : ℝ → ℂ` with respect to
`starRingEnd ℂ ∘ z` on `[0, t]`: `g : ℝ → E` is continuous on `[0, t]` and for every
continuous test function `η : ℝ → ℂ`, the directional perturbation `ε ↦ F (z + ε • η)` has
real derivative `∫ s in 0..t, (starRingEnd ℂ (η s)) • g s` at `ε = 0`. -/
def HasVolterraDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : (ℝ → ℂ) → E) (z : ℝ → ℂ) (t : ℝ) (g : ℝ → E) : Prop :=
  ContinuousOn g (Set.Icc 0 t) ∧
    ∀ η : ℝ → ℂ, Continuous η →
      HasDerivAt (fun ε : ℝ ↦ F (fun r ↦ z r + (ε : ℂ) * η r))
        (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g s) 0

/-- Characterization of `VolterraCalculus.HasVolterraDerivAt`. -/
theorem hasVolterraDerivAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : (ℝ → ℂ) → E) (z : ℝ → ℂ) (t : ℝ) (g : ℝ → E) :
    HasVolterraDerivAt F z t g ↔
      ContinuousOn g (Set.Icc 0 t) ∧
        ∀ η : ℝ → ℂ, Continuous η →
          HasDerivAt (fun ε : ℝ ↦ F (fun r ↦ z r + (ε : ℂ) * η r))
            (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g s) 0 :=
  Iff.rfl

/-- Continuity on `[0, t]` of a Volterra functional derivative. -/
theorem HasVolterraDerivAt.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} {g : ℝ → E}
    (h : HasVolterraDerivAt F z t g) : ContinuousOn g (Set.Icc 0 t) :=
  h.1

/-- Directional real derivative at `ε = 0` associated with `HasVolterraDerivAt`. -/
theorem HasVolterraDerivAt.hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} {g : ℝ → E}
    (h : HasVolterraDerivAt F z t g) {η : ℝ → ℂ} (hη : Continuous η) :
    HasDerivAt (fun ε : ℝ ↦ F (fun r ↦ z r + (ε : ℂ) * η r))
      (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g s) 0 :=
  h.2 η hη

/-- Congruence of `HasVolterraDerivAt` under replacement of `g` by an equal function on `[0, t]`
when `0 ≤ t`. -/
theorem HasVolterraDerivAt.congr_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) {g₁ g₂ : ℝ → E}
    (h : HasVolterraDerivAt F z t g₁) (hcont : ContinuousOn g₂ (Set.Icc 0 t))
    (heq : Set.EqOn g₁ g₂ (Set.Icc 0 t)) : HasVolterraDerivAt F z t g₂ := by
  refine ⟨hcont, fun η hη ↦ ?_⟩
  have hint : ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g₁ s =
      ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g₂ s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [heq hs]
  exact hint ▸ h.2 η hη

/-- Uniqueness of the Volterra functional derivative on the open interval `(0, t)` for any
`t ≥ 0`. -/
theorem HasVolterraDerivAt.eqOn_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} {g₁ g₂ : ℝ → E}
    (ht : 0 ≤ t) (h₁ : HasVolterraDerivAt F z t g₁) (h₂ : HasVolterraDerivAt F z t g₂) :
    Set.EqOn g₁ g₂ (Set.Ioo 0 t) := by
  intro s₀ hs₀
  by_contra hne
  let h : ℝ → E := fun s ↦ g₁ s - g₂ s
  have hh_ne : h s₀ ≠ 0 := sub_ne_zero.mpr hne
  have hr₀ : 0 < ‖h s₀‖ := norm_pos_iff.mpr hh_ne
  have hcont : ContinuousOn h (Set.Icc 0 t) := h₁.continuousOn.sub h₂.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont s₀
    (Set.Ioo_subset_Icc_self hs₀) (‖h s₀‖ / 4) (by linarith)
  let rad : ℝ := min (s₀ / 2) (min ((t - s₀) / 2) (δ / 2))
  have hrad_pos : 0 < rad :=
    lt_min (half_pos hs₀.1) (lt_min (half_pos (sub_pos.mpr hs₀.2)) (half_pos hδ_pos))
  let a : ℝ := s₀ - rad
  let b : ℝ := s₀ + rad
  have ha_pos : 0 < a := by
    have : rad ≤ s₀ / 2 := min_le_left _ _
    linarith [hs₀.1]
  have hb_lt : b < t := by
    have : rad ≤ (t - s₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hs₀.2]
  have hab : a < b := by linarith
  have hIcc_sub : Set.Icc a b ⊆ Set.Icc 0 t :=
    fun s hs ↦ ⟨le_trans ha_pos.le hs.1, le_trans hs.2 hb_lt.le⟩
  have hball : ∀ s ∈ Set.Icc a b, ‖h s - h s₀‖ < ‖h s₀‖ / 4 := by
    intro s hs
    rw [← dist_eq_norm]
    apply hδ s (hIcc_sub hs)
    rw [Real.dist_eq, abs_sub_lt_iff]
    have hrad_le : rad ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    constructor <;> linarith [hs.1, hs.2]
  let φ : ℝ → ℝ := fun s ↦ max 0 (1 - |s - s₀| / rad)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_nonneg : ∀ s, 0 ≤ φ s := fun s ↦ le_max_left 0 _
  have hφ_le_a : ∀ s ≤ a, φ s = 0 := by
    intro s hs
    have habs : rad ≤ |s - s₀| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact max_eq_left (sub_nonpos.mpr ((one_le_div hrad_pos).mpr habs))
  have hφ_ge_b : ∀ s ≥ b, φ s = 0 := by
    intro s hs
    have habs : rad ≤ |s - s₀| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact max_eq_left (sub_nonpos.mpr ((one_le_div hrad_pos).mpr habs))
  have hφ_pos_mid : 0 < φ s₀ := by
    simp [φ]
  have hI_pos : 0 < ∫ s in a..b, φ s := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hφ_nonneg)
      (hφ_cont.integrableOn_Icc)).mpr ?_
    rw [Measure.restrict_apply hφ_cont.isOpen_support.measurableSet]
    have hopen : IsOpen (Function.support φ ∩ Set.Ioo a b) :=
      hφ_cont.isOpen_support.inter isOpen_Ioo
    have hne_supp : (Function.support φ ∩ Set.Ioo a b).Nonempty :=
      ⟨s₀, Function.mem_support.mpr hφ_pos_mid.ne', ⟨by linarith, by linarith⟩⟩
    exact lt_of_lt_of_le (hopen.measure_pos volume hne_supp)
      (measure_mono (Set.inter_subset_inter_right (Function.support φ)
        Set.Ioo_subset_Icc_self))
  let I : ℝ := ∫ s in a..b, φ s
  let η : ℝ → ℂ := fun s ↦ (φ s : ℂ)
  have hη_cont : Continuous η := Complex.continuous_ofReal.comp hφ_cont
  have hd1 := h₁.hasDerivAt hη_cont
  have hd2 := h₂.hasDerivAt hη_cont
  have hint_eq : (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g₁ s) =
      ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g₂ s :=
    HasDerivAt.unique hd1 hd2
  have hint1 : IntervalIntegrable (fun s ↦ (starRingEnd ℂ (η s)) • g₁ s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact (Complex.continuous_conj.comp hη_cont).continuousOn.smul h₁.continuousOn
  have hint2 : IntervalIntegrable (fun s ↦ (starRingEnd ℂ (η s)) • g₂ s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact (Complex.continuous_conj.comp hη_cont).continuousOn.smul h₂.continuousOn
  have hint_zero : (∫ s in (0 : ℝ)..t, (φ s : ℝ) • h s) = 0 := by
    have hsub := intervalIntegral.integral_sub hint1 hint2
    rw [hint_eq, sub_self] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [η, Complex.conj_ofReal, Complex.coe_smul, h, smul_sub]
  have hint_ab : (∫ s in a..b, (φ s : ℝ) • h s) = 0 := by
    have hcont_prod : ContinuousOn (fun s ↦ (φ s : ℝ) • h s) (Set.Icc 0 t) :=
      hφ_cont.continuousOn.smul hcont
    have hi0a : IntervalIntegrable (fun s ↦ (φ s : ℝ) • h s) volume 0 a :=
      (hcont_prod.mono (Set.uIcc_subset_Icc (left_mem_Icc.mpr ht)
        (hIcc_sub (left_mem_Icc.mpr hab.le)))).intervalIntegrable
    have hiab : IntervalIntegrable (fun s ↦ (φ s : ℝ) • h s) volume a b :=
      (hcont_prod.mono (Set.uIcc_of_le hab.le ▸ hIcc_sub)).intervalIntegrable
    have hibt : IntervalIntegrable (fun s ↦ (φ s : ℝ) • h s) volume b t :=
      (hcont_prod.mono (Set.uIcc_subset_Icc (hIcc_sub (right_mem_Icc.mpr hab.le))
        (right_mem_Icc.mpr ht))).intervalIntegrable
    have hsplit : (∫ s in (0 : ℝ)..t, (φ s : ℝ) • h s) =
        (∫ s in (0 : ℝ)..a, (φ s : ℝ) • h s) +
        (∫ s in a..b, (φ s : ℝ) • h s) +
        (∫ s in b..t, (φ s : ℝ) • h s) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi0a.trans hiab) hibt,
        ← intervalIntegral.integral_add_adjacent_intervals hi0a hiab]
    have h0a : (∫ s in (0 : ℝ)..a, (φ s : ℝ) • h s) = 0 := by
      rw [intervalIntegral.integral_of_le ha_pos.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      simp [hφ_le_a s hs.2]
    have hbt : (∫ s in b..t, (φ s : ℝ) • h s) = 0 := by
      rw [intervalIntegral.integral_of_le hb_lt.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      simp [hφ_ge_b s hs.1.le]
    rw [hint_zero, h0a, hbt, zero_add, add_zero] at hsplit
    exact hsplit.symm
  have hnorm_est : I * ‖h s₀‖ ≤ I * (‖h s₀‖ / 4) := by
    have h1 : I • h s₀ = ∫ s in a..b, (φ s : ℝ) • h s₀ := by
      rw [intervalIntegral.integral_smul_const]
    have h2 : ‖I • h s₀‖ = ‖∫ s in a..b, (φ s : ℝ) • (h s - h s₀)‖ := by
      have hsub_int : (∫ s in a..b, (φ s : ℝ) • (h s - h s₀)) =
          (∫ s in a..b, (φ s : ℝ) • h s) - (∫ s in a..b, (φ s : ℝ) • h s₀) := by
        simp_rw [smul_sub]
        refine intervalIntegral.integral_sub ?_ ?_
        · exact ((hφ_cont.continuousOn.smul hcont).mono
            (Set.uIcc_of_le hab.le ▸ hIcc_sub)).intervalIntegrable
        · exact (hφ_cont.continuousOn.smul continuousOn_const).intervalIntegrable
      rw [hsub_int, hint_ab, zero_sub, norm_neg, h1]
    have h3 : ‖∫ s in a..b, (φ s : ℝ) • (h s - h s₀)‖ ≤
        ∫ s in a..b, φ s * (‖h s₀‖ / 4) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab.le
        (Eventually.of_forall fun s hs ↦ ?_)
        (hφ_cont.continuousOn.mul continuousOn_const).intervalIntegrable
      rw [norm_smul, Real.norm_of_nonneg (hφ_nonneg s)]
      exact mul_le_mul_of_nonneg_left (hball s (Set.Ioc_subset_Icc_self hs)).le (hφ_nonneg s)
    rw [intervalIntegral.integral_mul_const] at h3
    rw [norm_smul, Real.norm_of_nonneg hI_pos.le] at h2
    exact h2 ▸ h3
  have hle : ‖h s₀‖ ≤ ‖h s₀‖ / 4 := (mul_le_mul_iff_right₀ hI_pos).mp hnorm_est
  linarith

/-- Uniqueness of the Volterra functional derivative on `[0, t]` whenever `t > 0`. -/
theorem HasVolterraDerivAt.eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} {g₁ g₂ : ℝ → E}
    (ht : 0 < t) (h₁ : HasVolterraDerivAt F z t g₁) (h₂ : HasVolterraDerivAt F z t g₂) :
    Set.EqOn g₁ g₂ (Set.Icc 0 t) := by
  have heq : Set.EqOn g₁ g₂ (Set.Ioo 0 t) := h₁.eqOn_Ioo ht.le h₂
  have hcl : Set.Icc 0 t ⊆ closure (Set.Ioo 0 t) := by
    rw [closure_Ioo ht.ne]
  exact heq.of_subset_closure h₁.continuousOn h₂.continuousOn Set.Ioo_subset_Icc_self hcl

/-- The zero functional has Volterra derivative `0`. -/
theorem hasVolterraDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (z : ℝ → ℂ) (t : ℝ) :
    HasVolterraDerivAt (fun _ ↦ (0 : E)) z t (fun _ ↦ (0 : E)) := by
  refine ⟨continuousOn_const, fun η _ ↦ ?_⟩
  simp only [smul_zero, intervalIntegral.integral_zero]
  exact hasDerivAt_const 0 (0 : E)

/-- Any constant functional has Volterra derivative `0`. -/
theorem hasVolterraDerivAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : E) (z : ℝ → ℂ) (t : ℝ) :
    HasVolterraDerivAt (fun _ ↦ c) z t (fun _ ↦ (0 : E)) := by
  refine ⟨continuousOn_const, fun η _ ↦ ?_⟩
  simp only [smul_zero, intervalIntegral.integral_zero]
  exact hasDerivAt_const 0 c

/-- Sum rule for Volterra functional derivatives on `[0, t]` (`0 ≤ t`). -/
theorem HasVolterraDerivAt.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F₁ F₂ : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) {g₁ g₂ : ℝ → E}
    (h₁ : HasVolterraDerivAt F₁ z t g₁) (h₂ : HasVolterraDerivAt F₂ z t g₂) :
    HasVolterraDerivAt (fun z' ↦ F₁ z' + F₂ z') z t (fun s ↦ g₁ s + g₂ s) := by
  refine ⟨h₁.continuousOn.add h₂.continuousOn, fun η hη ↦ ?_⟩
  have hint1 : IntervalIntegrable (fun s ↦ (starRingEnd ℂ (η s)) • g₁ s) volume 0 t :=
    ((Complex.continuous_conj.comp hη).continuousOn.smul h₁.continuousOn).mono
      (Set.uIcc_of_le ht ▸ Subset.rfl) |>.intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ (starRingEnd ℂ (η s)) • g₂ s) volume 0 t :=
    ((Complex.continuous_conj.comp hη).continuousOn.smul h₂.continuousOn).mono
      (Set.uIcc_of_le ht ▸ Subset.rfl) |>.intervalIntegrable
  have hsum : (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • (g₁ s + g₂ s)) =
      (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g₁ s) +
      (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g₂ s) := by
    simp_rw [smul_add]
    exact intervalIntegral.integral_add hint1 hint2
  rw [hsum]
  exact (h₁.hasDerivAt hη).add (h₂.hasDerivAt hη)

/-- Negation rule for Volterra functional derivatives. -/
theorem HasVolterraDerivAt.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} {g : ℝ → E}
    (h : HasVolterraDerivAt F z t g) :
    HasVolterraDerivAt (fun z' ↦ -F z') z t (fun s ↦ -g s) := by
  refine ⟨h.continuousOn.neg, fun η hη ↦ ?_⟩
  have hneg : (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • (-g s)) =
      -(∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g s) := by
    simp_rw [smul_neg, intervalIntegral.integral_neg]
  rw [hneg]
  exact (h.hasDerivAt hη).neg

/-- Difference rule for Volterra functional derivatives on `[0, t]` (`0 ≤ t`). -/
theorem HasVolterraDerivAt.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F₁ F₂ : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) {g₁ g₂ : ℝ → E}
    (h₁ : HasVolterraDerivAt F₁ z t g₁) (h₂ : HasVolterraDerivAt F₂ z t g₂) :
    HasVolterraDerivAt (fun z' ↦ F₁ z' - F₂ z') z t (fun s ↦ g₁ s - g₂ s) := by
  simpa only [sub_eq_add_neg] using h₁.add ht h₂.neg

/-- Complex scalar multiplication rule for Volterra functional derivatives. -/
theorem HasVolterraDerivAt.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {F : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} {g : ℝ → E}
    (h : HasVolterraDerivAt F z t g) :
    HasVolterraDerivAt (fun z' ↦ c • F z') z t (fun s ↦ c • g s) := by
  refine ⟨continuousOn_const.smul h.continuousOn, fun η hη ↦ ?_⟩
  have hsmul : (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • (c • g s)) =
      c • (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g s) := by
    simp_rw [smul_comm _ c, intervalIntegral.integral_smul]
  rw [hsmul]
  exact (h.hasDerivAt hη).const_smul c

/-- Composition of a Volterra-differentiable map with a continuous `ℂ`-linear operator
`T : E →L[ℂ] E'`. -/
theorem HasVolterraDerivAt.clm_apply {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
    {F : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) {g : ℝ → E}
    (T : E →L[ℂ] E') (h : HasVolterraDerivAt F z t g) :
    HasVolterraDerivAt (fun z' ↦ T (F z')) z t (fun s ↦ T (g s)) := by
  refine ⟨T.continuous.comp_continuousOn h.continuousOn, fun η hη ↦ ?_⟩
  have hint : IntervalIntegrable (fun s ↦ (starRingEnd ℂ (η s)) • g s) volume 0 t :=
    ((Complex.continuous_conj.comp hη).continuousOn.smul h.continuousOn).mono
      (Set.uIcc_of_le ht ▸ Subset.rfl) |>.intervalIntegrable
  have hcomm : T (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g s) =
      ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • T (g s) := by
    rw [← T.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact T.map_smul (starRingEnd ℂ (η s)) (g s)
  rw [← hcomm]
  exact (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (h.hasDerivAt hη)

/-- Finite sum rule for Volterra functional derivatives on `[0, t]` (`0 ≤ t`). -/
theorem hasVolterraDerivAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {F : ι → (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) {g : ι → ℝ → E}
    (h : ∀ i ∈ s, HasVolterraDerivAt (F i) z t (g i)) :
    HasVolterraDerivAt (fun z' ↦ ∑ i ∈ s, F i z') z t (fun r ↦ ∑ i ∈ s, g i r) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using hasVolterraDerivAt_zero z t
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add ht
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

private lemma continuousOn_finset_sum' {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Term-by-term Volterra differentiation of a uniformly convergent series `∑' n, F_n n` when
the termwise Volterra derivatives `g_n n` are uniformly dominated on `[0, t]` along unit-ball
perturbations `z + ε • η` (`|ε| ≤ 1`). -/
theorem hasVolterraDerivAt_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F_n : ℕ → (ℝ → ℂ) → E} {g_n : ℕ → (ℝ → ℂ) → ℝ → E}
    {z : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ n (η : ℝ → ℂ), Continuous η → ∀ ε : ℝ, |ε| ≤ 1 →
      HasVolterraDerivAt (F_n n) (fun r ↦ z r + (ε : ℂ) * η r) t
        (g_n n (fun r ↦ z r + (ε : ℂ) * η r)))
    (hF_sum : Summable (fun n ↦ F_n n z))
    (hg_bound : ∀ η : ℝ → ℂ, Continuous η → ∃ M : ℕ → ℝ, Summable M ∧
      ∀ n (ε : ℝ), |ε| ≤ 1 → ∀ s ∈ Set.Icc 0 t,
        ‖g_n n (fun r ↦ z r + (ε : ℂ) * η r) s‖ ≤ M n) :
    HasVolterraDerivAt (fun z' ↦ ∑' n, F_n n z') z t (fun s ↦ ∑' n, g_n n z s) := by
  have hz_eq : ∀ η : ℝ → ℂ, (fun r ↦ z r + ((0 : ℝ) : ℂ) * η r) = z := by
    intro η; ext r; simp
  refine ⟨?_, fun η hη ↦ ?_⟩
  · obtain ⟨M₀, hM₀_sum, hM₀⟩ := hg_bound 0 continuous_zero
    have hg0_cont : ∀ n, ContinuousOn (g_n n z) (Set.Icc 0 t) := by
      intro n
      have hdn := hderiv n 0 continuous_zero 0 (by norm_num)
      rw [hz_eq 0] at hdn
      exact hdn.continuousOn
    have hg0_bound : ∀ n, ∀ s ∈ Set.Icc 0 t, ‖g_n n z s‖ ≤ M₀ n := by
      intro n s hs
      have hb := hM₀ n 0 (by norm_num) s hs
      simpa only [hz_eq 0] using hb
    exact (tendstoUniformlyOn_tsum hM₀_sum hg0_bound).continuousOn
      (Eventually.of_forall fun s : Finset ℕ ↦
        continuousOn_finset_sum' s fun n _ ↦ hg0_cont n).frequently
  · obtain ⟨M, hM_sum, hM⟩ := hg_bound η hη
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hη.continuousOn
    have hC_nonneg : 0 ≤ C := (norm_nonneg (η 0)).trans (hC 0 (left_mem_Icc.mpr ht))
    let u : ℕ → ℝ := fun n ↦ (C * t) * M n
    have hu_sum : Summable u := hM_sum.mul_left (C * t)
    let f : ℕ → ℝ → E := fun n ε ↦ F_n n (fun r ↦ z r + (ε : ℂ) * η r)
    let f' : ℕ → ℝ → E := fun n ε ↦
      ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g_n n (fun r ↦ z r + (ε : ℂ) * η r) s
    have hf_deriv : ∀ n (ε : ℝ), ε ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (f n) (f' n ε) ε := by
      intro n ε hε
      have hε_abs : |ε| ≤ 1 := (abs_lt.mpr hε).le
      have hd := (hderiv n η hη ε hε_abs).hasDerivAt hη
      have hcomp : (fun δ : ℝ ↦ F_n n (fun r ↦ (z r + (ε : ℂ) * η r) + (δ : ℂ) * η r)) =
          fun δ : ℝ ↦ f n (ε + δ) := by
        ext δ
        congr 1
        ext r
        push_cast
        ring
      rw [hcomp] at hd
      have hsub : HasDerivAt (fun x : ℝ ↦ x - ε) 1 ε := (hasDerivAt_id ε).sub_const ε
      have hd' : HasDerivAt ((fun δ : ℝ ↦ f n (ε + δ)) ∘ fun x : ℝ ↦ x - ε)
          ((1 : ℝ) • f' n ε) ε :=
        hd.scomp_of_eq ε hsub (sub_self ε).symm
      have hfn : ((fun δ : ℝ ↦ f n (ε + δ)) ∘ fun x : ℝ ↦ x - ε) = f n := by
        ext x
        simp
      rw [hfn, one_smul] at hd'
      exact hd'
    have hf'_bound : ∀ n (ε : ℝ), ε ∈ Set.Ioo (-1 : ℝ) 1 → ‖f' n ε‖ ≤ u n := by
      intro n ε hε
      have hε_abs : |ε| ≤ 1 := (abs_lt.mpr hε).le
      have hnorm : ‖f' n ε‖ ≤ (C * M n) * |t - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [Set.uIoc_of_le ht] at hs
        have hs' : s ∈ Set.Icc 0 t := Set.Ioc_subset_Icc_self hs
        rw [norm_smul, Complex.norm_conj]
        exact mul_le_mul (hC s hs') (hM n ε hε_abs s hs') (norm_nonneg _) hC_nonneg
      simpa only [u, sub_zero, abs_of_nonneg ht, mul_assoc, mul_comm t (M n)] using hnorm
    have hf0_sum : Summable (fun n ↦ f n 0) := by
      simpa only [f, hz_eq η] using hF_sum
    have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      hf_deriv hf'_bound (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) hf0_sum
      (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
    have hint_eq : (∑' n, f' n 0) =
        ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • (∑' n, g_n n z s) := by
      simp_rw [f', hz_eq η, intervalIntegral.integral_of_le ht]
      have hint_n : ∀ n, IntegrableOn (fun s ↦ (starRingEnd ℂ (η s)) • g_n n z s)
          (Set.Ioc 0 t) volume := by
        intro n
        have hdn := hderiv n η hη 0 (by norm_num)
        rw [hz_eq η] at hdn
        exact ((Complex.continuous_conj.comp hη).continuousOn.smul
          hdn.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hint_sum : Summable (fun n ↦
          ∫ s in Set.Ioc 0 t, ‖(starRingEnd ℂ (η s)) • g_n n z s‖) := by
        refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) hu_sum
        have hle_const : ∫ s in Set.Ioc 0 t, ‖(starRingEnd ℂ (η s)) • g_n n z s‖ ≤
            ∫ _ in Set.Ioc 0 t, C * M n := by
          refine setIntegral_mono_on (hint_n n).norm
            (integrableOn_const (C := C * M n) (hs := by simp)) measurableSet_Ioc fun s hs ↦ ?_
          have hs' : s ∈ Set.Icc 0 t := Set.Ioc_subset_Icc_self hs
          rw [norm_smul, Complex.norm_conj]
          have hMn0 : ‖g_n n z s‖ ≤ M n := by
            simpa only [hz_eq η] using hM n 0 (by norm_num) s hs'
          exact mul_le_mul (hC s hs') hMn0 (norm_nonneg _) hC_nonneg
        rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, smul_eq_mul] at hle_const
        exact hle_const.trans_eq (by ring)
      rw [MeasureTheory.integral_tsum_of_summable_integral_norm hint_n hint_sum]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs' : s ∈ Set.Icc 0 t := Set.Ioc_subset_Icc_self hs
      have hg_sum_s : Summable (fun n ↦ g_n n z s) :=
        Summable.of_norm_bounded hM_sum fun n ↦ by
          simpa only [hz_eq η] using hM n 0 (by norm_num) s hs'
      exact (((starRingEnd ℂ (η s)) • ContinuousLinearMap.id ℂ E).map_tsum hg_sum_s).symm
    simpa only [f, hint_eq] using htsum_deriv

/-- Term-by-term Volterra differentiation for series whose termwise Volterra derivatives
`g_n n` do not depend on the base point. -/
theorem hasVolterraDerivAt_tsum_of_const_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {F_n : ℕ → (ℝ → ℂ) → E} {g_n : ℕ → ℝ → E}
    {z : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ n (η : ℝ → ℂ), Continuous η → ∀ ε : ℝ, |ε| ≤ 1 →
      HasVolterraDerivAt (F_n n) (fun r ↦ z r + (ε : ℂ) * η r) t (g_n n))
    (hF_sum : Summable (fun n ↦ F_n n z))
    (hg_bound : ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ s ∈ Set.Icc 0 t, ‖g_n n s‖ ≤ M n) :
    HasVolterraDerivAt (fun z' ↦ ∑' n, F_n n z') z t (fun s ↦ ∑' n, g_n n s) :=
  hasVolterraDerivAt_tsum (g_n := fun n _ ↦ g_n n) ht hderiv hF_sum
    (fun _ _ ↦ ⟨hg_bound.choose, hg_bound.choose_spec.1, fun n _ _ ↦ hg_bound.choose_spec.2 n⟩)

/-- Volterra functional derivative of the conjugate-linear integral functional
`z' ↦ ∫ s in 0..t, (starRingEnd ℂ (z' s)) • g s` for `0 ≤ t` and `g` continuous on `[0, t]`. -/
theorem hasVolterraDerivAt_integral_conj_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {z : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) {g : ℝ → E}
    (hz : ContinuousOn z (Set.Icc 0 t)) (hg : ContinuousOn g (Set.Icc 0 t)) :
    HasVolterraDerivAt (fun z' ↦ ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (z' s)) • g s) z t g := by
  refine ⟨hg, fun η hη ↦ ?_⟩
  have hint_z : IntervalIntegrable (fun s ↦ (starRingEnd ℂ (z s)) • g s) volume 0 t :=
    ((Complex.continuous_conj.comp_continuousOn hz).smul hg).mono
      (Set.uIcc_of_le ht ▸ Subset.rfl) |>.intervalIntegrable
  have hint_η : IntervalIntegrable (fun s ↦ (starRingEnd ℂ (η s)) • g s) volume 0 t :=
    ((Complex.continuous_conj.comp hη).continuousOn.smul hg).mono
      (Set.uIcc_of_le ht ▸ Subset.rfl) |>.intervalIntegrable
  have hexpand : (fun ε : ℝ ↦
      ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (z s + (ε : ℂ) * η s)) • g s) =
      fun ε : ℝ ↦ (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (z s)) • g s) +
        (ε : ℂ) • (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g s) := by
    ext ε
    have hpt : (fun s ↦ (starRingEnd ℂ (z s + (ε : ℂ) * η s)) • g s) =
        fun s ↦ (starRingEnd ℂ (z s)) • g s +
          (ε : ℂ) • ((starRingEnd ℂ (η s)) • g s) := by
      ext s
      simp only [map_add, map_mul, Complex.conj_ofReal, add_smul, smul_smul]
    have hint_εη : IntervalIntegrable (fun s ↦ (ε : ℂ) • ((starRingEnd ℂ (η s)) • g s))
        volume 0 t :=
      hint_η.smul (ε : ℂ)
    rw [hpt, intervalIntegral.integral_add hint_z hint_εη, intervalIntegral.integral_smul]
  rw [hexpand]
  have hd_smul : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) •
      (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g s))
      ((1 : ℝ) • (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • g s)) 0 := by
    have hid : HasDerivAt (fun ε : ℝ ↦ (ε : ℝ)) 1 0 := hasDerivAt_id 0
    have hsm : ∀ (ε : ℝ) (v : E), (ε : ℂ) • v = ε • v := fun ε v ↦ rfl
    simp_rw [hsm]
    exact hid.smul_const _
  simpa using hd_smul.const_add (∫ s in (0 : ℝ)..t, (starRingEnd ℂ (z s)) • g s)

private lemma continuous_insertNth {n : ℕ} (l : Fin (n + 1)) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ Fin.insertNth (α := fun _ ↦ ℝ) l p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  induction i using l.succAboveCases
  · simp_rw [Fin.insertNth_apply_same]
    exact continuous_fst
  · simp_rw [Fin.insertNth_apply_succAbove]
    exact (continuous_apply _).comp continuous_snd

private lemma mapsTo_insertNth_Icc {n : ℕ} (l : Fin (n + 1)) {t : ℝ} :
    Set.MapsTo (fun p : ℝ × (Fin n → ℝ) ↦ Fin.insertNth (α := fun _ ↦ ℝ) l p.1 p.2)
      (Set.Icc 0 t ×ˢ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 t))
      (Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc 0 t)) := by
  rintro ⟨s, y⟩ ⟨hs, hy⟩ i _
  induction i using l.succAboveCases
  · simpa using hs
  · simpa using hy _ (Set.mem_univ _)

private lemma continuousOn_cubeSlice {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : ℝ} {z : ℝ → ℂ} (hz : Continuous z)
    {K : (Fin (n + 1) → ℝ) → E}
    (hK : ContinuousOn K (Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc 0 t)))
    (l : Fin (n + 1)) :
    ContinuousOn (fun s ↦ ∫ y in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 t),
      (∏ k : Fin n, starRingEnd ℂ (z (y k))) •
        K (Fin.insertNth (α := fun _ ↦ ℝ) l s y)) (Set.Icc 0 t) := by
  let Qn : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 t)
  have hQn_compact : IsCompact Qn := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQn_meas : MeasurableSet Qn := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQn_fin : volume Qn < ⊤ := hQn_compact.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Qn) := ⟨by simp [hQn_fin]⟩
  let H : ℝ → (Fin n → ℝ) → E := fun s y ↦
    (∏ k : Fin n, starRingEnd ℂ (z (y k))) • K (Fin.insertNth (α := fun _ ↦ ℝ) l s y)
  have hH_cont : ContinuousOn H.uncurry (Set.Icc 0 t ×ˢ Qn) := by
    have h1 : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ ∏ k : Fin n, starRingEnd ℂ (z (p.2 k))) :=
      continuous_finsetProd Finset.univ fun k _ ↦
        Complex.continuous_conj.comp (hz.comp ((continuous_apply k).comp continuous_snd))
    have h2 : ContinuousOn
        (fun p : ℝ × (Fin n → ℝ) ↦ K (Fin.insertNth (α := fun _ ↦ ℝ) l p.1 p.2))
        (Set.Icc 0 t ×ˢ Qn) :=
      hK.comp (continuous_insertNth l).continuousOn (mapsTo_insertNth_Icc l)
    exact h1.continuousOn.smul h2
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hQn_compact).exists_bound_of_continuousOn hH_cont
  change ContinuousOn (fun s ↦ ∫ y in Qn, H s y) (Set.Icc 0 t)
  refine continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_seqContinuous.mpr fun u s hlim ↦ ?_)
  refine MeasureTheory.tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun m ↦ ?_) ⟨C, Eventually.of_forall fun m ↦ ?_⟩
    (ae_restrict_of_forall_mem hQn_meas fun y hy ↦ ?_)
  · exact (hH_cont.comp (Continuous.prodMk_right (u m : ℝ)).continuousOn
      fun y hy ↦ ⟨(u m).property, hy⟩).aestronglyMeasurable hQn_meas
  · exact ae_restrict_of_forall_mem hQn_meas fun y hy ↦ hC ((u m : ℝ), y) ⟨(u m).property, hy⟩
  · have htend : Tendsto (fun m ↦ ((u m : ℝ), y)) atTop (𝓝 ((s : ℝ), y)) :=
      (continuous_subtypeVal.tendsto s |>.comp hlim).prodMk_nhds tendsto_const_nhds
    have hmem : ∀ᶠ m in atTop, ((u m : ℝ), y) ∈ Set.Icc 0 t ×ˢ Qn :=
      Eventually.of_forall fun m ↦ ⟨(u m).property, hy⟩
    have hnw : Tendsto (fun m ↦ ((u m : ℝ), y)) atTop (𝓝[Set.Icc 0 t ×ˢ Qn] ((s : ℝ), y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend, hmem⟩
    have hcwa : Tendsto H.uncurry (𝓝[Set.Icc 0 t ×ˢ Qn] ((s : ℝ), y))
        (𝓝 (H.uncurry ((s : ℝ), y))) :=
      hH_cont ((s : ℝ), y) ⟨s.property, hy⟩
    exact hcwa.comp hnw

private lemma prod_erase_insertNth {n : ℕ} (l : Fin (n + 1)) (a : ℝ → ℂ) (s : ℝ)
    (y : Fin n → ℝ) :
    (∏ x ∈ Finset.univ.erase l, a (Fin.insertNth (α := fun _ ↦ ℝ) l s y x)) =
      ∏ k : Fin n, a (y k) := by
  symm
  refine Finset.prod_bij (fun (k : Fin n) _ ↦ l.succAbove k)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne l k, Finset.mem_univ _⟩)
    (fun k₁ _ k₂ _ h ↦ l.succAbove_right_injective h)
    (fun i hi ↦ ?_) (fun k _ ↦ by simp)
  rcases Fin.eq_self_or_eq_succAbove l i with rfl | ⟨k, rfl⟩
  · exact absurd rfl (Finset.mem_erase.mp hi).1
  · exact ⟨k, Finset.mem_univ k, rfl⟩

/-- Volterra functional derivative of a multivariate cube monomial
`z' ↦ ∫ x in [0, t]^(n+1), (∏ k, starRingEnd ℂ (z' (x k))) • K x` on `[0, t]`. -/
theorem hasVolterraDerivAt_cubeMonomial {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {t : ℝ} (ht : 0 ≤ t) {z : ℝ → ℂ} (hz : Continuous z)
    {K : (Fin (n + 1) → ℝ) → E}
    (hK : ContinuousOn K (Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc 0 t))) :
    HasVolterraDerivAt
      (fun z' ↦ ∫ x in Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc 0 t),
        (∏ k : Fin (n + 1), starRingEnd ℂ (z' (x k))) • K x)
      z t
      (fun s ↦ ∑ l : Fin (n + 1),
        ∫ y in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 t),
          (∏ k : Fin n, starRingEnd ℂ (z (y k))) •
            K (Fin.insertNth (α := fun _ ↦ ℝ) l s y)) := by
  let Qn : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 t)
  let Qnp1 : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc 0 t)
  have hQnp1_compact : IsCompact Qnp1 := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQnp1_meas : MeasurableSet Qnp1 := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  refine ⟨continuousOn_finset_sum' Finset.univ fun l _ ↦ continuousOn_cubeSlice hz hK l,
    fun η hη ↦ ?_⟩
  let a : ℝ → ℂ := fun r ↦ starRingEnd ℂ (z r)
  let b : ℝ → ℂ := fun r ↦ starRingEnd ℂ (η r)
  have ha_cont : Continuous a := Complex.continuous_conj.comp hz
  have hb_cont : Continuous b := Complex.continuous_conj.comp hη
  let I : Finset (Fin (n + 1)) → E := fun S ↦
    ∫ x in Qnp1, ((∏ k ∈ S, b (x k)) * (∏ k ∈ Finset.univ \ S, a (x k))) • K x
  have hI_int : ∀ S : Finset (Fin (n + 1)), IntegrableOn
      (fun x ↦ ((∏ k ∈ S, b (x k)) * (∏ k ∈ Finset.univ \ S, a (x k))) • K x) Qnp1 volume := by
    intro S
    refine ContinuousOn.integrableOn_compact hQnp1_compact ?_
    have hcoeff : Continuous (fun x : Fin (n + 1) → ℝ ↦
        (∏ k ∈ S, b (x k)) * (∏ k ∈ Finset.univ \ S, a (x k))) :=
      (continuous_finsetProd S fun k _ ↦ hb_cont.comp (continuous_apply k)).mul
        (continuous_finsetProd (Finset.univ \ S) fun k _ ↦ ha_cont.comp (continuous_apply k))
    exact hcoeff.continuousOn.smul hK
  have hexpand : (fun ε : ℝ ↦ ∫ x in Qnp1,
      (∏ k : Fin (n + 1), starRingEnd ℂ (z (x k) + (ε : ℂ) * η (x k))) • K x) =
      fun ε : ℝ ↦ ∑ S : Finset (Fin (n + 1)), ((ε : ℂ) ^ S.card) • I S := by
    ext ε
    have hpt : (fun x : Fin (n + 1) → ℝ ↦
        (∏ k : Fin (n + 1), starRingEnd ℂ (z (x k) + (ε : ℂ) * η (x k))) • K x) =
        fun x : Fin (n + 1) → ℝ ↦ ∑ S : Finset (Fin (n + 1)),
          ((ε : ℂ) ^ S.card) •
            (((∏ k ∈ S, b (x k)) * (∏ k ∈ Finset.univ \ S, a (x k))) • K x) := by
      ext x
      have hprod : (∏ k : Fin (n + 1), starRingEnd ℂ (z (x k) + (ε : ℂ) * η (x k))) =
          ∑ S : Finset (Fin (n + 1)),
            (ε : ℂ) ^ S.card * ((∏ k ∈ S, b (x k)) * (∏ k ∈ Finset.univ \ S, a (x k))) := by
        have hcomm : (∏ k : Fin (n + 1), (a (x k) + (ε : ℂ) * b (x k))) =
            ∏ k : Fin (n + 1), ((ε : ℂ) * b (x k) + a (x k)) :=
          Finset.prod_congr rfl fun k _ ↦ add_comm _ _
        have hsum : (∏ k ∈ (Finset.univ : Finset (Fin (n + 1))),
            ((ε : ℂ) * b (x k) + a (x k))) =
            ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
              (∏ k ∈ S, (ε : ℂ) * b (x k)) * (∏ k ∈ Finset.univ \ S, a (x k)) :=
          Finset.prod_add (fun k ↦ (ε : ℂ) * b (x k)) (fun k ↦ a (x k)) Finset.univ
        simp_rw [map_add, map_mul, Complex.conj_ofReal]
        rw [hcomm, hsum, Finset.powerset_univ]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
      rw [hprod, Finset.sum_smul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [smul_smul]
    have hsum_int' : (∫ x in Qnp1, ∑ S : Finset (Fin (n + 1)), ((ε : ℂ) ^ S.card) •
        (((∏ k ∈ S, b (x k)) * (∏ k ∈ Finset.univ \ S, a (x k))) • K x)) =
        ∑ S : Finset (Fin (n + 1)), ∫ x in Qnp1, ((ε : ℂ) ^ S.card) •
          (((∏ k ∈ S, b (x k)) * (∏ k ∈ Finset.univ \ S, a (x k))) • K x) :=
      MeasureTheory.integral_finsetSum Finset.univ
        fun S _ ↦ (hI_int S).smul ((ε : ℂ) ^ S.card)
    rw [hpt, hsum_int']
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    exact MeasureTheory.integral_smul ((ε : ℂ) ^ S.card) _
  have hderiv_sum : HasDerivAt
      (fun ε : ℝ ↦ ∑ S : Finset (Fin (n + 1)), ((ε : ℂ) ^ S.card) • I S)
      (∑ S : Finset (Fin (n + 1)), if S.card = 1 then I S else 0) 0 := by
    refine HasDerivAt.fun_sum fun S _ ↦ ?_
    have hpow : HasDerivAt (fun ε : ℝ ↦ ((ε : ℂ) ^ S.card))
        (((S.card : ℕ) : ℂ) * (0 : ℂ) ^ (S.card - 1)) 0 := by
      have hc : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ)) 1 0 :=
        Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      have hdp := (hasDerivAt_pow S.card (0 : ℂ)).scomp_of_eq 0 hc Complex.ofReal_zero.symm
      change HasDerivAt (fun ε : ℝ ↦ ((ε : ℂ) ^ S.card))
        ((1 : ℂ) • (((S.card : ℕ) : ℂ) * (0 : ℂ) ^ (S.card - 1))) 0 at hdp
      simpa using hdp
    have hterm : HasDerivAt (fun ε : ℝ ↦ ((ε : ℂ) ^ S.card) • I S)
        ((((S.card : ℕ) : ℂ) * (0 : ℂ) ^ (S.card - 1)) • I S) 0 :=
      hpow.smul_const (I S)
    rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | hgt
    · have hcard0 : S.card = 0 := Nat.lt_one_iff.mp h0
      simpa [hcard0] using hterm
    · simpa [h1] using hterm
    · have hne : S.card - 1 ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr hgt
      have hne1 : S.card ≠ 1 := hgt.ne'
      simpa [hne1, hne] using hterm
  have hsum_singletons : (∑ S : Finset (Fin (n + 1)), if S.card = 1 then I S else 0) =
      ∑ l : Fin (n + 1), I {l} := by
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (l : Fin (n + 1)) _ ↦ ({l} : Finset (Fin (n + 1))))
      (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton l⟩)
      (fun l₁ _ l₂ _ h ↦ Finset.singleton_injective h)
      (fun S hS ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
    exact ⟨l, Finset.mem_univ l, rfl⟩
  have hI_singleton : ∀ l : Fin (n + 1), I {l} = ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) •
      ∫ y in Qn, (∏ k : Fin n, starRingEnd ℂ (z (y k))) •
        K (Fin.insertNth (α := fun _ ↦ ℝ) l s y) := by
    intro l
    let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) l).symm
    have hem : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) l).symm _
    have heπ : (e ⁻¹' Qnp1) = Set.Icc 0 t ×ˢ Qn := by
      ext ⟨s, y⟩
      simp only [Set.mem_preimage, Set.mem_prod, Qnp1, Qn, Set.mem_pi, Set.mem_univ,
        forall_true_left, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      rw [l.forall_iff_succAbove]
      simp
    have hI_eq : I {l} = ∫ p in Set.Icc 0 t ×ˢ Qn,
        ((b p.1) * (∏ k : Fin n, a (p.2 k))) •
          K (Fin.insertNth (α := fun _ ↦ ℝ) l p.1 p.2) := by
      dsimp only [I]
      rw [← hem.map_eq, setIntegral_map_equiv, heπ]
      refine setIntegral_congr_fun (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ ↦
        measurableSet_Icc)) fun ⟨s, y⟩ _ ↦ ?_
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Finset.prod_singleton, Fin.insertNth_apply_same]
      congr 2
      rw [← Finset.erase_eq]
      exact prod_erase_insertNth l a s y
    have hint_prod : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦
        ((b p.1) * (∏ k : Fin n, a (p.2 k))) •
          K (Fin.insertNth (α := fun _ ↦ ℝ) l p.1 p.2))
        (Set.Icc 0 t ×ˢ Qn) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← heπ]
      have hmap_int : IntegrableOn
          (fun x ↦ ((∏ k ∈ {l}, b (x k)) * (∏ k ∈ Finset.univ \ {l}, a (x k))) • K x)
          Qnp1 (Measure.map e volume) := by
        rw [hem.map_eq]
        exact hI_int {l}
      have hint_pre := (hem.integrableOn_comp_preimage e.measurableEmbedding).mpr
        (by simpa [hem.map_eq] using hmap_int)
      refine hint_pre.congr_fun (fun ⟨s, y⟩ _ ↦ ?_) (e.measurableSet_preimage.mpr hQnp1_meas)
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
      congr 2
      rw [← Finset.erase_eq]
      exact prod_erase_insertNth l a s y
    rw [hI_eq, Measure.volume_eq_prod, setIntegral_prod _ hint_prod,
      intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    simp_rw [← smul_smul, MeasureTheory.integral_smul]
    rfl
  have hd0 := hderiv_sum
  rw [hsum_singletons] at hd0
  simp_rw [hI_singleton] at hd0
  have hint_slice : ∀ l ∈ (Finset.univ : Finset (Fin (n + 1))),
      IntervalIntegrable (fun s ↦ (starRingEnd ℂ (η s)) •
        ∫ y in Qn, (∏ k : Fin n, starRingEnd ℂ (z (y k))) •
          K (Fin.insertNth (α := fun _ ↦ ℝ) l s y)) volume 0 t := by
    intro l _
    exact ((Complex.continuous_conj.comp hη).continuousOn.smul
      (continuousOn_cubeSlice hz hK l)).mono (Set.uIcc_of_le ht ▸ Subset.rfl)
      |>.intervalIntegrable
  have hsum_int : (∑ l : Fin (n + 1), ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) •
      ∫ y in Qn, (∏ k : Fin n, starRingEnd ℂ (z (y k))) •
        K (Fin.insertNth (α := fun _ ↦ ℝ) l s y)) =
      ∫ s in (0 : ℝ)..t, (starRingEnd ℂ (η s)) • ∑ l : Fin (n + 1),
        ∫ y in Qn, (∏ k : Fin n, starRingEnd ℂ (z (y k))) •
          K (Fin.insertNth (α := fun _ ↦ ℝ) l s y) := by
    rw [← intervalIntegral.integral_finsetSum hint_slice]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Finset.smul_sum]
  rw [hexpand]
  exact hsum_int ▸ hd0

/-- Symmetric-kernel specialization of `VolterraCalculus.hasVolterraDerivAt_cubeMonomial`:
when `K` is invariant under coordinate permutations `Equiv.Perm (Fin (n + 1))`, the Volterra
derivative simplifies to `(n + 1 : ℂ)` times the `Fin.snoc` slice integral. -/
theorem hasVolterraDerivAt_cubeMonomial_symm {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {t : ℝ} (ht : 0 ≤ t) {z : ℝ → ℂ} (hz : Continuous z)
    {K : (Fin (n + 1) → ℝ) → E}
    (hK : ContinuousOn K (Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc 0 t)))
    (hK_symm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℝ), K (x ∘ σ) = K x) :
    HasVolterraDerivAt
      (fun z' ↦ ∫ x in Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc 0 t),
        (∏ k : Fin (n + 1), starRingEnd ℂ (z' (x k))) • K x)
      z t
      (fun s ↦ (n + 1 : ℂ) •
        ∫ y in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 t),
          (∏ k : Fin n, starRingEnd ℂ (z (y k))) • K (Fin.snoc y s)) := by
  have hbase := hasVolterraDerivAt_cubeMonomial ht hz hK
  have hslice_eq : ∀ (l : Fin (n + 1)) (s : ℝ) (y : Fin n → ℝ),
      K (Fin.insertNth (α := fun _ ↦ ℝ) l s y) = K (Fin.snoc y s) := by
    intro l s y
    let f : Fin (n + 1) → Fin (n + 1) :=
      Fin.snoc (α := fun _ ↦ Fin (n + 1)) l.succAbove l
    have hf_inj : Function.Injective f := by
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
      · rfl
      · simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd hij.symm (Fin.succAbove_ne l j')
      · simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact absurd hij (Fin.succAbove_ne l i')
      · simp only [f, Fin.snoc_castSucc] at hij
        rw [l.succAbove_right_injective hij]
    let σ : Equiv.Perm (Fin (n + 1)) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    have hcomp : (Fin.insertNth (α := fun _ ↦ ℝ) l s y) ∘ σ = Fin.snoc y s := by
      ext i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp [σ, f]
      · simp [σ, f]
    rw [← hcomp, hK_symm σ (Fin.insertNth (α := fun _ ↦ ℝ) l s y)]
  have hg_eq : (fun s ↦ ∑ l : Fin (n + 1),
      ∫ y in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 t),
        (∏ k : Fin n, starRingEnd ℂ (z (y k))) •
          K (Fin.insertNth (α := fun _ ↦ ℝ) l s y)) =
      fun s ↦ (n + 1 : ℂ) •
        ∫ y in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 t),
          (∏ k : Fin n, starRingEnd ℂ (z (y k))) • K (Fin.snoc y s) := by
    ext s
    simp_rw [hslice_eq]
    rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    norm_cast
  exact hg_eq ▸ hbase

/-! ### 3. Benchmark Positive and Negative Witnesses -/

/-- Positive benchmark witness: `F z = ∫ s in 0..1, (starRingEnd ℂ (z s)) * (s : ℂ)` has
Volterra functional derivative `s ↦ (s : ℂ)` on `[0, 1]` for every `z` continuous on `[0, 1]`. -/
theorem hasVolterraDerivAt_benchmark_pos {z : ℝ → ℂ} (hz : ContinuousOn z (Set.Icc 0 1)) :
    HasVolterraDerivAt (fun z' ↦ ∫ s in (0 : ℝ)..1, (starRingEnd ℂ (z' s)) * (s : ℂ))
      z 1 (fun s ↦ (s : ℂ)) := by
  simpa only [smul_eq_mul] using
    hasVolterraDerivAt_integral_conj_smul (E := ℂ) (t := 1) zero_le_one hz
      Complex.continuous_ofReal.continuousOn

/-- Negative benchmark witness: the holomorphic linear functional `F z = ∫ s in 0..1, z s`
does not have Volterra derivative `1` with respect to `starRingEnd ℂ ∘ z` (detected by the
constant imaginary variation `η s = Complex.I`). -/
theorem not_hasVolterraDerivAt_benchmark_neg :
    ¬ HasVolterraDerivAt (fun z' : ℝ → ℂ ↦ ∫ s in (0 : ℝ)..1, z' s) (fun _ ↦ 0) 1
      (fun _ ↦ (1 : ℂ)) := by
  intro h
  have hd := h.hasDerivAt (η := fun _ ↦ Complex.I) continuous_const
  have h1 : (fun ε : ℝ ↦ ∫ _ in (0 : ℝ)..1, (0 : ℂ) + (ε : ℂ) * Complex.I) =
      fun ε : ℝ ↦ (ε : ℂ) * Complex.I := by
    ext ε
    simp
  have h2 : (∫ _ in (0 : ℝ)..1, (starRingEnd ℂ Complex.I) • (1 : ℂ)) = -Complex.I := by
    simp
  rw [h1, h2] at hd
  have hd_expected : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) * Complex.I) Complex.I 0 := by
    simpa using Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const Complex.I
  have heq : -Complex.I = Complex.I := HasDerivAt.unique hd hd_expected
  have h2I : (2 : ℂ) * Complex.I = 0 := by
    calc
      (2 : ℂ) * Complex.I = Complex.I + Complex.I := by ring
      _ = Complex.I + -Complex.I := by nth_rw 2 [← heq]
      _ = 0 := add_neg_cancel Complex.I
  rcases mul_eq_zero.mp h2I with h2_zero | hI_zero
  · norm_num at h2_zero
  · exact Complex.I_ne_zero hI_zero

/-- Non-commuting matrix benchmark witness: `timeOrder` orders 2 × 2 real matrices in
descending time order independently of list presentation. -/
theorem timeOrder_matrix_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    timeOrder [(0, A), (1, B)] = B * A ∧
      timeOrder [(1, B), (0, A)] = B * A ∧
      timeOrder [(0, A), (1, B)] ≠ A * B := by
  intro A B
  have h1 : timeOrder [(0, A), (1, B)] = B * A := by
    rw [timeOrder_cons_of_lt 0 A [(1, B)] (fun p hp ↦ by
      rcases List.mem_singleton.mp hp with rfl; norm_num), timeOrder_singleton]
  have h2 : timeOrder [(1, B), (0, A)] = B * A := by
    rw [timeOrder_cons_of_gt 1 B [(0, A)] (fun p hp ↦ by
      rcases List.mem_singleton.mp hp with rfl; norm_num), timeOrder_singleton]
  have hne : B * A ≠ A * B := by
    intro heq
    have h00 : (B * A) 0 0 = (A * B) 0 0 := congrArg (fun M ↦ M 0 0) heq
    simp [A, B] at h00
  exact ⟨h1, h2, h1 ▸ hne⟩

end VolterraDeriv

end VolterraCalculus
