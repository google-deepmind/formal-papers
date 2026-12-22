/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Multi-Index Finsets and Classical Coordinate Partial Derivatives

This module provides finite multi-index index sets (`multiIndicesLe`, `multiIndicesEq`),
multi-index coordinate partial derivatives `coordMultiDeriv` on `EuclideanSpace ℝ (Fin N)`, the
classical multi-index Leibniz rule `coordMultiDeriv_mul` and its complex specialization, test
function differentiation `coordMultiDerivTest`, and higher-order integration by parts
`integral_mul_coordMultiDeriv_eq`.

## Main declarations

* `HigherOrderElliptic.multiIndicesLe`, `HigherOrderElliptic.multiIndicesEq`,
  `HigherOrderElliptic.multiIndexCoordList`: finite multi-index sets of degree `≤ d` and `= d`, and
  canonical coordinate list expansion.
* `HigherOrderElliptic.coordMultiDeriv`, `HigherOrderElliptic.coordMultiDeriv_add_index`,
  `HigherOrderElliptic.coordMultiDeriv_mul`, `HigherOrderElliptic.coordMultiDeriv_mul_complex`:
  classical multi-index partial derivatives and Leibniz rule.
* `HigherOrderElliptic.coordMultiDerivTest`, `HigherOrderElliptic.integral_mul_coordMultiDeriv_eq`:
  differentiation of test functions and multi-index integration by parts against an additive Haar
  measure.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

section MultiIndexFinsets

/-- Finite set of all multi-indices `α : MultiIndex N` of total degree `|α| ≤ d`. -/
@[expose] def multiIndicesLe (N d : ℕ) : Finset (MultiIndex N) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.range (d + 1)).filter fun α ↦
    MultiIndex.degree α ≤ d

/-- Finite set of all multi-indices `α : MultiIndex N` of exact total degree `|α| = d`. -/
@[expose] def multiIndicesEq (N d : ℕ) : Finset (MultiIndex N) :=
  (multiIndicesLe N d).filter fun α ↦ MultiIndex.degree α = d

theorem multiIndicesLe_def (N d : ℕ) :
    multiIndicesLe N d =
      (Fintype.piFinset fun _ : Fin N ↦ Finset.range (d + 1)).filter fun α ↦
        MultiIndex.degree α ≤ d := rfl

theorem multiIndicesEq_def (N d : ℕ) :
    multiIndicesEq N d = (multiIndicesLe N d).filter fun α ↦ MultiIndex.degree α = d := rfl

@[simp, grind =] theorem mem_multiIndicesLe {N d : ℕ} {α : MultiIndex N} :
    α ∈ multiIndicesLe N d ↔ MultiIndex.degree α ≤ d := by
  simp only [multiIndicesLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  exact fun h i ↦ Nat.lt_succ_of_le ((MultiIndex.apply_le_degree α i).trans h)

@[simp, grind =] theorem mem_multiIndicesEq {N d : ℕ} {α : MultiIndex N} :
    α ∈ multiIndicesEq N d ↔ MultiIndex.degree α = d := by
  simp only [multiIndicesEq, Finset.mem_filter, mem_multiIndicesLe]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

@[simp] theorem multiIndicesLe_zero (N : ℕ) : multiIndicesLe N 0 = {0} := by
  ext α; simp [MultiIndex.degree_eq_zero_iff]

@[simp] theorem multiIndicesEq_zero (N : ℕ) : multiIndicesEq N 0 = {0} := by
  ext α; simp [MultiIndex.degree_eq_zero_iff]

theorem zero_mem_multiIndicesLe (N d : ℕ) : 0 ∈ multiIndicesLe N d := by simp

theorem multiIndicesEq_subset_le (N d : ℕ) : multiIndicesEq N d ⊆ multiIndicesLe N d :=
  Finset.filter_subset _ _

/-- Canonical list of coordinate indices representing `α : MultiIndex N`: each coordinate `i`
appears `α i` times. -/
@[expose] def multiIndexCoordList {N : ℕ} (α : MultiIndex N) : List (Fin N) :=
  (List.finRange N).flatMap fun i ↦ List.replicate (α i) i

theorem multiIndexCoordList_def {N : ℕ} (α : MultiIndex N) :
    multiIndexCoordList α = (List.finRange N).flatMap fun i ↦ List.replicate (α i) i := rfl

private lemma count_flatMap_replicate {ι : Type*} [DecidableEq ι]
    (l : List ι) (f : ι → ℕ) (hl : l.Nodup) (j : ι) :
    (l.flatMap fun i ↦ List.replicate (f i) i).count j = if j ∈ l then f j else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
    by_cases hja : j = a
    · subst hja; simp [hl.1]
    · simp [hja, Ne.symm hja]

@[simp] theorem count_multiIndexCoordList {N : ℕ} (α : MultiIndex N) (j : Fin N) :
    (multiIndexCoordList α).count j = α j := by
  rw [multiIndexCoordList_def, count_flatMap_replicate _ α (List.nodup_finRange N) j]
  simp [List.mem_finRange j]

@[simp] theorem length_multiIndexCoordList {N : ℕ} (α : MultiIndex N) :
    (multiIndexCoordList α).length = MultiIndex.degree α := by
  rw [multiIndexCoordList_def, List.length_flatMap, MultiIndex.degree_def, Fin.sum_univ_def]; simp

@[simp] theorem multiIndexCoordList_zero (N : ℕ) : multiIndexCoordList (0 : MultiIndex N) = [] := by
  rw [← List.length_eq_zero_iff, length_multiIndexCoordList, MultiIndex.degree_zero]

theorem multiIndexCoordList_single_one {N : ℕ} (i : Fin N) :
    multiIndexCoordList (Pi.single i 1 : MultiIndex N) = [i] := by
  refine List.perm_singleton.1 (List.perm_iff_count.2 fun j ↦ ?_)
  rw [count_multiIndexCoordList, List.count_singleton]
  by_cases hji : j = i <;> simp [hji, Ne.symm]

theorem multiIndexCoordList_add_perm {N : ℕ} (α β : MultiIndex N) :
    (multiIndexCoordList (α + β)).Perm (multiIndexCoordList α ++ multiIndexCoordList β) :=
  List.perm_iff_count.2 fun j ↦ by simp [count_multiIndexCoordList]

theorem multiIndexCoordList_single_add_perm {N : ℕ} (i : Fin N) (α : MultiIndex N) :
    (multiIndexCoordList (Pi.single i 1 + α)).Perm (i :: multiIndexCoordList α) :=
  List.perm_iff_count.2 fun j ↦ by
    rw [count_multiIndexCoordList, List.count_cons, count_multiIndexCoordList]
    by_cases hji : j = i <;> simp [hji, Ne.symm, add_comm]

end MultiIndexFinsets

section CoordMultiDeriv

variable {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Classical multi-index coordinate partial derivative `D^α f` on `EuclideanSpace ℝ (Fin N)`. -/
@[expose] def coordMultiDeriv (α : MultiIndex N) (f : EuclideanSpace ℝ (Fin N) → F) :
    EuclideanSpace ℝ (Fin N) → F :=
  TauCeti.coordinateDeriv (multiIndexCoordList α) f

theorem coordMultiDeriv_def (α : MultiIndex N) (f : EuclideanSpace ℝ (Fin N) → F) :
    coordMultiDeriv α f = TauCeti.coordinateDeriv (multiIndexCoordList α) f := rfl

@[simp]
theorem coordMultiDeriv_zero (f : EuclideanSpace ℝ (Fin N) → F) :
    coordMultiDeriv (0 : MultiIndex N) f = f := by
  rw [coordMultiDeriv_def, multiIndexCoordList_zero, TauCeti.coordinateDeriv_nil]

theorem coordMultiDeriv_single_one (i : Fin N) (f : EuclideanSpace ℝ (Fin N) → F)
    (x : EuclideanSpace ℝ (Fin N)) :
    coordMultiDeriv (Pi.single i 1) f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [coordMultiDeriv_def, multiIndexCoordList_single_one, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil]

private lemma contDiffAt_coordinateDeriv_of_le {m k : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → F} {x : EuclideanSpace ℝ (Fin N)} (l : List (Fin N))
    (hf : ContDiffAt ℝ (m + l.length : ℕ) f x) (hm : k ≤ m) :
    ContDiffAt ℝ (k : ℕ) (TauCeti.coordinateDeriv l f) x := by
  induction l generalizing m k with
  | nil => rw [TauCeti.coordinateDeriv_nil]; exact hf.of_le (by norm_cast)
  | cons j js ih =>
    have hf' : ContDiffAt ℝ ((m + 1) + js.length : ℕ) f x := by
      simpa [List.length_cons, add_assoc, add_comm, add_left_comm] using hf
    have hfd : ContDiffAt ℝ (k : ℕ) (fderiv ℝ (TauCeti.coordinateDeriv js f)) x :=
      (ih hf' (by omega : k + 1 ≤ m + 1)).fderiv_right (by norm_cast)
    have hcons : TauCeti.coordinateDeriv (j :: js) f =
        fun z ↦ fderiv ℝ (TauCeti.coordinateDeriv js f) z (EuclideanSpace.single j 1) :=
      funext (TauCeti.coordinateDeriv_cons j js f)
    rw [hcons]; exact hfd.clm_apply contDiffAt_const

private lemma contDiffOn_coordinateDeriv_of_le {m k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {f : EuclideanSpace ℝ (Fin N) → F}
    (hf : ContDiffOn ℝ (m : ℕ) f Ω) (l : List (Fin N)) (hl : k + l.length ≤ m) :
    ContDiffOn ℝ (k : ℕ) (TauCeti.coordinateDeriv l f) Ω := fun _ hx ↦
  (contDiffAt_coordinateDeriv_of_le l ((hf.contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_cast))
    le_rfl).contDiffWithinAt

theorem contDiffAt_coordMultiDeriv {m k : ℕ} {f : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (α : MultiIndex N)
    (hf : ContDiffAt ℝ (m : ℕ) f x) (hm : k + MultiIndex.degree α ≤ m) :
    ContDiffAt ℝ (k : ℕ) (coordMultiDeriv α f) x :=
  contDiffAt_coordinateDeriv_of_le (m := k) (k := k) (multiIndexCoordList α)
    (hf.of_le (by rw [length_multiIndexCoordList]; norm_cast)) le_rfl

theorem contDiffOn_coordMultiDeriv {m k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {f : EuclideanSpace ℝ (Fin N) → F}
    (hf : ContDiffOn ℝ (m : ℕ) f Ω) (α : MultiIndex N) (hm : k + MultiIndex.degree α ≤ m) :
    ContDiffOn ℝ (k : ℕ) (coordMultiDeriv α f) Ω :=
  contDiffOn_coordinateDeriv_of_le hΩ hf _ (by simpa [length_multiIndexCoordList] using hm)

theorem contDiff_coordMultiDeriv {f : EuclideanSpace ℝ (Fin N) → F} (hf : ContDiff ℝ ∞ f)
    (α : MultiIndex N) : ContDiff ℝ ∞ (coordMultiDeriv α f) :=
  hf.coordinateDeriv (multiIndexCoordList α)

theorem coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt (l : List (Fin N))
    {f : EuclideanSpace ℝ (Fin N) → F} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffAt ℝ l.length f x) :
    TauCeti.coordinateDeriv l f x =
      iteratedFDeriv ℝ l.length f x fun i ↦ EuclideanSpace.single (l.get i) 1 := by
  induction l generalizing x with
  | nil => simp [TauCeti.coordinateDeriv_nil]
  | cons j js ih =>
    have hf' : ContDiffAt ℝ (js.length + 1 : ℕ) f x := by simpa using hf
    have hev : TauCeti.coordinateDeriv js f =ᶠ[𝓝 x]
        fun y ↦ iteratedFDeriv ℝ js.length f y fun i ↦ EuclideanSpace.single (js.get i) 1 := by
      filter_upwards [hf'.eventually (by simp : ((js.length + 1 : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω))]
        with y hy
      exact ih (hy.of_le (by norm_cast; omega))
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ js.length f) x :=
      ((hf'.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt one_ne_zero)
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hd]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := x) (n := js.length)
      fun i ↦ EuclideanSpace.single ((j :: js).get i) 1).symm

private lemma norm_iteratedFDeriv_congr {m n : ℕ} (h : m = n)
    (f : EuclideanSpace ℝ (Fin N) → F) (x : EuclideanSpace ℝ (Fin N)) :
    ‖iteratedFDeriv ℝ m f x‖ = ‖iteratedFDeriv ℝ n f x‖ := by subst h; rfl

theorem norm_coordMultiDeriv_le_iteratedFDeriv (α : MultiIndex N)
    {f : EuclideanSpace ℝ (Fin N) → F} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffAt ℝ (MultiIndex.degree α) f x) :
    ‖coordMultiDeriv α f x‖ ≤ ‖iteratedFDeriv ℝ (MultiIndex.degree α) f x‖ := by
  rw [coordMultiDeriv_def, coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt _
    (by simpa [length_multiIndexCoordList] using hf)]
  have h1 := (iteratedFDeriv ℝ (multiIndexCoordList α).length f x).le_opNorm
    (fun i ↦ EuclideanSpace.single ((multiIndexCoordList α).get i) 1)
  have hprod : ∏ i : Fin (multiIndexCoordList α).length,
      ‖EuclideanSpace.single ((multiIndexCoordList α).get i) (1 : ℝ)‖ = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [PiLp.norm_single]
  rw [hprod, mul_one, norm_iteratedFDeriv_congr (length_multiIndexCoordList α)] at h1
  exact h1

/-- Iterated coordinate derivatives are invariant under permutations of the direction list
for sufficiently differentiable functions. -/
theorem coordinateDeriv_perm_eq {l₁ l₂ : List (Fin N)} (hperm : l₁.Perm l₂)
    {f : EuclideanSpace ℝ (Fin N) → F} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffAt ℝ l₁.length f x) :
    TauCeti.coordinateDeriv l₁ f x = TauCeti.coordinateDeriv l₂ f x := by
  induction hperm generalizing x with
  | nil => rfl
  | @cons j l₁ l₂ h ih =>
    have hf' : ContDiffAt ℝ (l₁.length + 1 : ℕ) f x := by simpa using hf
    have hev : TauCeti.coordinateDeriv l₁ f =ᶠ[𝓝 x] TauCeti.coordinateDeriv l₂ f := by
      filter_upwards [hf'.eventually (by simp : ((l₁.length + 1 : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω))]
        with y hy
      exact ih (hy.of_le (by norm_cast; omega))
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons, hev.fderiv_eq]
  | @swap j k l =>
    have hf' : ContDiffAt ℝ (2 + l.length : ℕ) f x := by
      simpa [add_comm, add_left_comm] using hf
    have hg : ContDiffAt ℝ (2 : ℕ) (TauCeti.coordinateDeriv l f) x :=
      contDiffAt_coordinateDeriv_of_le l hf' le_rfl
    have hd : DifferentiableAt ℝ (fderiv ℝ (TauCeti.coordinateDeriv l f)) x :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsymm := (hg.isSymmSndFDerivAt (by norm_num)).eq
      (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)
    have h1 : TauCeti.coordinateDeriv (j :: l) f =
        fun z ↦ fderiv ℝ (TauCeti.coordinateDeriv l f) z (EuclideanSpace.single j 1) :=
      funext (TauCeti.coordinateDeriv_cons j l f)
    have h2 : TauCeti.coordinateDeriv (k :: l) f =
        fun z ↦ fderiv ℝ (TauCeti.coordinateDeriv l f) z (EuclideanSpace.single k 1) :=
      funext (TauCeti.coordinateDeriv_cons k l f)
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons, h1, h2,
      fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp [hsymm]
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hf).trans (ih₂ (h₁₂.length_eq ▸ hf))

theorem coordMultiDeriv_single_add {f : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (i : Fin N) (α : MultiIndex N)
    (hf : ContDiffAt ℝ (MultiIndex.degree α + 1 : ℕ) f x) :
    coordMultiDeriv (Pi.single i 1 + α) f x =
      fderiv ℝ (coordMultiDeriv α f) x (EuclideanSpace.single i 1) := by
  have hdeg : MultiIndex.degree (Pi.single i 1 + α) = MultiIndex.degree α + 1 := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single, add_comm]
  rw [coordMultiDeriv_def, coordinateDeriv_perm_eq (multiIndexCoordList_single_add_perm i α)
    (by simpa [length_multiIndexCoordList, hdeg] using hf), TauCeti.coordinateDeriv_cons]
  rfl

theorem coordMultiDeriv_add_index {f : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (α β : MultiIndex N)
    (hf : ContDiffAt ℝ (MultiIndex.degree α + MultiIndex.degree β : ℕ) f x) :
    coordMultiDeriv (α + β) f x = coordMultiDeriv α (coordMultiDeriv β f) x := by
  have hdeg : MultiIndex.degree (α + β) = MultiIndex.degree α + MultiIndex.degree β :=
    MultiIndex.degree_add α β
  rw [coordMultiDeriv_def, coordinateDeriv_perm_eq (multiIndexCoordList_add_perm α β)
    (by simpa [length_multiIndexCoordList, hdeg] using hf),
    TauCeti.coordinateDeriv_append, coordMultiDeriv_def, coordMultiDeriv_def]

theorem coordMultiDeriv_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (α : MultiIndex N) (h : f =ᶠ[𝓝 x] g) :
    coordMultiDeriv α f x = coordMultiDeriv α g x := by
  have aux : ∀ (l : List (Fin N)) {x : EuclideanSpace ℝ (Fin N)},
      f =ᶠ[𝓝 x] g → TauCeti.coordinateDeriv l f x = TauCeti.coordinateDeriv l g x := by
    intro l
    induction l with
    | nil =>
      intro z hz
      rw [TauCeti.coordinateDeriv_nil, TauCeti.coordinateDeriv_nil]
      exact hz.eq_of_nhds
    | cons j js ih =>
      intro z hz
      have hev : TauCeti.coordinateDeriv js f =ᶠ[𝓝 z] TauCeti.coordinateDeriv js g :=
        hz.eventually_nhds.mono fun _ hy ↦ ih hy
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons, hev.fderiv_eq]
  exact aux _ h

theorem coordMultiDeriv_add (α : MultiIndex N) {f g : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ (MultiIndex.degree α) f x)
    (hg : ContDiffAt ℝ (MultiIndex.degree α) g x) :
    coordMultiDeriv α (f + g) x = coordMultiDeriv α f x + coordMultiDeriv α g x := by
  have hf' : ContDiffAt ℝ (multiIndexCoordList α).length f x := by
    simpa [length_multiIndexCoordList] using hf
  have hg' : ContDiffAt ℝ (multiIndexCoordList α).length g x := by
    simpa [length_multiIndexCoordList] using hg
  have hfg : ContDiffAt ℝ (multiIndexCoordList α).length (f + g) x := hf'.add hg'
  rw [coordMultiDeriv_def, coordMultiDeriv_def, coordMultiDeriv_def,
    coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt _ hfg,
    coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt _ hf',
    coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt _ hg']
  have hadd : iteratedFDeriv ℝ (multiIndexCoordList α).length (f + g) x =
      iteratedFDeriv ℝ (multiIndexCoordList α).length f x +
        iteratedFDeriv ℝ (multiIndexCoordList α).length g x :=
    iteratedFDeriv_add_apply (hf'.of_le le_rfl) (hg'.of_le le_rfl)
  rw [hadd]; rfl

theorem coordMultiDeriv_neg (α : MultiIndex N) {f : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} :
    coordMultiDeriv α (-f) x = -coordMultiDeriv α f x := by
  have aux : ∀ (l : List (Fin N)) (y : EuclideanSpace ℝ (Fin N)),
      TauCeti.coordinateDeriv l (-f) y = -TauCeti.coordinateDeriv l f y := by
    intro l
    induction l with
    | nil => intro y; simp [TauCeti.coordinateDeriv_nil]
    | cons j js ih =>
      intro y
      have heq : TauCeti.coordinateDeriv js (-f) = -TauCeti.coordinateDeriv js f := funext ih
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons, heq, fderiv_neg, neg_apply]
  exact aux _ x

theorem coordMultiDeriv_clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (α : MultiIndex N) {f : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ (MultiIndex.degree α) f x) :
    coordMultiDeriv α (L ∘ f) x = L (coordMultiDeriv α f x) := by
  have hf' : ContDiffAt ℝ (multiIndexCoordList α).length f x := by
    simpa [length_multiIndexCoordList] using hf
  rw [coordMultiDeriv_def, coordMultiDeriv_def,
    coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt _ (L.contDiff.contDiffAt.comp x hf'),
    coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt _ hf',
    L.iteratedFDeriv_comp_left hf' le_rfl]
  rfl

theorem coordMultiDeriv_const_smul (α : MultiIndex N) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → F} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffAt ℝ (MultiIndex.degree α) f x) :
    coordMultiDeriv α (c • f) x = c • coordMultiDeriv α f x :=
  coordMultiDeriv_clm_comp (c • ContinuousLinearMap.id ℝ F) α hf

theorem coordMultiDeriv_sub (α : MultiIndex N) {f g : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ (MultiIndex.degree α) f x)
    (hg : ContDiffAt ℝ (MultiIndex.degree α) g x) :
    coordMultiDeriv α (f - g) x = coordMultiDeriv α f x - coordMultiDeriv α g x := by
  have hneg : ContDiffAt ℝ (MultiIndex.degree α) (-g) x := hg.neg
  rw [sub_eq_add_neg, coordMultiDeriv_add α hf hneg, coordMultiDeriv_neg, ← sub_eq_add_neg]

end CoordMultiDeriv

section CoordMultiDerivComplex

variable {N : ℕ}

theorem coordMultiDeriv_re (α : MultiIndex N) {f : EuclideanSpace ℝ (Fin N) → ℂ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ (MultiIndex.degree α) f x) :
    coordMultiDeriv α (fun y ↦ (f y).re) x = (coordMultiDeriv α f x).re :=
  coordMultiDeriv_clm_comp Complex.reCLM α hf

theorem coordMultiDeriv_im (α : MultiIndex N) {f : EuclideanSpace ℝ (Fin N) → ℂ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ (MultiIndex.degree α) f x) :
    coordMultiDeriv α (fun y ↦ (f y).im) x = (coordMultiDeriv α f x).im :=
  coordMultiDeriv_clm_comp Complex.imCLM α hf

theorem coordMultiDeriv_ofReal (α : MultiIndex N) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ (MultiIndex.degree α) f x) :
    coordMultiDeriv α (fun y ↦ (f y : ℂ)) x = Complex.ofReal (coordMultiDeriv α f x) :=
  coordMultiDeriv_clm_comp Complex.ofRealCLM α hf

theorem coordMultiDeriv_smul_complex (α : MultiIndex N) (c : ℂ)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffAt ℝ (MultiIndex.degree α) f x) :
    coordMultiDeriv α (c • f) x = c * coordMultiDeriv α f x :=
  coordMultiDeriv_clm_comp (ContinuousLinearMap.lsmul ℝ ℂ c) α hf

/-- Pascal-style multi-index binomial identity shifting `i`-th coordinate by `1` on `iicFinset`. -/
theorem sum_iicFinset_single_add {M : Type*} [AddCommMonoid M]
    (i : Fin N) (α' : MultiIndex N) (Ffn : MultiIndex N → M) :
    ∑ β ∈ MultiIndex.iicFinset α', α'.choose β • Ffn (Pi.single i 1 + β) +
      ∑ β ∈ MultiIndex.iicFinset α', α'.choose β • Ffn β =
      ∑ γ ∈ MultiIndex.iicFinset (Pi.single i 1 + α'),
        MultiIndex.choose (Pi.single i 1 + α') γ • Ffn γ := by
  let e : MultiIndex N := Pi.single i 1
  have hsum1 :
      ∑ β ∈ MultiIndex.iicFinset α', α'.choose β • Ffn (e + β) =
      ∑ γ ∈ MultiIndex.iicFinset (e + α'),
        (if 1 ≤ γ i then α'.choose (γ - e) else 0) • Ffn γ := by
    symm
    have hite : ∀ γ ∈ MultiIndex.iicFinset (e + α'),
        (if 1 ≤ γ i then α'.choose (γ - e) else 0) • Ffn γ =
          if 1 ≤ γ i then α'.choose (γ - e) • Ffn γ else 0 := fun γ _ ↦ by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    refine Finset.sum_bij (fun γ _ ↦ γ - e) ?_ ?_ ?_ ?_
    · intro γ hγ
      simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hγ ⊢
      intro j; by_cases hji : j = i
      · subst hji; have := hγ.1 j; simp only [e, Pi.add_apply, Pi.single_eq_same] at this
        simp only [e, Pi.sub_apply, Pi.single_eq_same]; omega
      · simpa [e, hji] using hγ.1 j
    · intro γ₁ hγ₁ γ₂ hγ₂ heq
      simp only [Finset.mem_filter] at hγ₁ hγ₂; ext j; have hj := congrFun heq j
      by_cases hji : j = i
      · subst hji; simp only [Pi.sub_apply, e, Pi.single_eq_same] at hj; omega
      · simpa [e, hji] using hj
    · intro β hβ
      refine ⟨e + β, ?_, by ext j; simp [e]⟩
      simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff]
      exact ⟨fun j ↦ by
          simpa only [Pi.add_apply] using
            Nat.add_le_add_left (MultiIndex.mem_iicFinset_iff.mp hβ j) (e j),
        by simp [e]⟩
    · intro γ hγ
      simp only [Finset.mem_filter] at hγ
      have hge : e + (γ - e) = γ := by
        ext j; by_cases hji : j = i
        · subst hji; simp [e]; omega
        · simp [e, hji]
      simp only [hge]
  have hsum2 :
      ∑ β ∈ MultiIndex.iicFinset α', α'.choose β • Ffn β =
      ∑ γ ∈ MultiIndex.iicFinset (e + α'),
        (if γ ≤ α' then α'.choose γ else 0) • Ffn γ := by
    symm
    have hite : ∀ γ ∈ MultiIndex.iicFinset (e + α'),
        (if γ ≤ α' then α'.choose γ else 0) • Ffn γ =
          if γ ≤ α' then α'.choose γ • Ffn γ else 0 := fun γ _ ↦ by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    have hfilt : (MultiIndex.iicFinset (e + α')).filter (fun γ ↦ γ ≤ α') =
        MultiIndex.iicFinset α' := by
      ext γ; simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff, and_iff_right_iff_imp]
      exact fun hle j ↦ (hle j).trans (Nat.le_add_left _ _)
    rw [hfilt]
  change ∑ β ∈ MultiIndex.iicFinset α', α'.choose β • Ffn (e + β) +
      ∑ β ∈ MultiIndex.iicFinset α', α'.choose β • Ffn β =
    ∑ γ ∈ MultiIndex.iicFinset (e + α'), MultiIndex.choose (e + α') γ • Ffn γ
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [← add_nsmul]
  congr 1
  have hγle : γ ≤ e + α' := MultiIndex.mem_iicFinset_iff.mp hγ
  have hprod_erase : ∏ j ∈ Finset.univ.erase i, ((e + α') j).choose (γ j) =
      ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [e, Finset.ne_of_mem_erase hj]
  have hprod_sub : ∏ j ∈ Finset.univ.erase i, (α' j).choose ((γ - e) j) =
      ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [e, Finset.ne_of_mem_erase hj]
  have hle_iff : γ ≤ α' ↔ γ i ≤ α' i :=
    ⟨fun h ↦ h i, fun hi' j ↦ by
      by_cases hji : j = i
      · subst hji; exact hi'
      · simpa [e, hji] using hγle j⟩
  rw [MultiIndex.choose_eq_mul_prod_erase (e + α') γ i, hprod_erase]
  have h1 : (if γ ≤ α' then α'.choose γ else 0) =
      (α' i).choose (γ i) * ∏ j ∈ Finset.univ.erase i, (α' j).choose (γ j) := by
    by_cases hle : γ ≤ α'
    · simp [hle, MultiIndex.choose_eq_mul_prod_erase α' γ i]
    · have hgt : α' i < γ i := by rw [hle_iff] at hle; omega
      simp [hle, Nat.choose_eq_zero_of_lt hgt]
  rw [h1]
  by_cases hγi : 1 ≤ γ i
  · simp only [hγi, ↓reduceIte, MultiIndex.choose_eq_mul_prod_erase α' (γ - e) i, hprod_sub,
      ← add_mul]
    congr 1
    obtain ⟨m, hm⟩ : ∃ m, γ i = m + 1 := ⟨γ i - 1, by omega⟩
    rw [show (γ - e) i = m from by simp [e, hm], hm, Pi.add_apply,
      show e i = 1 from by simp [e], add_comm 1 (α' i), Nat.choose_succ_succ, add_comm]
  · have hγi0 : γ i = 0 := by omega
    simp [hγi0, e]

/-- Classical multi-index Leibniz rule for `A`-valued functions (`A` a normed commutative ring
and normed `ℝ`-algebra, such as `ℝ` or `ℂ`). -/
theorem coordMultiDeriv_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f g : EuclideanSpace ℝ (Fin N) → A} {x : EuclideanSpace ℝ (Fin N)}
    (α : MultiIndex N) (hf : ContDiffAt ℝ (MultiIndex.degree α) f x)
    (hg : ContDiffAt ℝ (MultiIndex.degree α) g x) :
    coordMultiDeriv α (f * g) x =
      ∑ β ∈ MultiIndex.iicFinset α,
        (α.choose β : ℝ) • (coordMultiDeriv β f x * coordMultiDeriv (α - β) g x) := by
  induction hn : MultiIndex.degree α generalizing α x with
  | zero =>
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hn
    subst hα
    simp [MultiIndex.iicFinset_zero, show (0 - 0 : MultiIndex N) = 0 from funext fun _ ↦ rfl]
  | succ n ih =>
    have hα_ne : α ≠ 0 := by intro h; subst h; simp at hn
    have ⟨i, _⟩ : ∃ i : Fin N, 0 < α i := by
      by_contra! h; exact hα_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
    let e : MultiIndex N := Pi.single i 1
    let α' : MultiIndex N := α - e
    have hα_eq : α = e + α' := by
      ext j; by_cases hji : j = i
      · subst hji; simp [α', e]; omega
      · simp [α', e, hji]
    have hα'_deg : MultiIndex.degree α' = n := by
      have h := congrArg MultiIndex.degree hα_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hn] at h; omega
    rw [hα_eq, coordMultiDeriv_single_add i α' (by rw [hα'_deg, ← hn]; exact hf.mul hg)]
    have hne_infty : ((MultiIndex.degree α : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by simp
    have hev : coordMultiDeriv α' (f * g) =ᶠ[𝓝 x]
        fun y ↦ ∑ β ∈ MultiIndex.iicFinset α',
          (α'.choose β : ℝ) • (coordMultiDeriv β f y * coordMultiDeriv (α' - β) g y) := by
      filter_upwards [hf.eventually hne_infty, hg.eventually hne_infty] with y hyf hyg
      exact ih α' (hyf.of_le (by norm_cast; omega)) (hyg.of_le (by norm_cast; omega)) hα'_deg
    rw [hev.fderiv_eq]
    have hdiff_cd : ∀ {h : EuclideanSpace ℝ (Fin N) → A} (γ : MultiIndex N),
        ContDiffAt ℝ (MultiIndex.degree γ + 1 : ℕ) h x →
        HasFDerivAt (coordMultiDeriv γ h) (fderiv ℝ (coordMultiDeriv γ h) x) x :=
      fun γ hh ↦ ((contDiffAt_coordMultiDeriv γ hh (k := 1) (by omega)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hterm_diff : ∀ β ∈ MultiIndex.iicFinset α',
        HasFDerivAt (fun y ↦ (α'.choose β : ℝ) •
            (coordMultiDeriv β f y * coordMultiDeriv (α' - β) g y))
          ((α'.choose β : ℝ) •
            ((coordMultiDeriv β f x • fderiv ℝ (coordMultiDeriv (α' - β) g) x) +
             ((fderiv ℝ (coordMultiDeriv β f) x).smulRight (coordMultiDeriv (α' - β) g x)))) x := by
      intro β hβ
      have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβ
      have hβdeg : MultiIndex.degree β ≤ MultiIndex.degree α' := Finset.sum_le_sum fun j _ ↦ hβle j
      have hsubdeg : MultiIndex.degree (α' - β) ≤ MultiIndex.degree α' := by
        rw [MultiIndex.degree_sub hβle]; omega
      have hmul := (hdiff_cd β (hf.of_le (by norm_cast; omega))).mul
        (hdiff_cd (α' - β) (hg.of_le (by norm_cast; omega)))
      convert hmul.const_smul (α'.choose β : ℝ) using 1
      ext v; simp [mul_comm, add_comm]
    rw [(HasFDerivAt.fun_sum (u := MultiIndex.iicFinset α') hterm_diff).fderiv, sum_apply]
    let Ffn : MultiIndex N → A := fun γ ↦ coordMultiDeriv γ f x * coordMultiDeriv (e + α' - γ) g x
    have hrhs_terms :
        ∑ β ∈ MultiIndex.iicFinset α',
          (((α'.choose β : ℝ) •
            ((coordMultiDeriv β f x • fderiv ℝ (coordMultiDeriv (α' - β) g) x) +
             ((fderiv ℝ (coordMultiDeriv β f) x).smulRight (coordMultiDeriv (α' - β) g x))))
            (EuclideanSpace.single i 1)) =
        ∑ β ∈ MultiIndex.iicFinset α', α'.choose β • Ffn (e + β) +
          ∑ β ∈ MultiIndex.iicFinset α', α'.choose β • Ffn β := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβ
      have hβdeg : MultiIndex.degree β ≤ MultiIndex.degree α' := Finset.sum_le_sum fun j _ ↦ hβle j
      have hsubdeg : MultiIndex.degree (α' - β) ≤ MultiIndex.degree α' := by
        rw [MultiIndex.degree_sub hβle]; omega
      have hsub1 : e + α' - (e + β) = α' - β := by
        ext j; simp only [Pi.add_apply, Pi.sub_apply]; omega
      have hsub2 : e + (α' - β) = e + α' - β := by
        ext j; exact (Nat.add_sub_assoc (hβle j) (e j)).symm
      rw [smul_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ← coordMultiDeriv_single_add i β (hf.of_le (by norm_cast; omega)),
        ← coordMultiDeriv_single_add i (α' - β) (hg.of_le (by norm_cast; omega))]
      simp only [Ffn, e, hsub1, hsub2, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_eq_mul,
        mul_comm (coordMultiDeriv β f x) _]
      rw [add_comm]
    rw [hrhs_terms, sum_iicFinset_single_add i α' Ffn]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [Ffn, e, ← Nat.cast_smul_eq_nsmul ℝ]

theorem coordMultiDeriv_mul_complex {f g : EuclideanSpace ℝ (Fin N) → ℂ}
    {x : EuclideanSpace ℝ (Fin N)} (α : MultiIndex N)
    (hf : ContDiffAt ℝ (MultiIndex.degree α) f x)
    (hg : ContDiffAt ℝ (MultiIndex.degree α) g x) :
    coordMultiDeriv α (f * g) x =
      ∑ β ∈ MultiIndex.iicFinset α,
        (α.choose β : ℂ) * coordMultiDeriv β f x * coordMultiDeriv (α - β) g x := by
  rw [coordMultiDeriv_mul α hf hg]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp [Complex.real_smul, mul_assoc]

/-! ### Test-Function Multi-Index Derivatives and Integration by Parts -/

theorem coordinateDeriv_hasCompactSupport_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Opens (EuclideanSpace ℝ (Fin N))} (φ : 𝓓(Ω, F)) (l : List (Fin N)) :
    HasCompactSupport (TauCeti.coordinateDeriv l ⇑φ) ∧
      tsupport (TauCeti.coordinateDeriv l ⇑φ) ⊆ Ω := by
  induction l with
  | nil => rw [TauCeti.coordinateDeriv_nil]; exact ⟨φ.hasCompactSupport, φ.tsupport_subset⟩
  | cons j js ih =>
    have hcons : TauCeti.coordinateDeriv (j :: js) ⇑φ =
        fun x ↦ fderiv ℝ (TauCeti.coordinateDeriv js ⇑φ) x (EuclideanSpace.single j 1) :=
      funext (TauCeti.coordinateDeriv_cons j js ⇑φ)
    have hsupp : tsupport (TauCeti.coordinateDeriv (j :: js) ⇑φ) ⊆
        tsupport (TauCeti.coordinateDeriv js ⇑φ) := by
      rw [hcons]; exact tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)
    exact ⟨HasCompactSupport.of_support_subset_isCompact ih.1.isCompact
      ((subset_tsupport _).trans hsupp), hsupp.trans ih.2⟩

/-- Applying `coordMultiDeriv α` to a test function `φ ∈ 𝓓(Ω, F)` yields a test function on `Ω`. -/
@[expose] def coordMultiDerivTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (α : MultiIndex N) (φ : 𝓓(Ω, F)) : 𝓓(Ω, F) :=
  ⟨coordMultiDeriv α (φ : EuclideanSpace ℝ (Fin N) → F), contDiff_coordMultiDeriv φ.contDiff α,
    (coordinateDeriv_hasCompactSupport_tsupport φ (multiIndexCoordList α)).1,
    (coordinateDeriv_hasCompactSupport_tsupport φ (multiIndexCoordList α)).2⟩

@[simp] theorem coe_coordMultiDerivTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (α : MultiIndex N) (φ : 𝓓(Ω, F)) :
    (coordMultiDerivTest α φ : EuclideanSpace ℝ (Fin N) → F) = coordMultiDeriv α (φ : _ → F) := rfl

/-- Integration by parts for a single coordinate derivative against a test function. -/
theorem integral_mul_lineDeriv_eq_neg_of_contDiffOn
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f : EuclideanSpace ℝ (Fin N) → A} (hf : ContDiffOn ℝ 1 f Ω)
    (v : EuclideanSpace ℝ (Fin N)) (φ : 𝓓(Ω, A)) :
    ∫ x, f x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → A) x v ∂μ =
      -∫ x, fderiv ℝ f x v * φ x ∂μ := by
  let B : A →L[ℝ] A →L[ℝ] A := ContinuousLinearMap.mul ℝ A
  have hf_loc : LocallyIntegrableOn f Ω μ :=
    hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hf'_loc : LocallyIntegrableOn (fun x ↦ fderiv ℝ f x v) Ω μ :=
    ((hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
  let hdφ : 𝓓(Ω, A) :=
    ⟨fun x ↦ fderiv ℝ (φ : _ → A) x v,
      ((φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const),
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
        ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ v)),
      (tsupport_fderiv_apply_subset ℝ v).trans φ.tsupport_subset⟩
  have h1 : Integrable (fun x ↦ B (fderiv ℝ f x v) (φ x)) μ := by
    simpa [B, mul_comm] using φ.integrable_bilin B.flip hf'_loc
  have h2 : Integrable (fun x ↦ B (f x) (fderiv ℝ (φ : _ → A) x v)) μ := by
    change Integrable (fun x ↦ B (f x) (hdφ x)) μ
    simpa [B, mul_comm] using hdφ.integrable_bilin B.flip hf_loc
  have h3 : Integrable (fun x ↦ B (f x) (φ x)) μ := by
    simpa [B, mul_comm] using φ.integrable_bilin B.flip hf_loc
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := μ) (f := f) (f' := fun x ↦ fderiv ℝ f x v)
    (g := (φ : _ → A)) (g' := fun x ↦ fderiv ℝ (φ : _ → A) x v) (v := v) (B := B) h1 h2 h3
    (fun x hx ↦ ((hf.differentiableOn one_ne_zero).differentiableAt
      (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))).hasFDerivAt.hasLineDerivAt v)
    (fun x _ ↦ ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt v)
  simpa [B] using key

/-- Multi-index integration by parts for `f ∈ C^{|α|}(Ω; A)` against a test function
`φ ∈ 𝓓(Ω, A)` relative to an additive Haar measure `μ`. -/
theorem integral_mul_coordMultiDeriv_eq {μ : Measure (EuclideanSpace ℝ (Fin N))}
    [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))} {A : Type*}
    [NormedCommRing A] [NormedAlgebra ℝ A]
    (α : MultiIndex N) {f : EuclideanSpace ℝ (Fin N) → A}
    (hf : ContDiffOn ℝ (MultiIndex.degree α) f Ω) (φ : 𝓓(Ω, A)) :
    ∫ x, f x * coordMultiDeriv α (φ : _ → A) x ∂μ =
      (-1 : A) ^ MultiIndex.degree α * ∫ x, coordMultiDeriv α f x * φ x ∂μ := by
  have aux : ∀ (l : List (Fin N)) (f : EuclideanSpace ℝ (Fin N) → A),
      ContDiffOn ℝ l.length f Ω → ∀ ψ : 𝓓(Ω, A),
      ∫ x, f x * TauCeti.coordinateDeriv l (ψ : _ → A) x ∂μ =
        (-1 : A) ^ l.length * ∫ x, TauCeti.coordinateDeriv l f x * ψ x ∂μ := by
    intro l; induction l with
    | nil => intro f _ ψ; simp [TauCeti.coordinateDeriv_nil]
    | cons j js ih =>
      intro f hf ψ
      have hcomm : TauCeti.coordinateDeriv (j :: js) (ψ : _ → A) =
          TauCeti.coordinateDeriv js
            (fun x ↦ fderiv ℝ (ψ : _ → A) x (EuclideanSpace.single j 1)) := by
        funext x
        have h1 : TauCeti.coordinateDeriv [j] (ψ : _ → A) =
            fun y ↦ fderiv ℝ (ψ : _ → A) y (EuclideanSpace.single j 1) :=
          funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
        rw [coordinateDeriv_perm_eq (List.perm_append_singleton j js).symm
            (ψ.contDiff.contDiffAt.of_le (by simp)),
          TauCeti.coordinateDeriv_append, h1]
      let dψ : 𝓓(Ω, A) :=
        ⟨fun x ↦ fderiv ℝ (ψ : _ → A) x (EuclideanSpace.single j 1),
          ((ψ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const),
          HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact
            ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ _)),
          (tsupport_fderiv_apply_subset ℝ _).trans ψ.tsupport_subset⟩
      have hstep1 := ih f (hf.of_le (by norm_cast; exact Nat.le_succ _)) dψ
      have hstep2 := integral_mul_lineDeriv_eq_neg_of_contDiffOn (μ := μ)
        (contDiffOn_coordinateDeriv_of_le Ω.isOpen (hf.of_le le_rfl) js
          (by simp only [List.length_cons]; omega)) (EuclideanSpace.single j 1) ψ
      rw [hcomm]
      change ∫ x, f x * TauCeti.coordinateDeriv js (dψ : _ → A) x ∂μ = _
      rw [hstep1, show ∫ x, TauCeti.coordinateDeriv js f x * dψ x ∂μ =
          -∫ x, fderiv ℝ (TauCeti.coordinateDeriv js f) x (EuclideanSpace.single j 1) * ψ x ∂μ from
        by simpa [dψ] using hstep2]
      simp only [TauCeti.coordinateDeriv_cons, List.length_cons, pow_succ, mul_neg, neg_mul]
      ring
  rw [coordMultiDeriv_def, ← length_multiIndexCoordList α]
  exact aux (multiIndexCoordList α) f (by simpa [length_multiIndexCoordList] using hf) φ

end CoordMultiDerivComplex

end HigherOrderElliptic
