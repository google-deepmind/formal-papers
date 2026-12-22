/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Subdifferential.Basic

/-!
# Finite-Family Minimum Envelopes, Concave Superdifferentials, and Log-Sum-Exp Subgradients

Finite-family pointwise minimum envelopes (`PaperLib.Convex.finsetMinEnvelope`) and active
minimizer sets (`PaperLib.Convex.activeMinSet`), concave superdifferentials
(`PaperLib.Convex.concaveSuperdiff`) bridged directly to `TauCeti.subdifferential`,
Demyanov–Danskin active-branch supergradient theorems, weighted-sum and `Finset.logSumExp` /
`Finset.softmax` subgradient composition rules, and nontrivial witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `PaperLib.Convex.finsetMinEnvelope`: pointwise minimum envelope of a finite nonempty family of
  real-valued functions.
* `PaperLib.Convex.activeMinSet`: set of active minimizer indices attaining
  `PaperLib.Convex.finsetMinEnvelope`.
* `PaperLib.Convex.concaveSuperdiff`: concave superdifferential with respect to a bilinear pairing.

## Main results

* `PaperLib.Convex.finsetMinEnvelope_def`, `PaperLib.Convex.finsetMinEnvelope_eq_inf'`,
  `PaperLib.Convex.finsetMinEnvelope_singleton`, `PaperLib.Convex.finsetMinEnvelope_const`,
  `PaperLib.Convex.finsetMinEnvelope_le`, `PaperLib.Convex.le_finsetMinEnvelope`,
  `PaperLib.Convex.le_finsetMinEnvelope_iff`, `PaperLib.Convex.exists_mem_eq_finsetMinEnvelope`,
  `PaperLib.Convex.finsetMinEnvelope_mono`, `PaperLib.Convex.finsetMinEnvelope_antitone_finset`,
  `PaperLib.Convex.finsetMinEnvelope_add_const`, `PaperLib.Convex.finsetMinEnvelope_smul_nonneg`,
  `PaperLib.Convex.concaveOn_finsetMinEnvelope`, `PaperLib.Convex.continuousOn_finsetMinEnvelope`,
  `PaperLib.Convex.continuous_finsetMinEnvelope`, `PaperLib.Convex.activeMinSet_def`,
  `PaperLib.Convex.mem_activeMinSet_iff`, `PaperLib.Convex.activeMinSet_subset`,
  `PaperLib.Convex.activeMinSet_nonempty`, `PaperLib.Convex.activeMinSet_singleton`.
* `PaperLib.Convex.concaveSuperdiff_def`, `PaperLib.Convex.mem_concaveSuperdiff_iff`,
  `PaperLib.Convex.le_add_of_mem_concaveSuperdiff`,
  `PaperLib.Convex.mem_concaveSuperdiff_iff_isMaxOn_sub`,
  `PaperLib.Convex.mem_concaveSuperdiff_iff_neg_mem_subdifferential`,
  `PaperLib.Convex.mem_subdifferential_neg_iff_neg_mem_concaveSuperdiff`,
  `PaperLib.Convex.concaveSuperdiff_eq_neg_preimage_subdifferential`,
  `PaperLib.Convex.convex_concaveSuperdiff`, `PaperLib.Convex.isClosed_concaveSuperdiff`,
  `PaperLib.Convex.mem_concaveSuperdiff_of_affine`, `PaperLib.Convex.add_mem_concaveSuperdiff`,
  `PaperLib.Convex.smul_mem_concaveSuperdiff`, `PaperLib.Convex.mem_concaveSuperdiff_innerₗ_iff`,
  `PaperLib.Convex.mem_concaveSuperdiff_innerₗ_affine`,
  `PaperLib.Convex.concaveSuperdiff_innerₗ_affine_eq`,
  `PaperLib.Convex.isClosed_concaveSuperdiff_innerₗ`.
* `PaperLib.Convex.mem_concaveSuperdiff_finsetMinEnvelope_of_mem_activeMinSet`,
  `PaperLib.Convex.sum_smul_mem_concaveSuperdiff_finsetMinEnvelope`,
  `PaperLib.Convex.convexHull_iUnion_concaveSuperdiff_subset`,
  `PaperLib.Convex.mem_concaveSuperdiff_finsetMinEnvelope_inner_affine`,
  `PaperLib.Convex.sum_smul_mem_concaveSuperdiff_finsetMinEnvelope_inner_affine`.
* `PaperLib.Convex.sum_smul_mem_concaveSuperdiff`,
  `PaperLib.Convex.neg_sum_smul_mem_subdifferential`,
  `PaperLib.Convex.sum_softmax_mul_sub_le_logSumExp_sub`,
  `PaperLib.Convex.convexOn_logSumExp_neg_comp`,
  `PaperLib.Convex.convexOn_univ_logSumExp_neg_comp`,
  `PaperLib.Convex.continuousOn_logSumExp_neg_comp`,
  `PaperLib.Convex.continuous_logSumExp_neg_comp`, `PaperLib.Convex.le_logSumExp_neg_comp_add`,
  `PaperLib.Convex.neg_sum_softmax_smul_mem_subdifferential_logSumExp`,
  `PaperLib.Convex.neg_sum_softmax_smul_add_mem_subdifferential_logSumExp_add`,
  `PaperLib.Convex.le_logSumExp_neg_comp_add_inner`,
  `PaperLib.Convex.neg_sum_softmax_smul_mem_subdifferential_logSumExp_inner`,
  `PaperLib.Convex.neg_sum_softmax_smul_add_mem_subdifferential_logSumExp_add_inner`.
* Witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `PaperLib.Convex.finsetMinEnvelope_fin_two_coord_eq_min`,
  `PaperLib.Convex.activeMinSet_fin_two_coord_diag`,
  `PaperLib.Convex.activeMinSet_fin_two_coord_strict`,
  `PaperLib.Convex.basis_zero_mem_concaveSuperdiff_fin_two_coord`,
  `PaperLib.Convex.basis_one_mem_concaveSuperdiff_fin_two_coord`,
  `PaperLib.Convex.midpoint_mem_concaveSuperdiff_fin_two_coord`,
  `PaperLib.Convex.neg_basis_zero_not_mem_concaveSuperdiff_fin_two_coord`,
  `PaperLib.Convex.two_basis_zero_not_mem_concaveSuperdiff_fin_two_coord`,
  `PaperLib.Convex.neg_basis_zero_mem_subdifferential_logSumExp_fin_two`,
  `PaperLib.Convex.pos_basis_zero_not_mem_subdifferential_logSumExp_fin_two`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
* Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
* John M. Danskin, "The Theory of Max-Min, with Applications", *SIAM Journal on Applied
  Mathematics* (1966), DOI `10.1137/0114053`.
* Frank H. Clarke, *Optimization and Nonsmooth Analysis*, Society for Industrial and Applied
  Mathematics, 1990, DOI `10.1137/1.9781611971309`.
* Jean-Baptiste Hiriart-Urruty and Claude Lemaréchal, *Convex Analysis and Minimization Algorithms
  I*, Springer, 1993, DOI `10.1007/978-3-662-02796-7`.
* Ekaterina Kotliarova, Alexander Gasnikov, Evgenia Gasnikova, Demyan Yarmoshik, *Finding
  equilibrium in two-stage traffic assignment model*, arXiv:2012.04516 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.Convex

/-! ### Finite-family pointwise minimum envelope -/

section FinsetMinEnvelope

variable {ι E : Type*}

/-- Pointwise minimum envelope of a finite nonempty family `f : ι → E → ℝ` indexed by `s`. -/
@[expose] def finsetMinEnvelope (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) : ℝ :=
  s.inf' hs fun k ↦ f k x

/-- Definitional function-level formula for `PaperLib.Convex.finsetMinEnvelope`. -/
theorem finsetMinEnvelope_def (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) :
    finsetMinEnvelope s hs f = fun x ↦ s.inf' hs fun k ↦ f k x := rfl

/-- Pointwise evaluation formula expressing `PaperLib.Convex.finsetMinEnvelope` as
`Finset.inf'`. -/
theorem finsetMinEnvelope_eq_inf' (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) :
    finsetMinEnvelope s hs f x = s.inf' hs fun k ↦ f k x := rfl

/-- On a singleton `{k}`, `PaperLib.Convex.finsetMinEnvelope` evaluates to `f k x`. -/
@[simp, grind =]
theorem finsetMinEnvelope_singleton (k : ι) {hs : ({k} : Finset ι).Nonempty}
    (f : ι → E → ℝ) (x : E) :
    finsetMinEnvelope {k} hs f x = f k x := by
  simp [finsetMinEnvelope_eq_inf']

/-- On a constant family `fun _ ↦ g`, `PaperLib.Convex.finsetMinEnvelope` evaluates to `g x`. -/
@[simp]
theorem finsetMinEnvelope_const (s : Finset ι) (hs : s.Nonempty) (g : E → ℝ) (x : E) :
    finsetMinEnvelope s hs (fun _ ↦ g) x = g x := by
  simp [finsetMinEnvelope_eq_inf']

/-- The envelope `finsetMinEnvelope s hs f x` is at most every branch `f k x` (`k ∈ s`). -/
theorem finsetMinEnvelope_le (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (x : E)
    {k : ι} (hk : k ∈ s) :
    finsetMinEnvelope s hs f x ≤ f k x :=
  s.inf'_le (fun j ↦ f j x) hk

/-- Lower bound for `PaperLib.Convex.finsetMinEnvelope` from branchwise lower bounds. -/
theorem le_finsetMinEnvelope {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ} {x : E} {y : ℝ}
    (h : ∀ k ∈ s, y ≤ f k x) :
    y ≤ finsetMinEnvelope s hs f x :=
  s.le_inf' hs (fun j ↦ f j x) h

/-- Order characterization of lower bounds on `PaperLib.Convex.finsetMinEnvelope`. -/
@[grind =]
theorem le_finsetMinEnvelope_iff {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ} {x : E}
    {y : ℝ} :
    y ≤ finsetMinEnvelope s hs f x ↔ ∀ k ∈ s, y ≤ f k x :=
  Finset.le_inf'_iff hs (fun j ↦ f j x)

/-- Attainment of the finite minimum: some `k ∈ s` satisfies
`f k x = finsetMinEnvelope s hs f x`. -/
theorem exists_mem_eq_finsetMinEnvelope (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ)
    (x : E) :
    ∃ k ∈ s, f k x = finsetMinEnvelope s hs f x := by
  obtain ⟨k, hk, hmin⟩ := s.exists_mem_eq_inf' hs fun j ↦ f j x
  exact ⟨k, hk, hmin.symm⟩

/-- Pointwise monotonicity of `PaperLib.Convex.finsetMinEnvelope` in the family `f`. -/
theorem finsetMinEnvelope_mono {s : Finset ι} (hs : s.Nonempty) {f g : ι → E → ℝ} {x : E}
    (h : ∀ k ∈ s, f k x ≤ g k x) :
    finsetMinEnvelope s hs f x ≤ finsetMinEnvelope s hs g x :=
  le_finsetMinEnvelope hs fun k hk ↦ (finsetMinEnvelope_le s hs f x hk).trans (h k hk)

/-- Set antitonicity of `PaperLib.Convex.finsetMinEnvelope`: enlarging `s` can only lower the
minimum. -/
theorem finsetMinEnvelope_antitone_finset {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : s ⊆ t) (f : ι → E → ℝ) (x : E) :
    finsetMinEnvelope t ht f x ≤ finsetMinEnvelope s hs f x :=
  le_finsetMinEnvelope hs fun _ hk ↦ finsetMinEnvelope_le t ht f x (hst hk)

/-- Adding a constant `c` to every branch shifts `PaperLib.Convex.finsetMinEnvelope` by `c`. -/
theorem finsetMinEnvelope_add_const (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ)
    (c : ℝ) (x : E) :
    finsetMinEnvelope s hs (fun k y ↦ f k y + c) x = finsetMinEnvelope s hs f x + c := by
  refine le_antisymm ?_
    (le_finsetMinEnvelope hs fun _ hk ↦ add_le_add (finsetMinEnvelope_le s hs f x hk) le_rfl)
  obtain ⟨k, hk, hmin⟩ := exists_mem_eq_finsetMinEnvelope s hs f x
  exact (finsetMinEnvelope_le s hs (fun j y ↦ f j y + c) x hk).trans_eq (by rw [hmin])

/-- Scaling every branch by `c ≥ 0` scales `PaperLib.Convex.finsetMinEnvelope` by `c`. -/
theorem finsetMinEnvelope_smul_nonneg (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (x : E) :
    finsetMinEnvelope s hs (fun k y ↦ c * f k y) x = c * finsetMinEnvelope s hs f x := by
  refine le_antisymm ?_
    (le_finsetMinEnvelope hs fun _ hk ↦
      mul_le_mul_of_nonneg_left (finsetMinEnvelope_le s hs f x hk) hc)
  obtain ⟨k, hk, hmin⟩ := exists_mem_eq_finsetMinEnvelope s hs f x
  exact (finsetMinEnvelope_le s hs (fun j y ↦ c * f j y) x hk).trans_eq (by rw [hmin])

/-- Active minimizer index set for `PaperLib.Convex.finsetMinEnvelope` at `x`: the indices `k ∈ s`
where `f k x` attains the pointwise minimum. -/
@[expose] def activeMinSet (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) : Set ι :=
  {k | k ∈ s ∧ f k x = finsetMinEnvelope s hs f x}

/-- Definitional formula for `PaperLib.Convex.activeMinSet`. -/
theorem activeMinSet_def (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) :
    activeMinSet s hs f x = {k | k ∈ s ∧ f k x = finsetMinEnvelope s hs f x} := rfl

/-- Membership characterization for `PaperLib.Convex.activeMinSet`. -/
@[simp, grind =]
theorem mem_activeMinSet_iff {s : Finset ι} {hs : s.Nonempty} {f : ι → E → ℝ} {x : E} {k : ι} :
    k ∈ activeMinSet s hs f x ↔ k ∈ s ∧ f k x = finsetMinEnvelope s hs f x := Iff.rfl

/-- Every active minimizer belongs to the indexing `Finset`. -/
theorem activeMinSet_subset (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) :
    activeMinSet s hs f x ⊆ (s : Set ι) := fun _ hk ↦ hk.1

/-- On a nonempty finite index set `s`, `PaperLib.Convex.activeMinSet` is nonempty at every
point. -/
theorem activeMinSet_nonempty (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) :
    (activeMinSet s hs f x).Nonempty := by
  obtain ⟨k, hk, hmin⟩ := exists_mem_eq_finsetMinEnvelope s hs f x
  exact ⟨k, hk, hmin⟩

/-- On a singleton index set `{k}`, `PaperLib.Convex.activeMinSet` equals `{k}`. -/
@[simp, grind =]
theorem activeMinSet_singleton (k : ι) {hs : ({k} : Finset ι).Nonempty}
    (f : ι → E → ℝ) (x : E) :
    activeMinSet {k} hs f x = {k} := by
  ext j
  simp only [mem_activeMinSet_iff, Finset.mem_singleton, finsetMinEnvelope_singleton,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ rfl⟩⟩

end FinsetMinEnvelope

section ConcaveContinuous

/-- Pointwise minimum of a finite nonempty family of concave functions on `S` is concave on `S`. -/
theorem concaveOn_finsetMinEnvelope {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} (hs : s.Nonempty) {S : Set E} {f : ι → E → ℝ}
    (hf : ∀ k ∈ s, ConcaveOn ℝ S (f k)) :
    ConcaveOn ℝ S (finsetMinEnvelope s hs f) := by
  have ⟨k₀, hk₀⟩ := hs
  refine ⟨(hf k₀ hk₀).1, fun x hx y hy a b ha hb hab ↦ le_finsetMinEnvelope hs fun k hk ↦ ?_⟩
  calc a • finsetMinEnvelope s hs f x + b • finsetMinEnvelope s hs f y
      ≤ a • f k x + b • f k y :=
        add_le_add (mul_le_mul_of_nonneg_left (finsetMinEnvelope_le s hs f x hk) ha)
          (mul_le_mul_of_nonneg_left (finsetMinEnvelope_le s hs f y hk) hb)
    _ ≤ f k (a • x + b • y) := (hf k hk).2 hx hy ha hb hab

/-- Pointwise minimum of a finite nonempty family of functions continuous on `S` is continuous
on `S`. -/
theorem continuousOn_finsetMinEnvelope {ι E : Type*} [TopologicalSpace E]
    {s : Finset ι} (hs : s.Nonempty) {S : Set E} {f : ι → E → ℝ}
    (hf : ∀ k ∈ s, ContinuousOn (f k) S) :
    ContinuousOn (finsetMinEnvelope s hs f) S := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k =>
    have hfun : finsetMinEnvelope {k} (Finset.singleton_nonempty k) f = f k := by
      ext x; exact finsetMinEnvelope_singleton k f x
    rw [hfun]; exact hf k (Finset.mem_singleton_self k)
  | cons k t hkt ht ih =>
    have hcons :
        finsetMinEnvelope (Finset.cons k t hkt) (Finset.cons_nonempty hkt) f =
          fun x ↦ f k x ⊓ finsetMinEnvelope t ht f x := by
      ext x
      refine le_antisymm
        (le_inf (finsetMinEnvelope_le _ _ _ x (Finset.mem_cons_self k t))
          (finsetMinEnvelope_antitone_finset ht _ (Finset.subset_cons hkt) f x))
        (le_finsetMinEnvelope _ fun j hj ↦ ?_)
      rcases Finset.mem_cons.mp hj with rfl | hjt
      · exact inf_le_left
      · exact inf_le_right.trans (finsetMinEnvelope_le t ht f x hjt)
    rw [hcons]
    exact (hf k (Finset.mem_cons_self k t)).inf
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Pointwise minimum of a finite nonempty family of continuous functions is continuous. -/
theorem continuous_finsetMinEnvelope {ι E : Type*} [TopologicalSpace E]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ} (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (finsetMinEnvelope s hs f) :=
  continuousOn_univ.mp (continuousOn_finsetMinEnvelope hs fun k hk ↦ (hf k hk).continuousOn)

end ConcaveContinuous

/-! ### Concave superdifferential and bridge to `TauCeti.subdifferential` -/

section ConcaveSuperdiffMonoid

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The concave superdifferential of `f : E → ℝ` at `x` with respect to the bilinear pairing
`B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`: slopes `g : F` satisfying `f x' ≤ f x + B (x' - x) g` for all `x'`. -/
@[expose] def concaveSuperdiff (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → ℝ) (x : E) : Set F :=
  {g | ∀ x', f x' ≤ f x + B (x' - x) g}

/-- Definitional formula for `PaperLib.Convex.concaveSuperdiff`. -/
theorem concaveSuperdiff_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → ℝ) (x : E) :
    concaveSuperdiff B f x = {g | ∀ x', f x' ≤ f x + B (x' - x) g} := rfl

/-- Membership characterization for `PaperLib.Convex.concaveSuperdiff`. -/
@[grind =]
theorem mem_concaveSuperdiff_iff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → ℝ} {x : E} {g : F} :
    g ∈ concaveSuperdiff B f x ↔ ∀ x', f x' ≤ f x + B (x' - x) g := Iff.rfl

/-- The supergradient inequality `f x' ≤ f x + B (x' - x) g` for `g ∈ concaveSuperdiff B f x`. -/
theorem le_add_of_mem_concaveSuperdiff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → ℝ} {x : E} {g : F}
    (hg : g ∈ concaveSuperdiff B f x) (x' : E) :
    f x' ≤ f x + B (x' - x) g := hg x'

/-- `g ∈ concaveSuperdiff B f x` iff `x` globally maximizes `z ↦ f z - B z g`. -/
theorem mem_concaveSuperdiff_iff_isMaxOn_sub (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → ℝ) (x : E)
    (g : F) :
    g ∈ concaveSuperdiff B f x ↔ IsMaxOn (fun z ↦ f z - B z g) Set.univ x := by
  rw [mem_concaveSuperdiff_iff, isMaxOn_iff]
  simp only [map_sub, LinearMap.sub_apply, Set.mem_univ, forall_const]
  constructor <;> intro h z <;> have := h z <;> linarith

/-- The concave superdifferential `PaperLib.Convex.concaveSuperdiff B f x` is convex. -/
theorem convex_concaveSuperdiff (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → ℝ) (x : E) :
    Convex ℝ (concaveSuperdiff B f x) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab x'
  have h₁ := le_add_of_mem_concaveSuperdiff hg₁ x'
  have h₂ := le_add_of_mem_concaveSuperdiff hg₂ x'
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hsplit : f x' = a * f x' + b * f x' := by rw [← add_mul, hab, one_mul]
  have hsplitx : f x = a * f x + b * f x := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- The concave superdifferential is closed whenever every functional `B v` is continuous on `F`. -/
theorem isClosed_concaveSuperdiff [TopologicalSpace F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hB : ∀ v, Continuous (B v)) (f : E → ℝ) (x : E) :
    IsClosed (concaveSuperdiff B f x) := by
  have heq : concaveSuperdiff B f x = ⋂ x', {g | f x' ≤ f x + B (x' - x) g} := by
    ext g; simp only [mem_concaveSuperdiff_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun x' ↦
    isClosed_le continuous_const (continuous_const.add (hB (x' - x)))

/-- The linear slope `g` belongs to `PaperLib.Convex.concaveSuperdiff` of `z ↦ B z g + c` at
`x`. -/
theorem mem_concaveSuperdiff_of_affine (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : F) (c : ℝ) (x : E) :
    g ∈ concaveSuperdiff B (fun z ↦ B z g + c) x := fun x' ↦ by
  simp only [map_sub, LinearMap.sub_apply]; linarith

/-- Sum rule for `PaperLib.Convex.concaveSuperdiff`: adding two functions adds their
supergradients. -/
theorem add_mem_concaveSuperdiff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f₁ f₂ : E → ℝ} {x : E}
    {g₁ g₂ : F} (h₁ : g₁ ∈ concaveSuperdiff B f₁ x) (h₂ : g₂ ∈ concaveSuperdiff B f₂ x) :
    g₁ + g₂ ∈ concaveSuperdiff B (fun z ↦ f₁ z + f₂ z) x := fun x' ↦ by
  rw [map_add]
  linarith [le_add_of_mem_concaveSuperdiff h₁ x', le_add_of_mem_concaveSuperdiff h₂ x']

/-- Nonnegative scaling rule for `PaperLib.Convex.concaveSuperdiff`. -/
theorem smul_mem_concaveSuperdiff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → ℝ} {x : E} {g : F}
    {c : ℝ} (hc : 0 ≤ c) (hg : g ∈ concaveSuperdiff B f x) :
    c • g ∈ concaveSuperdiff B (fun z ↦ c * f z) x := fun x' ↦ by
  rw [map_smul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (le_add_of_mem_concaveSuperdiff hg x') hc]

/-- Positive weighted sum rule for `PaperLib.Convex.concaveSuperdiff`. -/
theorem sum_smul_mem_concaveSuperdiff {α : Type*} {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    {S : Finset α} {d : α → ℝ} (hd : ∀ k ∈ S, 0 ≤ d k)
    {T : α → E → ℝ} {g : α → F} {x : E} (hg : ∀ k ∈ S, g k ∈ concaveSuperdiff B (T k) x) :
    ∑ k ∈ S, d k • g k ∈ concaveSuperdiff B (fun z ↦ ∑ k ∈ S, d k * T k z) x := fun x' ↦ by
  rw [map_sum]
  calc ∑ k ∈ S, d k * T k x'
      ≤ ∑ k ∈ S, d k * (T k x + B (x' - x) (g k)) :=
        Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (le_add_of_mem_concaveSuperdiff (hg k hk) x') (hd k hk)
    _ = ∑ k ∈ S, d k * T k x + ∑ k ∈ S, B (x' - x) (d k • g k) := by
        simp_rw [mul_add, Finset.sum_add_distrib, map_smul, smul_eq_mul]

end ConcaveSuperdiffMonoid

section ConcaveSuperdiffBridge

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Exact sign-reversal bridge between `PaperLib.Convex.concaveSuperdiff` and
`TauCeti.subdifferential`: `g` is a concave supergradient of `f` at `x` iff `-g` is a convex
subgradient of `-f` at `x`. -/
theorem mem_concaveSuperdiff_iff_neg_mem_subdifferential
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → ℝ) (x : E) (g : F) :
    g ∈ concaveSuperdiff B f x ↔ -g ∈ TauCeti.subdifferential B (fun z ↦ (-f z : EReal)) x := by
  have hcoe : (fun z ↦ (-f z : EReal)) = fun z ↦ ((-f z : ℝ) : EReal) := by
    ext z; exact (EReal.coe_neg (f z)).symm
  rw [hcoe, mem_concaveSuperdiff_iff, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun x' ↦ ?_
  rw [map_neg]; constructor <;> intro h <;> linarith

/-- Dual sign-reversal bridge: `y ∈ subdifferential B (-f) x ↔ -y ∈ concaveSuperdiff B f x`. -/
theorem mem_subdifferential_neg_iff_neg_mem_concaveSuperdiff
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → ℝ) (x : E) (y : F) :
    y ∈ TauCeti.subdifferential B (fun z ↦ (-f z : EReal)) x ↔ -y ∈ concaveSuperdiff B f x := by
  rw [mem_concaveSuperdiff_iff_neg_mem_subdifferential, neg_neg]

/-- Set-level bridge: `concaveSuperdiff B f x` is the negation preimage of
`subdifferential B (-f) x`. -/
theorem concaveSuperdiff_eq_neg_preimage_subdifferential
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → ℝ) (x : E) :
    concaveSuperdiff B f x = Neg.neg ⁻¹' TauCeti.subdifferential B (fun z ↦ (-f z : EReal)) x :=
  Set.ext fun g ↦ mem_concaveSuperdiff_iff_neg_mem_subdifferential B f x g

/-- Negative weighted sum rule in `TauCeti.subdifferential`: for `0 ≤ d k` and
`g k ∈ concaveSuperdiff B (T k) x`, `-(∑ k ∈ S, d k • g k)` lies in the subdifferential of
`z ↦ -(∑ k ∈ S, d k * T k z)` at `x`. -/
theorem neg_sum_smul_mem_subdifferential {α : Type*} {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    {S : Finset α} {d : α → ℝ} (hd : ∀ k ∈ S, 0 ≤ d k)
    {T : α → E → ℝ} {g : α → F} {x : E} (hg : ∀ k ∈ S, g k ∈ concaveSuperdiff B (T k) x) :
    -(∑ k ∈ S, d k • g k) ∈
      TauCeti.subdifferential B (fun z ↦ (-(∑ k ∈ S, d k * T k z) : EReal)) x :=
  (mem_concaveSuperdiff_iff_neg_mem_subdifferential B
    (fun z ↦ ∑ k ∈ S, d k * T k z) x (∑ k ∈ S, d k • g k)).mp
    (sum_smul_mem_concaveSuperdiff hd hg)

end ConcaveSuperdiffBridge

section ConcaveSuperdiffInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of `PaperLib.Convex.concaveSuperdiff` on a real inner product space with
`innerₗ H`. -/
-- Not `@[simp]`: `mem_concaveSuperdiff_iff` already rewrites the left-hand side.
theorem mem_concaveSuperdiff_innerₗ_iff {f : H → ℝ} {x g : H} :
    g ∈ concaveSuperdiff (innerₗ H) f x ↔ ∀ x', f x' ≤ f x + ⟪x' - x, g⟫ := Iff.rfl

/-- On a real inner product space, `a` belongs to `concaveSuperdiff (innerₗ H)` of
`z ↦ ⟪a, z⟫ + c` at every point `x`. -/
theorem mem_concaveSuperdiff_innerₗ_affine (a : H) (c : ℝ) (x : H) :
    a ∈ concaveSuperdiff (innerₗ H) (fun z ↦ ⟪a, z⟫ + c) x := by
  have hfun : (fun z : H ↦ ⟪a, z⟫ + c) = fun z ↦ innerₗ H z a + c := by
    ext z; exact congrArg (· + c) (real_inner_comm z a)
  rw [hfun]; exact mem_concaveSuperdiff_of_affine (innerₗ H) a c x

/-- On a real inner product space, `concaveSuperdiff (innerₗ H)` of `z ↦ ⟪a, z⟫ + c` at `x`
is the singleton `{a}`. -/
theorem concaveSuperdiff_innerₗ_affine_eq (a : H) (c : ℝ) (x : H) :
    concaveSuperdiff (innerₗ H) (fun z ↦ ⟪a, z⟫ + c) x = {a} := by
  ext g
  refine ⟨fun hg ↦ ?_, fun hga ↦ hga ▸ mem_concaveSuperdiff_innerₗ_affine a c x⟩
  have h := (mem_concaveSuperdiff_innerₗ_iff.mp hg) (x + (a - g))
  have hlin : ⟪a, x + (a - g)⟫ = ⟪a, x⟫ + ⟪a - g, a⟫ := by
    rw [inner_add_right, real_inner_comm a (a - g)]
  rw [hlin, add_sub_cancel_left] at h
  have hnonpos : ⟪a - g, a - g⟫ ≤ 0 := by rw [inner_sub_right]; linarith
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm hnonpos real_inner_self_nonneg))).symm

/-- On a real inner product space, `PaperLib.Convex.concaveSuperdiff (innerₗ H) f x` is
closed. -/
theorem isClosed_concaveSuperdiff_innerₗ (f : H → ℝ) (x : H) :
    IsClosed (concaveSuperdiff (innerₗ H) f x) :=
  isClosed_concaveSuperdiff (fun _ ↦ continuous_const.inner continuous_id) f x

end ConcaveSuperdiffInner

/-! ### Demyanov–Danskin active-branch supergradient theorem -/

section DemyanovDanskin

variable {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- Active-branch supergradient theorem (Demyanov–Danskin): any concave supergradient of an
active branch `f k` at `x` is a concave supergradient of
`PaperLib.Convex.finsetMinEnvelope s hs f`. -/
theorem mem_concaveSuperdiff_finsetMinEnvelope_of_mem_activeMinSet
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {s : Finset ι} {hs : s.Nonempty} {f : ι → E → ℝ} {x : E}
    {k : ι} {g : F} (hk : k ∈ activeMinSet s hs f x) (hg : g ∈ concaveSuperdiff B (f k) x) :
    g ∈ concaveSuperdiff B (finsetMinEnvelope s hs f) x := fun x' ↦
  calc finsetMinEnvelope s hs f x'
      ≤ f k x' := finsetMinEnvelope_le s hs f x' hk.1
    _ ≤ f k x + B (x' - x) g := le_add_of_mem_concaveSuperdiff hg x'
    _ = finsetMinEnvelope s hs f x + B (x' - x) g := by rw [hk.2]

/-- Convex-combination closure for Demyanov–Danskin supergradients: any probability-weighted
combination of supergradients of active branches belongs to
`PaperLib.Convex.concaveSuperdiff B (finsetMinEnvelope s hs f) x`. -/
theorem sum_smul_mem_concaveSuperdiff_finsetMinEnvelope
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ} {x : E}
    {w : ι → ℝ} {g : ι → F} (hw_nonneg : ∀ k ∈ s, 0 ≤ w k) (hw_sum : ∑ k ∈ s, w k = 1)
    (hsupp : ∀ k ∈ s, w k ≠ 0 → k ∈ activeMinSet s hs f x)
    (hg : ∀ k ∈ s, w k ≠ 0 → g k ∈ concaveSuperdiff B (f k) x) :
    ∑ k ∈ s, w k • g k ∈ concaveSuperdiff B (finsetMinEnvelope s hs f) x := fun x' ↦ by
  rw [map_sum]
  have hterm : ∀ k ∈ s,
      w k * finsetMinEnvelope s hs f x' ≤
        w k * finsetMinEnvelope s hs f x + B (x' - x) (w k • g k) := fun k hk ↦ by
    by_cases hwk : w k = 0
    · simp [hwk]
    · have hmem := mem_concaveSuperdiff_finsetMinEnvelope_of_mem_activeMinSet
        (hsupp k hk hwk) (hg k hk hwk)
      rw [map_smul, smul_eq_mul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (le_add_of_mem_concaveSuperdiff hmem x') (hw_nonneg k hk)
  calc finsetMinEnvelope s hs f x'
      = (∑ k ∈ s, w k) * finsetMinEnvelope s hs f x' := by rw [hw_sum, one_mul]
    _ = ∑ k ∈ s, w k * finsetMinEnvelope s hs f x' := Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ s, (w k * finsetMinEnvelope s hs f x + B (x' - x) (w k • g k)) :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ s, w k) * finsetMinEnvelope s hs f x + ∑ k ∈ s, B (x' - x) (w k • g k) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = finsetMinEnvelope s hs f x + ∑ k ∈ s, B (x' - x) (w k • g k) := by rw [hw_sum, one_mul]

/-- The convex hull of the union of active-branch superdifferentials lies inside
`PaperLib.Convex.concaveSuperdiff B (finsetMinEnvelope s hs f) x`. -/
theorem convexHull_iUnion_concaveSuperdiff_subset
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) :
    convexHull ℝ (⋃ k ∈ activeMinSet s hs f x, concaveSuperdiff B (f k) x) ⊆
      concaveSuperdiff B (finsetMinEnvelope s hs f) x := by
  refine convexHull_min ?_ (convex_concaveSuperdiff B (finsetMinEnvelope s hs f) x)
  rintro g hg
  simp only [Set.mem_iUnion, exists_prop] at hg
  obtain ⟨k, hk, hgk⟩ := hg
  exact mem_concaveSuperdiff_finsetMinEnvelope_of_mem_activeMinSet hk hgk

/-- Hilbert-space affine-family specialization of Demyanov–Danskin for a single active index. -/
theorem mem_concaveSuperdiff_finsetMinEnvelope_inner_affine {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s : Finset ι} {hs : s.Nonempty} {a : ι → H} {c : ι → ℝ} {x : H} {k : ι}
    (hk : k ∈ activeMinSet s hs (fun j z ↦ ⟪a j, z⟫ + c j) x) :
    a k ∈ concaveSuperdiff (innerₗ H) (finsetMinEnvelope s hs fun j z ↦ ⟪a j, z⟫ + c j) x :=
  mem_concaveSuperdiff_finsetMinEnvelope_of_mem_activeMinSet hk
    (mem_concaveSuperdiff_innerₗ_affine (a k) (c k) x)

/-- Hilbert-space affine-family convex combination rule for Demyanov–Danskin supergradients. -/
theorem sum_smul_mem_concaveSuperdiff_finsetMinEnvelope_inner_affine {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s : Finset ι} (hs : s.Nonempty) {a : ι → H} {c : ι → ℝ} {x : H} {w : ι → ℝ}
    (hw_nonneg : ∀ k ∈ s, 0 ≤ w k) (hw_sum : ∑ k ∈ s, w k = 1)
    (hsupp : ∀ k ∈ s, w k ≠ 0 → k ∈ activeMinSet s hs (fun j z ↦ ⟪a j, z⟫ + c j) x) :
    ∑ k ∈ s, w k • a k ∈ concaveSuperdiff (innerₗ H)
      (finsetMinEnvelope s hs fun j z ↦ ⟪a j, z⟫ + c j) x :=
  sum_smul_mem_concaveSuperdiff_finsetMinEnvelope hs hw_nonneg hw_sum hsupp fun k _ _ ↦
    mem_concaveSuperdiff_innerₗ_affine (a k) (c k) x

end DemyanovDanskin

/-! ### Log-sum-exp composition: convexity, continuity, and exact subgradients -/

section LogSumExpComposition

variable {α : Type*}

/-- Variational supporting inequality for `Finset.logSumExp`: on a nonempty finite set `S`,
`∑ k ∈ S, S.softmax u k * (v k - u k) ≤ S.logSumExp v - S.logSumExp u`. -/
theorem sum_softmax_mul_sub_le_logSumExp_sub {S : Finset α} (hS : S.Nonempty) (u v : α → ℝ) :
    ∑ k ∈ S, S.softmax u k * (v k - u k) ≤ S.logSumExp v - S.logSumExp u := by
  have hp : S.IsSimplexWeightOn (S.softmax u) := Finset.isSimplexWeightOn_softmax hS u
  have heq :
      ∑ k ∈ S, S.softmax u k * u k - ∑ k ∈ S, S.softmax u k * Real.log (S.softmax u k) =
        S.logSumExp u :=
    (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp u).mpr fun _ _ ↦ rfl
  have hle :
      ∑ k ∈ S, S.softmax u k * v k - ∑ k ∈ S, S.softmax u k * Real.log (S.softmax u k) ≤
        S.logSumExp v :=
    Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp v
  have hdiff :
      ∑ k ∈ S, S.softmax u k * (v k - u k) =
        ∑ k ∈ S, S.softmax u k * v k - ∑ k ∈ S, S.softmax u k * u k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Convexity of `z ↦ γ * S.logSumExp (fun k ↦ (-T k z + c k) / γ)` on `Ω` whenever each `T k`
(`k ∈ S`) is concave on `Ω`, `S` is nonempty, and `0 < γ`. -/
theorem convexOn_logSumExp_neg_comp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Finset α} (hS : S.Nonempty) {γ : ℝ} (hγ : 0 < γ) (c : α → ℝ)
    {Ω : Set E} {T : α → E → ℝ} (hT : ∀ k ∈ S, ConcaveOn ℝ Ω (T k)) :
    ConvexOn ℝ Ω fun z ↦ γ * S.logSumExp fun k ↦ (-T k z + c k) / γ := by
  have ⟨k₀, hk₀⟩ := hS
  refine ⟨(hT k₀ hk₀).1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmono :
      S.logSumExp (fun k ↦ (-T k (a • x + b • y) + c k) / γ) ≤
        S.logSumExp (a • (fun k ↦ (-T k x + c k) / γ) + b • (fun k ↦ (-T k y + c k) / γ)) := by
    refine Finset.logSumExp_mono hS fun k hk ↦ ?_
    have hconc := (hT k hk).2 hx hy ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconc ⊢
    rw [div_le_iff₀ hγ]
    have hmul :
        (a * ((-T k x + c k) / γ) + b * ((-T k y + c k) / γ)) * γ =
          a * (-T k x + c k) + b * (-T k y + c k) := by
      have hne : γ ≠ 0 := hγ.ne'; field_simp
    rw [hmul]
    have hc : c k = a * c k + b * c k := by rw [← add_mul, hab, one_mul]
    linarith
  have hconv := (Finset.convexOn_univ_logSumExp hS).2
    (Set.mem_univ (fun k ↦ (-T k x + c k) / γ))
    (Set.mem_univ (fun k ↦ (-T k y + c k) / γ)) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  calc γ * S.logSumExp (fun k ↦ (-T k (a • x + b • y) + c k) / γ)
      ≤ γ * S.logSumExp (a • (fun k ↦ (-T k x + c k) / γ) +
          b • (fun k ↦ (-T k y + c k) / γ)) := mul_le_mul_of_nonneg_left hmono hγ.le
    _ ≤ γ * (a * S.logSumExp (fun k ↦ (-T k x + c k) / γ) +
          b * S.logSumExp (fun k ↦ (-T k y + c k) / γ)) :=
        mul_le_mul_of_nonneg_left hconv hγ.le
    _ = a * (γ * S.logSumExp (fun k ↦ (-T k x + c k) / γ)) +
          b * (γ * S.logSumExp (fun k ↦ (-T k y + c k) / γ)) := by ring

/-- Global convexity on `Set.univ` of `z ↦ γ * S.logSumExp (fun k ↦ (-T k z + c k) / γ)` when
each `T k` (`k ∈ S`) is concave on `Set.univ`, `S` is nonempty, and `0 < γ`. -/
theorem convexOn_univ_logSumExp_neg_comp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Finset α} (hS : S.Nonempty) {γ : ℝ} (hγ : 0 < γ) (c : α → ℝ)
    {T : α → E → ℝ} (hT : ∀ k ∈ S, ConcaveOn ℝ Set.univ (T k)) :
    ConvexOn ℝ Set.univ fun z ↦ γ * S.logSumExp fun k ↦ (-T k z + c k) / γ :=
  convexOn_logSumExp_neg_comp hS hγ c hT

/-- Continuity on `Ω` of `z ↦ γ * S.logSumExp (fun k ↦ (-T k z + c k) / γ)` when `S` is nonempty
and each `T k` (`k ∈ S`) is continuous on `Ω` (valid for all `γ : ℝ`; at `γ = 0`, division is
totalized to `0` so the map is identically `0`). -/
theorem continuousOn_logSumExp_neg_comp {E : Type*} [TopologicalSpace E]
    {S : Finset α} (hS : S.Nonempty) (γ : ℝ) (c : α → ℝ)
    {Ω : Set E} {T : α → E → ℝ} (hT : ∀ k ∈ S, ContinuousOn (T k) Ω) :
    ContinuousOn (fun z ↦ γ * S.logSumExp fun k ↦ (-T k z + c k) / γ) Ω := by
  have hsum : ContinuousOn (fun z ↦ ∑ k ∈ S, Real.exp ((-T k z + c k) / γ)) Ω :=
    continuousOn_finsetSum S fun k hk ↦
      Real.continuous_exp.comp_continuousOn (((hT k hk).neg.add continuousOn_const).div_const γ)
  have hne : ∀ z ∈ Ω, ∑ k ∈ S, Real.exp ((-T k z + c k) / γ) ≠ 0 :=
    fun z _ ↦ (S.sum_exp_pos hS fun k ↦ (-T k z + c k) / γ).ne'
  exact continuousOn_const.mul (hsum.log hne)

/-- Continuity of `z ↦ γ * S.logSumExp (fun k ↦ (-T k z + c k) / γ)` when `S` is nonempty and
each `T k` (`k ∈ S`) is continuous (valid for all `γ : ℝ`). -/
theorem continuous_logSumExp_neg_comp {E : Type*} [TopologicalSpace E]
    {S : Finset α} (hS : S.Nonempty) (γ : ℝ) (c : α → ℝ)
    {T : α → E → ℝ} (hT : ∀ k ∈ S, Continuous (T k)) :
    Continuous fun z ↦ γ * S.logSumExp fun k ↦ (-T k z + c k) / γ :=
  continuousOn_univ.mp (continuousOn_logSumExp_neg_comp hS γ c fun k hk ↦ (hT k hk).continuousOn)

/-- Real supporting inequality for `Finset.logSumExp` composition with concave functions (requiring
only `[AddCommMonoid F]`): if `g k ∈ concaveSuperdiff B (T k) x` for all `k ∈ S`, `S` is nonempty,
and `0 < γ`, then `γ * S.logSumExp f_x ≤ γ * S.logSumExp f_z + B (z - x) (∑ k ∈ S, p k • g k)`. -/
theorem le_logSumExp_neg_comp_add {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {S : Finset α} (hS : S.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (c : α → ℝ) {T : α → E → ℝ} {g : α → F} {x : E}
    (hg : ∀ k ∈ S, g k ∈ concaveSuperdiff B (T k) x) (z : E) :
    γ * S.logSumExp (fun k ↦ (-T k x + c k) / γ) ≤
      γ * S.logSumExp (fun k ↦ (-T k z + c k) / γ) +
        B (z - x) (∑ k ∈ S, S.softmax (fun j ↦ (-T j x + c j) / γ) k • g k) := by
  let u : α → ℝ := fun k ↦ (-T k x + c k) / γ
  let v : α → ℝ := fun k ↦ (-T k z + c k) / γ
  have hvar := mul_le_mul_of_nonneg_left (sum_softmax_mul_sub_le_logSumExp_sub hS u v) hγ.le
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hlhs :
      γ * ∑ k ∈ S, S.softmax u k * (v k - u k) = ∑ k ∈ S, S.softmax u k * (T k x - T k z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [u, v]; field_simp; ring
  have hsup :
      -(B (z - x) (∑ k ∈ S, S.softmax u k • g k)) ≤ ∑ k ∈ S, S.softmax u k * (T k x - T k z) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [map_smul, smul_eq_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [le_add_of_mem_concaveSuperdiff (hg k hk) z])
      (S.softmax_nonneg u k)
  linarith

section PairedGroup

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- **Exact subgradient composition rule for `Finset.logSumExp` (with the minus sign)**:
for nonempty `S`, `0 < γ`, and `g k ∈ concaveSuperdiff B (T k) x` (`k ∈ S`),
`-(∑ k ∈ S, S.softmax (fun j ↦ (-T j x + c j) / γ) k • g k)` belongs to
`TauCeti.subdifferential B (fun z ↦ (γ * S.logSumExp (fun k ↦ (-T k z + c k) / γ) : EReal)) x`. -/
theorem neg_sum_softmax_smul_mem_subdifferential_logSumExp
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {S : Finset α} (hS : S.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (c : α → ℝ) {T : α → E → ℝ} {g : α → F} {x : E}
    (hg : ∀ k ∈ S, g k ∈ concaveSuperdiff B (T k) x) :
    -(∑ k ∈ S, S.softmax (fun j ↦ (-T j x + c j) / γ) k • g k) ∈
      TauCeti.subdifferential B
        (fun z ↦ ((γ * S.logSumExp fun k ↦ (-T k z + c k) / γ : ℝ) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro z; rw [map_neg]; linarith [le_logSumExp_neg_comp_add hS hγ c hg z]

/-- Sum rule combining `PaperLib.Convex.neg_sum_softmax_smul_mem_subdifferential_logSumExp` with
an auxiliary real-valued function `φ` having subgradient `v` at `x`. -/
theorem neg_sum_softmax_smul_add_mem_subdifferential_logSumExp_add
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {S : Finset α} (hS : S.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (c : α → ℝ) {T : α → E → ℝ} {g : α → F} {φ : E → ℝ} {x : E} {v : F}
    (hg : ∀ k ∈ S, g k ∈ concaveSuperdiff B (T k) x)
    (hv : v ∈ TauCeti.subdifferential B (fun z ↦ (φ z : EReal)) x) :
    -(∑ k ∈ S, S.softmax (fun j ↦ (-T j x + c j) / γ) k • g k) + v ∈
      TauCeti.subdifferential B
        (fun z ↦ (((γ * S.logSumExp fun k ↦ (-T k z + c k) / γ) + φ z : ℝ) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hv ⊢
  intro z
  rw [map_add, map_neg]
  linarith [le_logSumExp_neg_comp_add hS hγ c hg z, hv z]

end PairedGroup

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hilbert-space (`innerₗ H`) specialization of `PaperLib.Convex.le_logSumExp_neg_comp_add`. -/
theorem le_logSumExp_neg_comp_add_inner {S : Finset α} (hS : S.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (c : α → ℝ) {T : α → H → ℝ} {g : α → H} {x : H}
    (hg : ∀ k ∈ S, g k ∈ concaveSuperdiff (innerₗ H) (T k) x) (z : H) :
    γ * S.logSumExp (fun k ↦ (-T k x + c k) / γ) ≤
      γ * S.logSumExp (fun k ↦ (-T k z + c k) / γ) +
        ⟪z - x, ∑ k ∈ S, S.softmax (fun j ↦ (-T j x + c j) / γ) k • g k⟫ :=
  le_logSumExp_neg_comp_add (B := innerₗ H) hS hγ c hg z

/-- Hilbert-space (`innerₗ H`) specialization of
`PaperLib.Convex.neg_sum_softmax_smul_mem_subdifferential_logSumExp`. -/
theorem neg_sum_softmax_smul_mem_subdifferential_logSumExp_inner
    {S : Finset α} (hS : S.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (c : α → ℝ) {T : α → H → ℝ} {g : α → H} {x : H}
    (hg : ∀ k ∈ S, g k ∈ concaveSuperdiff (innerₗ H) (T k) x) :
    -(∑ k ∈ S, S.softmax (fun j ↦ (-T j x + c j) / γ) k • g k) ∈
      TauCeti.subdifferential (innerₗ H)
        (fun z ↦ ((γ * S.logSumExp fun k ↦ (-T k z + c k) / γ : ℝ) : EReal)) x :=
  neg_sum_softmax_smul_mem_subdifferential_logSumExp (B := innerₗ H) hS hγ c hg

/-- Hilbert-space (`innerₗ H`) specialization of
`PaperLib.Convex.neg_sum_softmax_smul_add_mem_subdifferential_logSumExp_add`. -/
theorem neg_sum_softmax_smul_add_mem_subdifferential_logSumExp_add_inner
    {S : Finset α} (hS : S.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (c : α → ℝ) {T : α → H → ℝ} {g : α → H} {φ : H → ℝ} {x v : H}
    (hg : ∀ k ∈ S, g k ∈ concaveSuperdiff (innerₗ H) (T k) x)
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x) :
    -(∑ k ∈ S, S.softmax (fun j ↦ (-T j x + c j) / γ) k • g k) + v ∈
      TauCeti.subdifferential (innerₗ H)
        (fun z ↦ (((γ * S.logSumExp fun k ↦ (-T k z + c k) / γ) + φ z : ℝ) : EReal)) x :=
  neg_sum_softmax_smul_add_mem_subdifferential_logSumExp_add (B := innerₗ H) hS hγ c hg hv

end InnerProduct

end LogSumExpComposition

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma basis_zero_mem_coord_superdiff (x : EuclideanSpace ℝ (Fin 2)) :
    !₂[(1 : ℝ), 0] ∈ concaveSuperdiff (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) x := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) =
      fun z ↦ ⟪!₂[(1 : ℝ), 0], z⟫ + 0 := by
    ext z; rw [inner_fin_two]; simp
  rw [hfun]; exact mem_concaveSuperdiff_innerₗ_affine !₂[(1 : ℝ), 0] 0 x

private lemma basis_one_mem_coord_superdiff (x : EuclideanSpace ℝ (Fin 2)) :
    !₂[(0 : ℝ), 1] ∈ concaveSuperdiff (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) x := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) =
      fun z ↦ ⟪!₂[(0 : ℝ), 1], z⟫ + 0 := by
    ext z; rw [inner_fin_two]; simp
  rw [hfun]; exact mem_concaveSuperdiff_innerₗ_affine !₂[(0 : ℝ), 1] 0 x

/-- On `EuclideanSpace ℝ (Fin 2)`, the `finsetMinEnvelope` of the two coordinate projections
equals `x ↦ min (x 0) (x 1)`. -/
theorem finsetMinEnvelope_fin_two_coord_eq_min (x : EuclideanSpace ℝ (Fin 2)) :
    finsetMinEnvelope (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (fun k (z : EuclideanSpace ℝ (Fin 2)) ↦ z k) x = min (x 0) (x 1) := by
  refine le_antisymm
    (le_min (finsetMinEnvelope_le _ Finset.univ_nonempty _ x (Finset.mem_univ 0))
      (finsetMinEnvelope_le _ Finset.univ_nonempty _ x (Finset.mem_univ 1)))
    (le_finsetMinEnvelope Finset.univ_nonempty fun k _ ↦ ?_)
  fin_cases k
  · exact min_le_left (x 0) (x 1)
  · exact min_le_right (x 0) (x 1)

/-- At `!₂[1, 1]`, both coordinate indices `0` and `1` are active in `x ↦ min (x 0) (x 1)`. -/
theorem activeMinSet_fin_two_coord_diag :
    (0 : Fin 2) ∈ activeMinSet Finset.univ Finset.univ_nonempty
        (fun k (z : EuclideanSpace ℝ (Fin 2)) ↦ z k) !₂[(1 : ℝ), 1] ∧
      (1 : Fin 2) ∈ activeMinSet Finset.univ Finset.univ_nonempty
        (fun k (z : EuclideanSpace ℝ (Fin 2)) ↦ z k) !₂[(1 : ℝ), 1] := by
  simp only [mem_activeMinSet_iff, Finset.mem_univ, true_and,
    finsetMinEnvelope_fin_two_coord_eq_min]
  norm_num

/-- At `!₂[0, 1]`, index `0` is active while `1` is inactive (positive and negative witness for
`PaperLib.Convex.activeMinSet`). -/
theorem activeMinSet_fin_two_coord_strict :
    (0 : Fin 2) ∈ activeMinSet Finset.univ Finset.univ_nonempty
        (fun k (z : EuclideanSpace ℝ (Fin 2)) ↦ z k) !₂[(0 : ℝ), 1] ∧
      (1 : Fin 2) ∉ activeMinSet Finset.univ Finset.univ_nonempty
        (fun k (z : EuclideanSpace ℝ (Fin 2)) ↦ z k) !₂[(0 : ℝ), 1] := by
  simp only [mem_activeMinSet_iff, Finset.mem_univ, true_and,
    finsetMinEnvelope_fin_two_coord_eq_min]
  norm_num

/-- Positive witness: `!₂[1, 0]` lies in `concaveSuperdiff` of `x ↦ min (x 0) (x 1)`
at `!₂[1, 1]`. -/
theorem basis_zero_mem_concaveSuperdiff_fin_two_coord :
    !₂[(1 : ℝ), 0] ∈ concaveSuperdiff (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (finsetMinEnvelope (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
        fun k (z : EuclideanSpace ℝ (Fin 2)) ↦ z k) !₂[(1 : ℝ), 1] :=
  mem_concaveSuperdiff_finsetMinEnvelope_of_mem_activeMinSet
    activeMinSet_fin_two_coord_diag.1 (basis_zero_mem_coord_superdiff !₂[(1 : ℝ), 1])

/-- Positive witness: `!₂[0, 1]` lies in `concaveSuperdiff` of `x ↦ min (x 0) (x 1)`
at `!₂[1, 1]`. -/
theorem basis_one_mem_concaveSuperdiff_fin_two_coord :
    !₂[(0 : ℝ), 1] ∈ concaveSuperdiff (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (finsetMinEnvelope (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
        fun k (z : EuclideanSpace ℝ (Fin 2)) ↦ z k) !₂[(1 : ℝ), 1] :=
  mem_concaveSuperdiff_finsetMinEnvelope_of_mem_activeMinSet
    activeMinSet_fin_two_coord_diag.2 (basis_one_mem_coord_superdiff !₂[(1 : ℝ), 1])

/-- Positive witness: the midpoint `!₂[2⁻¹, 2⁻¹]` lies in `concaveSuperdiff` of
`x ↦ min (x 0) (x 1)` at `!₂[1, 1]`. -/
theorem midpoint_mem_concaveSuperdiff_fin_two_coord :
    !₂[(2 : ℝ)⁻¹, 2⁻¹] ∈ concaveSuperdiff (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (finsetMinEnvelope (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
        fun k (z : EuclideanSpace ℝ (Fin 2)) ↦ z k) !₂[(1 : ℝ), 1] := by
  have hmid :
      !₂[(2 : ℝ)⁻¹, 2⁻¹] = (2 : ℝ)⁻¹ • !₂[(1 : ℝ), 0] + (2 : ℝ)⁻¹ • !₂[(0 : ℝ), 1] := by
    ext i; fin_cases i <;> norm_num
  rw [hmid]
  exact (convex_concaveSuperdiff (innerₗ (EuclideanSpace ℝ (Fin 2))) _ _)
    basis_zero_mem_concaveSuperdiff_fin_two_coord basis_one_mem_concaveSuperdiff_fin_two_coord
    (by norm_num) (by norm_num) (by norm_num)

/-- Negative witness: `!₂[-1, 0]` is not in `concaveSuperdiff` of `x ↦ min (x 0) (x 1)`
at `!₂[1, 1]`. -/
theorem neg_basis_zero_not_mem_concaveSuperdiff_fin_two_coord :
    !₂[(-1 : ℝ), 0] ∉ concaveSuperdiff (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (finsetMinEnvelope (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
        fun k (z : EuclideanSpace ℝ (Fin 2)) ↦ z k) !₂[(1 : ℝ), 1] := by
  intro h
  have htest := le_add_of_mem_concaveSuperdiff h !₂[(2 : ℝ), 2]
  rw [finsetMinEnvelope_fin_two_coord_eq_min, finsetMinEnvelope_fin_two_coord_eq_min,
    innerₗ_apply_apply, inner_fin_two] at htest
  norm_num at htest

/-- Negative witness: `!₂[2, 0]` is not in `concaveSuperdiff` of `x ↦ min (x 0) (x 1)`
at `!₂[1, 1]`. -/
theorem two_basis_zero_not_mem_concaveSuperdiff_fin_two_coord :
    !₂[(2 : ℝ), 0] ∉ concaveSuperdiff (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (finsetMinEnvelope (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
        fun k (z : EuclideanSpace ℝ (Fin 2)) ↦ z k) !₂[(1 : ℝ), 1] := by
  intro h
  have htest := le_add_of_mem_concaveSuperdiff h !₂[(0 : ℝ), 0]
  rw [finsetMinEnvelope_fin_two_coord_eq_min, finsetMinEnvelope_fin_two_coord_eq_min,
    innerₗ_apply_apply, inner_fin_two] at htest
  norm_num at htest

/-- Sign-sharpness positive witness for log-sum-exp composition on `EuclideanSpace ℝ (Fin 2)`:
for `S = {0} ⊆ Fin 2`, `T _ x = x 0`, `γ = 1`, `c = 0`, `-!₂[1, 0]` belongs to the
subdifferential of `z ↦ 1 * S.logSumExp (fun _ ↦ (-z 0 + 0) / 1)` at every `x`. -/
theorem neg_basis_zero_mem_subdifferential_logSumExp_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    -!₂[(1 : ℝ), 0] ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦
        ((1 * ({(0 : Fin 2)} : Finset (Fin 2)).logSumExp (fun _ ↦ (-z 0 + 0) / 1) : ℝ) :
          EReal)) x := by
  have hres := neg_sum_softmax_smul_mem_subdifferential_logSumExp_inner
    (S := ({(0 : Fin 2)} : Finset (Fin 2))) (Finset.singleton_nonempty 0)
    (γ := 1) zero_lt_one (fun _ ↦ (0 : ℝ))
    (T := fun _ (z : EuclideanSpace ℝ (Fin 2)) ↦ z 0)
    (g := fun _ ↦ !₂[(1 : ℝ), 0]) (x := x)
    (fun _ _ ↦ basis_zero_mem_coord_superdiff x)
  simpa only [Finset.sum_singleton, Finset.softmax_singleton_self, one_smul] using hres

/-- Sign-sharpness negative witness for log-sum-exp composition on `EuclideanSpace ℝ (Fin 2)`:
with the opposite (positive) sign, `!₂[1, 0]` does not belong to the subdifferential of
`z ↦ 1 * ({(0 : Fin 2)} : Finset (Fin 2)).logSumExp (fun _ ↦ (-z 0 + 0) / 1)` at `x`. -/
theorem pos_basis_zero_not_mem_subdifferential_logSumExp_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    !₂[(1 : ℝ), 0] ∉ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦
        ((1 * ({(0 : Fin 2)} : Finset (Fin 2)).logSumExp (fun _ ↦ (-z 0 + 0) / 1) : ℝ) :
          EReal)) x := by
  intro h
  have htest := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin 2))) _).mp h
    (x + !₂[(1 : ℝ), 0])
  simp only [Finset.logSumExp_singleton, add_zero, div_one, one_mul, add_sub_cancel_left,
    innerₗ_apply_apply] at htest
  rw [inner_fin_two] at htest
  simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at htest
  linarith

end Witnesses

end PaperLib.Convex
