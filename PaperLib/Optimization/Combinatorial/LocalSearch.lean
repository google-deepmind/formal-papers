/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Approximate Local Search for Non-Monotone Submodular Maximization

This module develops the Feige–Mirrokni–Vondrák approximate local search method for unconstrained
maximization of nonnegative (not necessarily monotone) submodular set functions on finite ground
sets (Feige, Mirrokni, and Vondrák, 2011):

* **Complement symmetry and `(1 + α)`-approximate local maxima**: complement symmetry
  `Optimization.IsSymmetricOn` on a finite ground set `U : Finset E`, `(1 + α)`-approximate local
  optimality `Optimization.IsApproxLocalMax` under single-element additions from `U \ S` and
  single-element deletions from `S`, slack monotonicity, and complement invariance under symmetry.
* **Multi-element marginal bounds and uncrossing inequalities**: submodular upper bounds on
  multi-element additions (`Optimization.submodular_union_sub_le_sum_insert`) and multi-element
  deletions (`Optimization.submodular_sdiff_sub_le_sum_erase`,
  `Optimization.submodular_inter_sub_le_sum_erase`), together with general and symmetric uncrossing
  inequalities on subsets of `U`.
* **Approximation guarantees of `(1 + ε / d²)`-approximate local maxima**: for submodular
  `f : Finset E → ℝ` nonnegative on subsets of `U` (`d = U.card ≥ 1`) and `ε ≥ 0`, every
  `Optimization.IsApproxLocalMax f U (ε / d ^ 2) S` satisfies
  `(1 / 3 - ε / d) * f C ≤ max (f S) (f (U \ S))` (`Optimization.IsApproxLocalMax.approx_bound`,
  `Optimization.IsApproxLocalMax.approx_bound_sup'`), strengthening under
  `Optimization.IsSymmetricOn f U` to `(1 / 2 - ε / d) * f C ≤ f S`
  (`Optimization.IsApproxLocalMax.symm_approx_bound`,
  `Optimization.IsApproxLocalMax.symm_approx_bound_sup'`).
* **Strict-improvement local search trajectory and logarithmic step budget**: best-singleton
  initialization `Optimization.localSearchInit`, strict-improvement transition
  `Optimization.localSearchStep`, trajectory `Optimization.localSearchSeq`, step budget
  `Optimization.localSearchBudget`, and bounded-budget output `Optimization.localSearchRun`,
  establishing fixed-point equivalence, convergence within `localSearchBudget U.card ε` steps, and
  explicit `O(d² ε⁻¹ log d)` complexity bounds (`Optimization.localSearchBudget_le_one_add`,
  `Optimization.localSearchBudget_le`).
* **Benchmarks and sharpness witnesses on `Fin 2`**: symmetric non-monotone cut optimality,
  necessity of evaluating `U \ S` in the asymmetric case, and a non-strict `≥` local-search
  2-cycle (`Optimization.exists_nonstrict_localSearch_cycle`).

## Main declarations

* `Optimization.IsSymmetricOn`, `Optimization.isSymmetricOn_iff`,
  `Optimization.IsSymmetricOn.empty_eq_univ`: complement symmetry on `U`.
* `Optimization.IsApproxLocalMax`, `Optimization.isApproxLocalMax_iff`,
  `Optimization.IsApproxLocalMax.subset`, `Optimization.IsApproxLocalMax.insert_le`,
  `Optimization.IsApproxLocalMax.erase_le`: `(1 + α)`-approximate local maxima.
* `Optimization.submodular_union_sub_le_sum_insert`,
  `Optimization.submodular_sdiff_sub_le_sum_erase`,
  `Optimization.IsApproxLocalMax.approx_bound`, `Optimization.IsApproxLocalMax.approx_bound_sup'`,
  `Optimization.IsApproxLocalMax.symm_approx_bound`,
  `Optimization.IsApproxLocalMax.symm_approx_bound_sup'`: multi-element marginal bounds and
  Feige–Mirrokni–Vondrák approximation guarantees.
* `Optimization.localSearchInit`, `Optimization.localSearchStep`, `Optimization.localSearchSeq`,
  `Optimization.localSearchBudget`, `Optimization.localSearchRun`,
  `Optimization.localSearchStep_eq_self_iff`, `Optimization.isApproxLocalMax_localSearchRun`,
  `Optimization.localSearchRun_subset`, `Optimization.localSearchRun_approx_bound`,
  `Optimization.localSearchRun_approx_bound_sup'`,
  `Optimization.localSearchRun_symm_approx_bound`,
  `Optimization.localSearchRun_symm_approx_bound_sup'`, `Optimization.localSearchBudget_le`:
  strict-improvement local search trajectory, convergence, and step-budget bound.
* `Optimization.exists_symmetric_nonmonotone_localSearchRun_optimal`,
  `Optimization.exists_asymmetric_localMax_lt_one_third_opt`,
  `Optimization.exists_nonstrict_localSearch_cycle`: `Fin 2` non-vacuity and sharpness witnesses.

## References

* Zheyuan Lai, Michael C. H. Choi, *Information-theoretic coordinate subset and partition
  selection of multivariate Markov chains via submodular optimization*, arXiv:2503.23340 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### 1. Complement symmetry and `(1 + α)`-approximate local maxima -/

section SymmetryAndApproxLocalMax
variable {E : Type*} [DecidableEq E]

/-- A real-valued set function `f : Finset E → ℝ` is *symmetric* on a finite ground set `U` if
complementing inside `U` preserves function values (`f (U \ S) = f S` for every `S ⊆ U`). -/
@[expose]
def IsSymmetricOn (f : Finset E → ℝ) (U : Finset E) : Prop :=
  ∀ ⦃S : Finset E⦄, S ⊆ U → f (U \ S) = f S

/-- Definitional equality for `Optimization.IsSymmetricOn`. -/
theorem isSymmetricOn_def (f : Finset E → ℝ) (U : Finset E) :
    IsSymmetricOn f U = ∀ ⦃S : Finset E⦄, S ⊆ U → f (U \ S) = f S := rfl

/-- Characterization of complement symmetry of `f` on `U`. -/
theorem isSymmetricOn_iff {f : Finset E → ℝ} {U : Finset E} :
    IsSymmetricOn f U ↔ ∀ ⦃S : Finset E⦄, S ⊆ U → f (U \ S) = f S := Iff.rfl

namespace IsSymmetricOn

/-- Evaluate complement symmetry `f (U \ S) = f S` at a subset `S ⊆ U`. -/
protected theorem apply {f : Finset E → ℝ} {U S : Finset E} (hsym : IsSymmetricOn f U)
    (hS : S ⊆ U) : f (U \ S) = f S := hsym hS

/-- Any set function symmetric on `U` assigns the same value to `U` and `∅`. -/
theorem empty_eq_univ {f : Finset E → ℝ} {U : Finset E} (hsym : IsSymmetricOn f U) :
    f U = f ∅ := by
  simpa using hsym (Finset.empty_subset U)

/-- Under symmetry on `U`, `max (f S) (f (U \ S))` simplifies to `f S` for every `S ⊆ U`. -/
theorem max_self_sdiff {f : Finset E → ℝ} {U S : Finset E} (hsym : IsSymmetricOn f U)
    (hS : S ⊆ U) : max (f S) (f (U \ S)) = f S := by
  rw [hsym hS, max_self]

/-- Pointwise sums of set functions symmetric on `U` remain symmetric on `U`. -/
theorem add {f g : Finset E → ℝ} {U : Finset E} (hf : IsSymmetricOn f U)
    (hg : IsSymmetricOn g U) : IsSymmetricOn (fun S ↦ f S + g S) U :=
  fun _ hS ↦ by dsimp only; rw [hf hS, hg hS]

/-- Scalar multiples of a set function symmetric on `U` remain symmetric on `U`. -/
theorem smul {f : Finset E → ℝ} {U : Finset E} (c : ℝ) (hf : IsSymmetricOn f U) :
    IsSymmetricOn (fun S ↦ c * f S) U :=
  fun _ hS ↦ by dsimp only; rw [hf hS]

end IsSymmetricOn

/-- Every constant set function is symmetric on any finite ground set `U`. -/
theorem isSymmetricOn_const (c : ℝ) (U : Finset E) : IsSymmetricOn (fun _ ↦ c) U :=
  fun _ _ ↦ rfl

/-- A subset `S` is a `(1 + α)`-*approximate local maximum* of `f : Finset E → ℝ` on `U` if `S ⊆ U`
and neither inserting a single element of `U \ S` nor erasing a single element of `S` strictly
exceeds `(1 + α) * f S`. -/
@[expose]
def IsApproxLocalMax (f : Finset E → ℝ) (U : Finset E) (α : ℝ) (S : Finset E) : Prop :=
  S ⊆ U ∧ (∀ a ∈ U \ S, f (insert a S) ≤ (1 + α) * f S) ∧
    (∀ a ∈ S, f (S.erase a) ≤ (1 + α) * f S)

/-- Definitional equality for `Optimization.IsApproxLocalMax`. -/
theorem isApproxLocalMax_def (f : Finset E → ℝ) (U : Finset E) (α : ℝ) (S : Finset E) :
    IsApproxLocalMax f U α S =
      (S ⊆ U ∧ (∀ a ∈ U \ S, f (insert a S) ≤ (1 + α) * f S) ∧
        (∀ a ∈ S, f (S.erase a) ≤ (1 + α) * f S)) := rfl

/-- Unfolded characterization of `Optimization.IsApproxLocalMax`. -/
theorem isApproxLocalMax_iff {f : Finset E → ℝ} {U : Finset E} {α : ℝ}
    {S : Finset E} :
    IsApproxLocalMax f U α S ↔
      S ⊆ U ∧ (∀ a ∈ U \ S, f (insert a S) ≤ (1 + α) * f S) ∧
        (∀ a ∈ S, f (S.erase a) ≤ (1 + α) * f S) := Iff.rfl

namespace IsApproxLocalMax

/-- Every `(1 + α)`-approximate local maximum on `U` is a subset of `U`. -/
theorem subset {f : Finset E → ℝ} {U : Finset E} {α : ℝ} {S : Finset E}
    (h : IsApproxLocalMax f U α S) : S ⊆ U := h.1

/-- Single-element addition bound for an approximate local maximum: for every `a ∈ U \ S`,
`f (insert a S) ≤ (1 + α) * f S`. -/
theorem insert_le {f : Finset E → ℝ} {U : Finset E} {α : ℝ} {S : Finset E}
    (h : IsApproxLocalMax f U α S) {a : E} (ha : a ∈ U \ S) :
    f (insert a S) ≤ (1 + α) * f S := h.2.1 a ha

/-- Single-element deletion bound for an approximate local maximum: for every `a ∈ S`,
`f (S.erase a) ≤ (1 + α) * f S`. -/
theorem erase_le {f : Finset E → ℝ} {U : Finset E} {α : ℝ} {S : Finset E}
    (h : IsApproxLocalMax f U α S) {a : E} (ha : a ∈ S) :
    f (S.erase a) ≤ (1 + α) * f S := h.2.2 a ha

/-- Marginal form of single-element addition optimality: `f (insert a S) - f S ≤ α * f S` for
every `a ∈ U \ S`. -/
theorem insert_sub_le {f : Finset E → ℝ} {U : Finset E} {α : ℝ} {S : Finset E}
    (h : IsApproxLocalMax f U α S) {a : E} (ha : a ∈ U \ S) :
    f (insert a S) - f S ≤ α * f S := by
  linarith [h.insert_le ha]

/-- Marginal form of single-element deletion optimality: `f (S.erase a) - f S ≤ α * f S` for
every `a ∈ S`. -/
theorem erase_sub_le {f : Finset E → ℝ} {U : Finset E} {α : ℝ} {S : Finset E}
    (h : IsApproxLocalMax f U α S) {a : E} (ha : a ∈ S) :
    f (S.erase a) - f S ≤ α * f S := by
  linarith [h.erase_le ha]

/-- When `0 ≤ f S`, increasing the multiplicative slack from `α` to `β ≥ α` preserves
`Optimization.IsApproxLocalMax`. -/
theorem mono {f : Finset E → ℝ} {U : Finset E} {α β : ℝ} {S : Finset E}
    (h : IsApproxLocalMax f U α S) (hαβ : α ≤ β) (hfS : 0 ≤ f S) :
    IsApproxLocalMax f U β S := by
  refine ⟨h.subset, fun a ha ↦ (h.insert_le ha).trans ?_, fun a ha ↦ (h.erase_le ha).trans ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith) hfS

/-- If `f` is symmetric on `U`, complementing an approximate local maximum `S` inside `U` yields
an approximate local maximum `U \ S` with the same parameter `α`. -/
theorem sdiff_of_isSymmetricOn {f : Finset E → ℝ} {U : Finset E} {α : ℝ} {S : Finset E}
    (h : IsApproxLocalMax f U α S) (hsym : IsSymmetricOn f U) :
    IsApproxLocalMax f U α (U \ S) := by
  refine ⟨Finset.sdiff_subset, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have haS : a ∈ S := by
      have haU : a ∈ U := (Finset.mem_sdiff.mp ha).1
      have haUS : a ∉ U \ S := (Finset.mem_sdiff.mp ha).2
      by_contra hnot
      exact haUS (Finset.mem_sdiff.mpr ⟨haU, hnot⟩)
    have hins : insert a (U \ S) = U \ S.erase a := by
      ext x
      have hSU := h.subset
      by_cases hxa : x = a
      · subst hxa; simp [hSU haS]
      · simp [hxa]
    rw [hins, hsym ((Finset.erase_subset a S).trans h.subset), hsym h.subset]
    exact h.erase_le haS
  · have herase : (U \ S).erase a = U \ insert a S := by
      ext x; simp [and_left_comm]
    have hins_sub : insert a S ⊆ U :=
      Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha).1, h.subset⟩
    rw [herase, hsym hins_sub, hsym h.subset]
    exact h.insert_le ha

end IsApproxLocalMax
end SymmetryAndApproxLocalMax

/-! ### 2. Multi-element submodular bounds and Feige–Mirrokni–Vondrák approximation -/

section SubmodularMultiElementBounds
variable {E K : Type*} [DecidableEq E] [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]

/-- **Submodular multi-element addition bound**: for any submodular `f : Finset E → K` and finite
sets `S, C`, the gain `f (S ∪ C) - f S` is bounded above by the sum of single-element marginal
additions over `a ∈ C \ S`. -/
theorem submodular_union_sub_le_sum_insert {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (S C : Finset E) :
    f (S ∪ C) - f S ≤ ∑ a ∈ C \ S, (f (insert a S) - f S) := by
  have h :=
    submodular_le_sum_singleton (contractSetFn_empty_right f S) (hf.contractSetFn S) (C \ S)
  have hunion : (C \ S) ∪ S = S ∪ C := by rw [Finset.sdiff_union_self_eq_union, Finset.union_comm]
  rw [contractSetFn_def, hunion] at h
  refine h.trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [contractSetFn_def, Finset.singleton_union]

/-- **Submodular multi-element deletion bound**: for any submodular `f : Finset E → K` and subset
`D ⊆ S`, the change `f (S \ D) - f S` is bounded above by the sum of single-element deletion
changes `f (S.erase a) - f S` over `a ∈ D`. -/
theorem submodular_sdiff_sub_le_sum_erase {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {S D : Finset E} (hD : D ⊆ S) :
    f (S \ D) - f S ≤ ∑ a ∈ D, (f (S.erase a) - f S) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D' haD' ih =>
    rcases Finset.insert_subset_iff.mp hD with ⟨haS, hD'S⟩
    have hunion : (S \ D') ∪ S.erase a = S := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_sdiff.mp hx).1
        · exact Finset.mem_of_mem_erase hx
      · intro hxS
        by_cases hxa : x = a
        · subst hxa; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, haD'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxa, hxS⟩)
    have hinter : (S \ D') ∩ S.erase a = S \ insert a D' := by
      ext x; simp [and_assoc, and_left_comm, and_comm]
    have hsub := hf.apply (S \ D') (S.erase a)
    change f ((S \ D') ∪ S.erase a) + f ((S \ D') ∩ S.erase a) ≤ f (S \ D') + f (S.erase a) at hsub
    rw [hunion, hinter] at hsub
    have hstep : f (S \ insert a D') - f S ≤ (f (S.erase a) - f S) + (f (S \ D') - f S) := by
      calc
        f (S \ insert a D') - f S = (f S + f (S \ insert a D')) - (f S + f S) := by abel
        _ ≤ (f (S \ D') + f (S.erase a)) - (f S + f S) := sub_le_sub_right hsub _
        _ = (f (S.erase a) - f S) + (f (S \ D') - f S) := by abel
    rw [Finset.sum_insert haD']
    exact hstep.trans (add_le_add le_rfl (ih hD'S))

/-- Specializing `submodular_sdiff_sub_le_sum_erase` to `D = S \ C` bounds `f (S ∩ C) - f S` by
the sum of single-element deletions over `a ∈ S \ C`. -/
theorem submodular_inter_sub_le_sum_erase {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (S C : Finset E) :
    f (S ∩ C) - f S ≤ ∑ a ∈ S \ C, (f (S.erase a) - f S) := by
  simpa only [Finset.sdiff_sdiff_self_left] using
    submodular_sdiff_sub_le_sum_erase hf (Finset.sdiff_subset (s := S) (t := C))

/-- **Uncrossing inequality for general nonnegative submodular maximization**: if `f` is submodular
and nonnegative on all subsets of `U`, then for any `S ⊆ U` and `C ⊆ U`,
`f C ≤ f (S ∪ C) + f (S ∩ C) + f (U \ S)`. -/
theorem submodular_le_union_add_inter_add_sdiff {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {U S C : Finset E} (hnonneg : ∀ A ⊆ U, 0 ≤ f A) (hS : S ⊆ U) (hC : C ⊆ U) :
    f C ≤ f (S ∪ C) + f (S ∩ C) + f (U \ S) := by
  have h1 := hf.apply (S ∪ C) (U \ S)
  change f ((S ∪ C) ∪ (U \ S)) + f ((S ∪ C) ∩ (U \ S)) ≤ f (S ∪ C) + f (U \ S) at h1
  have hu1 : (S ∪ C) ∪ (U \ S) = U := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hxS | hxC
        · exact hS hxS
        · exact hC hxC
      · exact (Finset.mem_sdiff.mp hx).1
    · intro hxU
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxS)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxU, hxS⟩)
  have hi1 : (S ∪ C) ∩ (U \ S) = C \ S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun ⟨hSC, _, hxS⟩ ↦ ⟨hSC.resolve_left hxS, hxS⟩,
      fun ⟨hxC, hxS⟩ ↦ ⟨Or.inr hxC, hC hxC, hxS⟩⟩
  rw [hu1, hi1] at h1
  have h2 := hf.apply (C \ S) (S ∩ C)
  change f ((C \ S) ∪ (S ∩ C)) + f ((C \ S) ∩ (S ∩ C)) ≤ f (C \ S) + f (S ∩ C) at h2
  have hu2 : (C \ S) ∪ (S ∩ C) = C := by
    ext x; by_cases hxS : x ∈ S <;> simp [hxS]
  have hi2 : (C \ S) ∩ (S ∩ C) = ∅ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hxnotS⟩, hxS, _⟩; exact hxnotS hxS
  rw [hu2, hi2] at h2
  have hU0 : 0 ≤ f U := hnonneg U Finset.Subset.rfl
  have h0 : 0 ≤ f ∅ := hnonneg ∅ (Finset.empty_subset U)
  have hsum := add_le_add h1 h2
  have hcancel : f C + f U + f ∅ ≤ f (S ∪ C) + f (S ∩ C) + f (U \ S) := by
    calc
      f C + f U + f ∅ = ((f U + f (C \ S)) + (f C + f ∅)) - f (C \ S) := by abel
      _ ≤ ((f (S ∪ C) + f (U \ S)) + (f (C \ S) + f (S ∩ C))) - f (C \ S) :=
        sub_le_sub_right hsum _
      _ = f (S ∪ C) + f (S ∩ C) + f (U \ S) := by abel
  calc
    f C = f C + 0 + 0 := by abel
    _ ≤ f C + f U + f ∅ := add_le_add (add_le_add le_rfl hU0) h0
    _ ≤ f (S ∪ C) + f (S ∩ C) + f (U \ S) := hcancel

/-- **Symmetric uncrossing inequality**: if `f` is submodular and `0 ≤ f U`, then for any `S ⊆ U`
and `C ⊆ U`, `f C ≤ f (S ∪ C) + f ((U \ S) ∪ C)`. -/
theorem submodular_le_union_add_sdiff_union {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {U S C : Finset E} (hU0 : 0 ≤ f U) (hS : S ⊆ U) (hC : C ⊆ U) :
    f C ≤ f (S ∪ C) + f ((U \ S) ∪ C) := by
  have h := hf.apply (S ∪ C) ((U \ S) ∪ C)
  change f ((S ∪ C) ∪ ((U \ S) ∪ C)) + f ((S ∪ C) ∩ ((U \ S) ∪ C)) ≤
    f (S ∪ C) + f ((U \ S) ∪ C) at h
  have hu : (S ∪ C) ∪ ((U \ S) ∪ C) = U := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hxS | hxC
        · exact hS hxS
        · exact hC hxC
      · rcases Finset.mem_union.mp hx with hxUS | hxC
        · exact (Finset.mem_sdiff.mp hxUS).1
        · exact hC hxC
    · intro hxU
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxS)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxU, hxS⟩))
  have hi : (S ∪ C) ∩ ((U \ S) ∪ C) = C := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hxC ↦ ⟨Or.inr hxC, Or.inr hxC⟩⟩
    rcases h1 with hxS | hxC
    · exact h2.resolve_left fun ⟨_, hxnotS⟩ ↦ hxnotS hxS
    · exact hxC
  rw [hu, hi] at h
  calc
    f C = 0 + f C := (zero_add (f C)).symm
    _ ≤ f U + f C := add_le_add_left hU0 _
    _ ≤ f (S ∪ C) + f ((U \ S) ∪ C) := h

end SubmodularMultiElementBounds

section FMVApproxBounds
variable {E : Type*} [DecidableEq E]

namespace IsApproxLocalMax

/-- If `S` is a `(1 + α)`-approximate local maximum of a submodular function `f` on `U`, then for
every `C ⊆ U`, `f (S ∪ C) ≤ (1 + (C \ S).card * α) * f S`. -/
theorem union_le {f : Finset E → ℝ} {U S C : Finset E} {α : ℝ}
    (hS : IsApproxLocalMax f U α S) (hf : TauCeti.IsSubmodular f) (hC : C ⊆ U) :
    f (S ∪ C) ≤ (1 + ((C \ S).card : ℝ) * α) * f S := by
  have hsub := submodular_union_sub_le_sum_insert hf S C
  have hsum : ∑ a ∈ C \ S, (f (insert a S) - f S) ≤ ((C \ S).card : ℝ) * (α * f S) := by
    calc
      ∑ a ∈ C \ S, (f (insert a S) - f S) ≤ ∑ _a ∈ C \ S, (α * f S) :=
        Finset.sum_le_sum fun a ha ↦
          hS.insert_sub_le (Finset.sdiff_subset_sdiff hC Finset.Subset.rfl ha)
      _ = ((C \ S).card : ℝ) * (α * f S) := by simp
  linarith

/-- If `S` is a `(1 + α)`-approximate local maximum of a submodular function `f` on `U`, then for
every `D ⊆ S`, `f (S \ D) ≤ (1 + D.card * α) * f S`. -/
theorem sdiff_le {f : Finset E → ℝ} {U S D : Finset E} {α : ℝ}
    (hS : IsApproxLocalMax f U α S) (hf : TauCeti.IsSubmodular f) (hD : D ⊆ S) :
    f (S \ D) ≤ (1 + (D.card : ℝ) * α) * f S := by
  have hsub := submodular_sdiff_sub_le_sum_erase hf hD
  have hsum : ∑ a ∈ D, (f (S.erase a) - f S) ≤ (D.card : ℝ) * (α * f S) := by
    calc
      ∑ a ∈ D, (f (S.erase a) - f S) ≤ ∑ _a ∈ D, (α * f S) :=
        Finset.sum_le_sum fun a ha ↦ hS.erase_sub_le (hD ha)
      _ = (D.card : ℝ) * (α * f S) := by simp
  linarith

/-- If `S` is a `(1 + α)`-approximate local maximum of a submodular function `f` on `U`, then for
every finite set `C`, `f (S ∩ C) ≤ (1 + (S \ C).card * α) * f S`. -/
theorem inter_le {f : Finset E → ℝ} {U S : Finset E} {α : ℝ}
    (hS : IsApproxLocalMax f U α S) (hf : TauCeti.IsSubmodular f) (C : Finset E) :
    f (S ∩ C) ≤ (1 + ((S \ C).card : ℝ) * α) * f S := by
  simpa only [Finset.sdiff_sdiff_self_left] using
    hS.sdiff_le hf (Finset.sdiff_subset (s := S) (t := C))

/-- **Union-plus-intersection bound for approximate local maxima**: if `f` is submodular, `S` is a
`(1 + α)`-approximate local maximum on `U` with `0 ≤ α` and `0 ≤ f S`, and `C ⊆ U`, then
`f (S ∪ C) + f (S ∩ C) ≤ (2 + U.card * α) * f S`. -/
theorem union_add_inter_le {f : Finset E → ℝ} {U S C : Finset E} {α : ℝ}
    (hS : IsApproxLocalMax f U α S) (hf : TauCeti.IsSubmodular f) (hα : 0 ≤ α)
    (hfS : 0 ≤ f S) (hC : C ⊆ U) :
    f (S ∪ C) + f (S ∩ C) ≤ (2 + (U.card : ℝ) * α) * f S := by
  have hu := hS.union_le hf hC
  have hi := hS.inter_le hf C
  have hdisj : Disjoint (C \ S) (S \ C) := by
    rw [Finset.disjoint_left]
    intro x hxCS hxSC
    exact (Finset.mem_sdiff.mp hxCS).2 (Finset.mem_sdiff.mp hxSC).1
  have hsubU : (C \ S) ∪ (S \ C) ⊆ U :=
    Finset.union_subset (Finset.sdiff_subset.trans hC) (Finset.sdiff_subset.trans hS.subset)
  have hcard_nat : (C \ S).card + (S \ C).card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsubU
  have hcard : ((C \ S).card : ℝ) + ((S \ C).card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast hcard_nat
  have hmul : (((C \ S).card : ℝ) + ((S \ C).card : ℝ)) * (α * f S) ≤
      (U.card : ℝ) * (α * f S) :=
    mul_le_mul_of_nonneg_right hcard (mul_nonneg hα hfS)
  linarith

private lemma card_mul_div_sq_eq {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    (d : ℝ) * (ε / (d : ℝ) ^ 2) = ε / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
  calc
    (d : ℝ) * (ε / (d : ℝ) ^ 2) = ((d : ℝ) * ε) / ((d : ℝ) * (d : ℝ)) := by
      rw [sq, mul_div_assoc]
    _ = ε / (d : ℝ) := mul_div_mul_left ε (d : ℝ) hd0

/-- **Feige–Mirrokni–Vondrák additive complement bound**: for a submodular function `f` nonnegative
on subsets of `U` (`1 ≤ U.card`), `0 ≤ ε`, and a `(1 + ε / U.card ^ 2)`-approximate local maximum
`S`, every `C ⊆ U` satisfies `f C ≤ (2 + ε / U.card) * f S + f (U \ S)`. -/
theorem le_two_add_mul_add_sdiff {f : Finset E → ℝ} {U S C : Finset E} {ε : ℝ}
    (hS : IsApproxLocalMax f U (ε / (U.card : ℝ) ^ 2) S)
    (hf : TauCeti.IsSubmodular f) (hnonneg : ∀ A ⊆ U, 0 ≤ f A)
    (hd : 1 ≤ U.card) (hε : 0 ≤ ε) (hC : C ⊆ U) :
    f C ≤ (2 + ε / (U.card : ℝ)) * f S + f (U \ S) := by
  have huncross := submodular_le_union_add_inter_add_sdiff hf hnonneg hS.subset hC
  have hα : 0 ≤ ε / (U.card : ℝ) ^ 2 := div_nonneg hε (sq_nonneg _)
  have hui := hS.union_add_inter_le hf hα (hnonneg S hS.subset) hC
  rw [card_mul_div_sq_eq hd ε] at hui
  linarith

/-- Multiplicative upper bound form of `le_two_add_mul_add_sdiff`: for every `C ⊆ U`,
`f C ≤ (3 + ε / U.card) * max (f S) (f (U \ S))`. -/
theorem le_three_add_mul_max {f : Finset E → ℝ} {U S C : Finset E} {ε : ℝ}
    (hS : IsApproxLocalMax f U (ε / (U.card : ℝ) ^ 2) S)
    (hf : TauCeti.IsSubmodular f) (hnonneg : ∀ A ⊆ U, 0 ≤ f A)
    (hd : 1 ≤ U.card) (hε : 0 ≤ ε) (hC : C ⊆ U) :
    f C ≤ (3 + ε / (U.card : ℝ)) * max (f S) (f (U \ S)) := by
  have h1 := hS.le_two_add_mul_add_sdiff hf hnonneg hd hε hC
  have hδ : 0 ≤ ε / (U.card : ℝ) := div_nonneg hε (Nat.cast_nonneg _)
  have hm1 : f S ≤ max (f S) (f (U \ S)) := le_max_left _ _
  have hm2 : f (U \ S) ≤ max (f S) (f (U \ S)) := le_max_right _ _
  have hmul : (2 + ε / (U.card : ℝ)) * f S ≤
      (2 + ε / (U.card : ℝ)) * max (f S) (f (U \ S)) :=
    mul_le_mul_of_nonneg_left hm1 (by linarith)
  linarith

/-- **Feige–Mirrokni–Vondrák `(1 / 3 - ε / d)` approximation bound**: for any submodular function
`f` nonnegative on subsets of `U` (`1 ≤ U.card`), `0 ≤ ε`, and a `(1 + ε / U.card ^ 2)`-approximate
local maximum `S`, every `C ⊆ U` satisfies
`(1 / 3 - ε / U.card) * f C ≤ max (f S) (f (U \ S))`. -/
theorem approx_bound {f : Finset E → ℝ} {U S C : Finset E} {ε : ℝ}
    (hS : IsApproxLocalMax f U (ε / (U.card : ℝ) ^ 2) S)
    (hf : TauCeti.IsSubmodular f) (hnonneg : ∀ A ⊆ U, 0 ≤ f A)
    (hd : 1 ≤ U.card) (hε : 0 ≤ ε) (hC : C ⊆ U) :
    (1 / 3 - ε / (U.card : ℝ)) * f C ≤ max (f S) (f (U \ S)) := by
  let M := max (f S) (f (U \ S))
  let δ := ε / (U.card : ℝ)
  have hM : 0 ≤ M := (hnonneg S hS.subset).trans (le_max_left _ _)
  have hC0 : 0 ≤ f C := hnonneg C hC
  have hδ : 0 ≤ δ := div_nonneg hε (Nat.cast_nonneg _)
  rcases le_total (1 / 3 - δ) 0 with hle | hge
  · exact (mul_nonpos_of_nonpos_of_nonneg hle hC0).trans hM
  · have h3 := hS.le_three_add_mul_max hf hnonneg hd hε hC
    have hmul : (1 / 3 - δ) * f C ≤ (1 / 3 - δ) * ((3 + δ) * M) :=
      mul_le_mul_of_nonneg_left h3 hge
    have hquad : 0 ≤ (8 / 3 * δ + δ ^ 2) * M := by positivity
    linarith

/-- Powerset-supremum formulation of `approx_bound`:
`(1 / 3 - ε / U.card) * U.powerset.sup' U.powerset_nonempty f ≤ max (f S) (f (U \ S))`. -/
theorem approx_bound_sup' {f : Finset E → ℝ} {U S : Finset E} {ε : ℝ}
    (hS : IsApproxLocalMax f U (ε / (U.card : ℝ) ^ 2) S)
    (hf : TauCeti.IsSubmodular f) (hnonneg : ∀ A ⊆ U, 0 ≤ f A)
    (hd : 1 ≤ U.card) (hε : 0 ≤ ε) :
    (1 / 3 - ε / (U.card : ℝ)) * U.powerset.sup' U.powerset_nonempty f ≤
      max (f S) (f (U \ S)) := by
  obtain ⟨C, hCmem, hsup⟩ := Finset.exists_mem_eq_sup' U.powerset_nonempty f
  rw [hsup]
  exact hS.approx_bound hf hnonneg hd hε (Finset.mem_powerset.mp hCmem)

/-- **Symmetric multiplicative upper bound**: if `f` is submodular, symmetric on `U`, and
nonnegative on subsets of `U` (`1 ≤ U.card`), `0 ≤ ε`, and `S` is a
`(1 + ε / U.card ^ 2)`-approximate local maximum on `U`, then `f C ≤ (2 + ε / U.card) * f S` for
every `C ⊆ U`. -/
theorem symm_le_two_add_mul {f : Finset E → ℝ} {U S C : Finset E} {ε : ℝ}
    (hS : IsApproxLocalMax f U (ε / (U.card : ℝ) ^ 2) S)
    (hf : TauCeti.IsSubmodular f) (hsym : IsSymmetricOn f U)
    (hnonneg : ∀ A ⊆ U, 0 ≤ f A) (hd : 1 ≤ U.card) (hε : 0 ≤ ε) (hC : C ⊆ U) :
    f C ≤ (2 + ε / (U.card : ℝ)) * f S := by
  let α := ε / (U.card : ℝ) ^ 2
  have huncross := submodular_le_union_add_sdiff_union hf (hnonneg U Finset.Subset.rfl)
    hS.subset hC
  have hsub_compl : (U \ S) ∪ C ⊆ U := Finset.union_subset Finset.sdiff_subset hC
  have hcompl_eq : U \ ((U \ S) ∪ C) = S \ (S ∩ C) := by
    ext x
    have hSU := hS.subset
    constructor
    · intro hx
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_sdiff] at hx
      rcases hx with ⟨hxU, hnot⟩
      push Not at hnot
      refine Finset.mem_sdiff.mpr ⟨hnot.1 hxU, fun hxSC ↦ hnot.2 (Finset.mem_inter.mp hxSC).2⟩
    · intro hx
      rw [Finset.mem_sdiff, Finset.mem_inter] at hx
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨hSU hx.1, fun h ↦ h.elim (fun h1 ↦ h1.2 hx.1) (fun hxC ↦ hx.2 ⟨hx.1, hxC⟩)⟩
  have hsym_eq : f ((U \ S) ∪ C) = f (S \ (S ∩ C)) := by
    rw [← hsym hsub_compl, hcompl_eq]
  have hu := hS.union_le hf hC
  have hd_sdiff := hS.sdiff_le hf (Finset.inter_subset_left (s₁ := S) (s₂ := C))
  have hcard_eq : (C \ S).card + (S ∩ C).card = C.card := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
  have hcard_le : ((C \ S).card : ℝ) + ((S ∩ C).card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast hcard_eq.trans_le (Finset.card_le_card hC)
  have hα : 0 ≤ α := div_nonneg hε (sq_nonneg _)
  have hfS : 0 ≤ f S := hnonneg S hS.subset
  have hmul : (((C \ S).card : ℝ) + ((S ∩ C).card : ℝ)) * (α * f S) ≤
      (U.card : ℝ) * (α * f S) :=
    mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hα hfS)
  have hdiv := card_mul_div_sq_eq hd ε
  have hdiv_mul : (U.card : ℝ) * (α * f S) = (ε / (U.card : ℝ)) * f S := by
    calc
      (U.card : ℝ) * (α * f S) = ((U.card : ℝ) * α) * f S := (mul_assoc _ _ _).symm
      _ = (ε / (U.card : ℝ)) * f S := by rw [hdiv]
  linarith

/-- **Feige–Mirrokni–Vondrák `(1 / 2 - ε / d)` symmetric approximation bound**: for any submodular
function `f` symmetric on `U` and nonnegative on subsets of `U` (`1 ≤ U.card`), `0 ≤ ε`, and a
`(1 + ε / U.card ^ 2)`-approximate local maximum `S`, every `C ⊆ U` satisfies
`(1 / 2 - ε / U.card) * f C ≤ f S`. -/
theorem symm_approx_bound {f : Finset E → ℝ} {U S C : Finset E} {ε : ℝ}
    (hS : IsApproxLocalMax f U (ε / (U.card : ℝ) ^ 2) S)
    (hf : TauCeti.IsSubmodular f) (hsym : IsSymmetricOn f U)
    (hnonneg : ∀ A ⊆ U, 0 ≤ f A) (hd : 1 ≤ U.card) (hε : 0 ≤ ε) (hC : C ⊆ U) :
    (1 / 2 - ε / (U.card : ℝ)) * f C ≤ f S := by
  let δ := ε / (U.card : ℝ)
  have hfS : 0 ≤ f S := hnonneg S hS.subset
  have hC0 : 0 ≤ f C := hnonneg C hC
  have hδ : 0 ≤ δ := div_nonneg hε (Nat.cast_nonneg _)
  rcases le_total (1 / 2 - δ) 0 with hle | hge
  · exact (mul_nonpos_of_nonpos_of_nonneg hle hC0).trans hfS
  · have h2 := hS.symm_le_two_add_mul hf hsym hnonneg hd hε hC
    have hmul : (1 / 2 - δ) * f C ≤ (1 / 2 - δ) * ((2 + δ) * f S) :=
      mul_le_mul_of_nonneg_left h2 hge
    have hquad : 0 ≤ (3 / 2 * δ + δ ^ 2) * f S := by positivity
    linarith

/-- Powerset-supremum formulation of `symm_approx_bound`:
`(1 / 2 - ε / U.card) * U.powerset.sup' U.powerset_nonempty f ≤ f S`. -/
theorem symm_approx_bound_sup' {f : Finset E → ℝ} {U S : Finset E} {ε : ℝ}
    (hS : IsApproxLocalMax f U (ε / (U.card : ℝ) ^ 2) S)
    (hf : TauCeti.IsSubmodular f) (hsym : IsSymmetricOn f U)
    (hnonneg : ∀ A ⊆ U, 0 ≤ f A) (hd : 1 ≤ U.card) (hε : 0 ≤ ε) :
    (1 / 2 - ε / (U.card : ℝ)) * U.powerset.sup' U.powerset_nonempty f ≤ f S := by
  obtain ⟨C, hCmem, hsup⟩ := Finset.exists_mem_eq_sup' U.powerset_nonempty f
  rw [hsup]
  exact hS.symm_approx_bound hf hsym hnonneg hd hε (Finset.mem_powerset.mp hCmem)

end IsApproxLocalMax
end FMVApproxBounds

/-! ### 3. Strict-improvement local search trajectory and logarithmic step budget -/

section LocalSearchInit
variable {E : Type*}

/-- Best-singleton initialization `{e}` maximizing `f {e}` over `e ∈ U` for a nonempty finite
ground set `U`. -/
@[expose]
noncomputable def localSearchInit (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty) : Finset E :=
  {Classical.choose (Finset.exists_max_image U (fun e ↦ f {e}) hU)}

/-- Definitional formula for `Optimization.localSearchInit`. -/
theorem localSearchInit_def (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty) :
    localSearchInit f U hU =
      {Classical.choose (Finset.exists_max_image U (fun e ↦ f {e}) hU)} := rfl

/-- The initial singleton `localSearchInit f U hU` is contained in `U`. -/
theorem localSearchInit_subset (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty) :
    localSearchInit f U hU ⊆ U := by
  rw [localSearchInit_def, Finset.singleton_subset_iff]
  exact (Classical.choose_spec (Finset.exists_max_image U (fun e ↦ f {e}) hU)).1

/-- The initial set `localSearchInit f U hU` has cardinality `1`. -/
@[simp, grind =] theorem card_localSearchInit (f : Finset E → ℝ) (U : Finset E)
    (hU : U.Nonempty) : (localSearchInit f U hU).card = 1 :=
  Finset.card_singleton _

/-- The initial set `localSearchInit f U hU` is nonempty. -/
theorem localSearchInit_nonempty (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty) :
    (localSearchInit f U hU).Nonempty :=
  Finset.singleton_nonempty _

/-- Every singleton `{e}` with `e ∈ U` has objective value at most `f (localSearchInit f U hU)`. -/
theorem le_f_localSearchInit {f : Finset E → ℝ} {U : Finset E} (hU : U.Nonempty) {e : E}
    (he : e ∈ U) : f {e} ≤ f (localSearchInit f U hU) := by
  rw [localSearchInit_def]
  exact (Classical.choose_spec (Finset.exists_max_image U (fun x ↦ f {x}) hU)).2 e he

end LocalSearchInit

section LocalSearchTrajectory
variable {E : Type*} [DecidableEq E]

/-- **Singleton-or-empty upper bound**: for any submodular `f : Finset E → ℝ` nonnegative on
subsets of `U` (`U.Nonempty`), every `C ⊆ U` satisfies
`f C ≤ max (f ∅) (U.card * f (localSearchInit f U hU))`. -/
theorem submodular_le_max_empty_card_mul_localSearchInit {f : Finset E → ℝ} {U C : Finset E}
    (hU : U.Nonempty) (hf : TauCeti.IsSubmodular f) (hnonneg : ∀ A ⊆ U, 0 ≤ f A)
    (hC : C ⊆ U) :
    f C ≤ max (f ∅) ((U.card : ℝ) * f (localSearchInit f U hU)) := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    have hsub := submodular_union_sub_le_sum_insert hf ∅ C
    have hsub' : f C - f ∅ ≤ ∑ a ∈ C, (f {a} - f ∅) := by
      simpa only [Finset.empty_union, Finset.sdiff_empty, Finset.insert_eq,
        Finset.union_empty] using hsub
    have h0 : 0 ≤ f ∅ := hnonneg ∅ (Finset.empty_subset U)
    have hcard1 : (1 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hCne.card_pos
    have hsum_eq : ∑ a ∈ C, (f {a} - f ∅) = (∑ a ∈ C, f {a}) - (C.card : ℝ) * f ∅ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_le : ∑ a ∈ C, f {a} ≤ (C.card : ℝ) * f (localSearchInit f U hU) := by
      calc
        ∑ a ∈ C, f {a} ≤ ∑ _a ∈ C, f (localSearchInit f U hU) :=
          Finset.sum_le_sum fun a ha ↦ le_f_localSearchInit hU (hC ha)
        _ = (C.card : ℝ) * f (localSearchInit f U hU) := by simp
    have hdrop : (1 - (C.card : ℝ)) * f ∅ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) h0
    have hmul_eq : (1 - (C.card : ℝ)) * f ∅ = f ∅ - (C.card : ℝ) * f ∅ := by ring
    have hf0_nonneg : 0 ≤ f (localSearchInit f U hU) :=
      hnonneg _ (localSearchInit_subset f U hU)
    have hcard_le : (C.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hC
    have hcard_mul : (C.card : ℝ) * f (localSearchInit f U hU) ≤
        (U.card : ℝ) * f (localSearchInit f U hU) :=
      mul_le_mul_of_nonneg_right hcard_le hf0_nonneg
    linarith

/-- When `2 ≤ U.card`, submodularity and nonnegativity on two-element subsets force
`f ∅ ≤ U.card * f (localSearchInit f U hU)`. -/
theorem submodular_empty_le_card_mul_localSearchInit {f : Finset E → ℝ} {U : Finset E}
    (hU : U.Nonempty) (hcard2 : 2 ≤ U.card) (hf : TauCeti.IsSubmodular f)
    (hnonneg : ∀ A ⊆ U, 0 ≤ f A) :
    f ∅ ≤ (U.card : ℝ) * f (localSearchInit f U hU) := by
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
    Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard2)
  have hsub := hf.apply {e₁} {e₂}
  change f ({e₁} ∪ {e₂}) + f ({e₁} ∩ {e₂}) ≤ f {e₁} + f {e₂} at hsub
  have hinter : ({e₁} ∩ {e₂} : Finset E) = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hne)
  rw [hinter] at hsub
  have hunion_sub : ({e₁} ∪ {e₂} : Finset E) ⊆ U :=
    Finset.union_subset (Finset.singleton_subset_iff.mpr he₁)
      (Finset.singleton_subset_iff.mpr he₂)
  have hpair_nonneg : 0 ≤ f ({e₁} ∪ {e₂}) := hnonneg _ hunion_sub
  have h1 : f {e₁} ≤ f (localSearchInit f U hU) := le_f_localSearchInit hU he₁
  have h2 : f {e₂} ≤ f (localSearchInit f U hU) := le_f_localSearchInit hU he₂
  have hf0_nonneg : 0 ≤ f (localSearchInit f U hU) :=
    hnonneg _ (localSearchInit_subset f U hU)
  have hd2 : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hcard2
  have hmul : 2 * f (localSearchInit f U hU) ≤ (U.card : ℝ) * f (localSearchInit f U hU) :=
    mul_le_mul_of_nonneg_right hd2 hf0_nonneg
  linarith

/-- When `2 ≤ U.card`, every subset `C ⊆ U` satisfies
`f C ≤ U.card * f (localSearchInit f U hU)`. -/
theorem submodular_le_card_mul_localSearchInit {f : Finset E → ℝ} {U C : Finset E}
    (hU : U.Nonempty) (hcard2 : 2 ≤ U.card) (hf : TauCeti.IsSubmodular f)
    (hnonneg : ∀ A ⊆ U, 0 ≤ f A) (hC : C ⊆ U) :
    f C ≤ (U.card : ℝ) * f (localSearchInit f U hU) := by
  refine (submodular_le_max_empty_card_mul_localSearchInit hU hf hnonneg hC).trans ?_
  exact max_le (submodular_empty_le_card_mul_localSearchInit hU hcard2 hf hnonneg) le_rfl

/-- Single strict-improvement local search step on `U` with multiplicative threshold `1 + α`,
prioritizing single-element additions from `U \ S` before single-element deletions from `S`. -/
@[expose]
noncomputable def localSearchStep (f : Finset E → ℝ) (U : Finset E) (α : ℝ)
    (S : Finset E) : Finset E :=
  if h₁ : ∃ a ∈ U \ S, (1 + α) * f S < f (insert a S) then
    insert (Classical.choose h₁) S
  else if h₂ : ∃ a ∈ S, (1 + α) * f S < f (S.erase a) then
    S.erase (Classical.choose h₂)
  else
    S

/-- Definitional formula for `Optimization.localSearchStep`. -/
theorem localSearchStep_def (f : Finset E → ℝ) (U : Finset E) (α : ℝ) (S : Finset E) :
    localSearchStep f U α S =
      if h₁ : ∃ a ∈ U \ S, (1 + α) * f S < f (insert a S) then
        insert (Classical.choose h₁) S
      else if h₂ : ∃ a ∈ S, (1 + α) * f S < f (S.erase a) then
        S.erase (Classical.choose h₂)
      else
        S := rfl

/-- `localSearchStep` preserves containment in `U`. -/
theorem localSearchStep_subset {f : Finset E → ℝ} {U : Finset E} {α : ℝ} {S : Finset E}
    (hS : S ⊆ U) : localSearchStep f U α S ⊆ U := by
  rw [localSearchStep_def]
  split_ifs with h₁ h₂
  · exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp (Classical.choose_spec h₁).1).1, hS⟩
  · exact (Finset.erase_subset _ S).trans hS
  · exact hS

/-- Every `(1 + α)`-approximate local maximum is a fixed point of `localSearchStep`. -/
theorem localSearchStep_eq_self_of_isApproxLocalMax {f : Finset E → ℝ} {U : Finset E} {α : ℝ}
    {S : Finset E} (h : IsApproxLocalMax f U α S) : localSearchStep f U α S = S := by
  rw [localSearchStep_def]
  split_ifs with h₁ h₂
  · obtain ⟨ha, hlt⟩ := Classical.choose_spec h₁
    exact absurd hlt (not_lt_of_ge (h.insert_le ha))
  · obtain ⟨ha, hlt⟩ := Classical.choose_spec h₂
    exact absurd hlt (not_lt_of_ge (h.erase_le ha))
  · rfl

/-- For `S ⊆ U`, `S` is a fixed point of `localSearchStep f U α` if and only if
`IsApproxLocalMax f U α S`. -/
theorem localSearchStep_eq_self_iff {f : Finset E → ℝ} {U : Finset E} {α : ℝ} {S : Finset E}
    (hS : S ⊆ U) : localSearchStep f U α S = S ↔ IsApproxLocalMax f U α S := by
  refine ⟨fun heq ↦ ?_, localSearchStep_eq_self_of_isApproxLocalMax⟩
  rw [localSearchStep_def] at heq
  split_ifs at heq with h₁ h₂
  · have ha : Classical.choose h₁ ∉ S := (Finset.mem_sdiff.mp (Classical.choose_spec h₁).1).2
    have hmem : Classical.choose h₁ ∈ insert (Classical.choose h₁) S := Finset.mem_insert_self _ _
    rw [heq] at hmem
    exact absurd hmem ha
  · have ha : Classical.choose h₂ ∈ S := (Classical.choose_spec h₂).1
    have hnot : Classical.choose h₂ ∉ S.erase (Classical.choose h₂) := Finset.notMem_erase _ _
    rw [heq] at hnot
    exact absurd ha hnot
  · refine ⟨hS, fun a ha ↦ le_of_not_gt fun hlt ↦ h₁ ⟨a, ha, hlt⟩,
      fun a ha ↦ le_of_not_gt fun hlt ↦ h₂ ⟨a, ha, hlt⟩⟩

/-- **Strict step multiplier**: whenever `localSearchStep f U α S ≠ S`, the objective value
strictly exceeds `(1 + α) * f S`. -/
theorem lt_f_localSearchStep_of_ne {f : Finset E → ℝ} {U : Finset E} {α : ℝ} {S : Finset E}
    (hne : localSearchStep f U α S ≠ S) :
    (1 + α) * f S < f (localSearchStep f U α S) := by
  rw [localSearchStep_def] at hne ⊢
  split_ifs at hne ⊢ with h₁ h₂
  · exact (Classical.choose_spec h₁).2
  · exact (Classical.choose_spec h₂).2
  · exact absurd rfl hne

/-- Trajectory of strict-improvement local search iterates starting from `localSearchInit`. -/
@[expose]
noncomputable def localSearchSeq (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty) (α : ℝ) :
    ℕ → Finset E
  | 0 => localSearchInit f U hU
  | k + 1 => localSearchStep f U α (localSearchSeq f U hU α k)

@[simp, grind =] theorem localSearchSeq_zero (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty)
    (α : ℝ) : localSearchSeq f U hU α 0 = localSearchInit f U hU := rfl

@[simp, grind =] theorem localSearchSeq_succ (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty)
    (α : ℝ) (k : ℕ) :
    localSearchSeq f U hU α (k + 1) = localSearchStep f U α (localSearchSeq f U hU α k) := rfl

/-- Every iterate of `localSearchSeq` is a subset of `U`. -/
theorem localSearchSeq_subset (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty) (α : ℝ)
    (k : ℕ) : localSearchSeq f U hU α k ⊆ U := by
  induction k with
  | zero => exact localSearchInit_subset f U hU
  | succ k ih => exact localSearchStep_subset ih

/-- Once `localSearchSeq` reaches an approximate local maximum at index `j`, all subsequent
iterates `k ≥ j` remain equal to `localSearchSeq f U hU α j`. -/
theorem localSearchSeq_eq_of_le_of_isApproxLocalMax {f : Finset E → ℝ} {U : Finset E}
    {hU : U.Nonempty} {α : ℝ} {j k : ℕ}
    (hj : IsApproxLocalMax f U α (localSearchSeq f U hU α j)) (hjk : j ≤ k) :
    localSearchSeq f U hU α k = localSearchSeq f U hU α j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rw [localSearchSeq_succ, ih, localSearchStep_eq_self_of_isApproxLocalMax hj]

/-- If step `k` has not yet reached a `(1 + α)`-approximate local maximum (with `0 < 1 + α`), then
all `k + 1` transitions up to `k + 1` were strict improvements, yielding
`(1 + α) ^ (k + 1) * f (localSearchInit f U hU) < f (localSearchSeq f U hU α (k + 1))`. -/
theorem pow_mul_lt_f_localSearchSeq_of_not_isApproxLocalMax {f : Finset E → ℝ} {U : Finset E}
    {hU : U.Nonempty} {α : ℝ} (hα : 0 < 1 + α) {k : ℕ}
    (hnot : ¬ IsApproxLocalMax f U α (localSearchSeq f U hU α k)) :
    (1 + α) ^ (k + 1) * f (localSearchInit f U hU) < f (localSearchSeq f U hU α (k + 1)) := by
  induction k with
  | zero =>
    rw [pow_one, localSearchSeq_succ, localSearchSeq_zero]
    refine lt_f_localSearchStep_of_ne fun heq ↦ hnot ?_
    rw [localSearchSeq_zero]
    exact (localSearchStep_eq_self_iff (localSearchInit_subset f U hU)).mp heq
  | succ k ih =>
    have hnot_prev : ¬ IsApproxLocalMax f U α (localSearchSeq f U hU α k) := fun hk ↦
      hnot ((localSearchSeq_eq_of_le_of_isApproxLocalMax hk (Nat.le_succ k)).symm ▸ hk)
    have hprev := ih hnot_prev
    have hstep_ne : localSearchStep f U α (localSearchSeq f U hU α (k + 1)) ≠
        localSearchSeq f U hU α (k + 1) :=
      fun heq ↦ hnot
        ((localSearchStep_eq_self_iff (localSearchSeq_subset f U hU α (k + 1))).mp heq)
    have hstep := lt_f_localSearchStep_of_ne hstep_ne
    calc
      (1 + α) ^ (k + 2) * f (localSearchInit f U hU)
        = (1 + α) * ((1 + α) ^ (k + 1) * f (localSearchInit f U hU)) := by
            rw [pow_succ', mul_assoc]
      _ < (1 + α) * f (localSearchSeq f U hU α (k + 1)) := mul_lt_mul_of_pos_left hprev hα
      _ < f (localSearchSeq f U hU α (k + 2)) := hstep

private lemma isApproxLocalMax_localSearchSeq_one_of_card_eq_one {f : Finset E → ℝ} {U : Finset E}
    (hU : U.Nonempty) (hcard1 : U.card = 1) (hnonneg : ∀ A ⊆ U, 0 ≤ f A) {α : ℝ} (hα : 0 ≤ α) :
    IsApproxLocalMax f U α (localSearchSeq f U hU α 1) := by
  have hS0_eq_U : localSearchInit f U hU = U :=
    Finset.eq_of_subset_of_card_le (localSearchInit_subset f U hU)
      (by rw [card_localSearchInit, hcard1])
  by_cases hfix : IsApproxLocalMax f U α (localSearchSeq f U hU α 0)
  · rwa [localSearchSeq_eq_of_le_of_isApproxLocalMax hfix (Nat.zero_le 1)]
  · rw [localSearchSeq_zero] at hfix
    rw [localSearchSeq_succ, localSearchSeq_zero, hS0_eq_U]
    have hne : localSearchStep f U α U ≠ U := fun heq ↦
      hfix (hS0_eq_U.symm ▸ (localSearchStep_eq_self_iff Finset.Subset.rfl).mp heq)
    have hlt : (1 + α) * f U < f (localSearchStep f U α U) := lt_f_localSearchStep_of_ne hne
    have hstep_empty : localSearchStep f U α U = ∅ := by
      rw [localSearchStep_def]
      split_ifs with h₁ h₂
      · exfalso
        have ha := (Classical.choose_spec h₁).1
        simp at ha
      · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard1
        have ha : Classical.choose h₂ ∈ U := (Classical.choose_spec h₂).1
        have ha_eq : Classical.choose h₂ = e₀ := Finset.mem_singleton.mp (he₀ ▸ ha)
        rw [ha_eq, he₀, Finset.erase_singleton]
      · exact False.elim (by simp [localSearchStep_def, h₂] at hne)
    rw [hstep_empty] at hlt ⊢
    refine ⟨Finset.empty_subset U, fun a ha ↦ ?_, fun a ha ↦ absurd ha (Finset.notMem_empty a)⟩
    have haU : insert a (∅ : Finset E) = U := by
      have ha_eq : ({a} : Finset E) = U :=
        Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp ha).1)
          (by rw [Finset.card_singleton, hcard1])
      simpa using ha_eq
    rw [haU]
    have hfU0 : 0 ≤ f U := hnonneg U Finset.Subset.rfl
    have hf0 : 0 ≤ f ∅ := hnonneg ∅ (Finset.empty_subset U)
    have hmulU : 0 ≤ α * f U := mul_nonneg hα hfU0
    have hmul0 : 0 ≤ α * f ∅ := mul_nonneg hα hf0
    linarith

/-- For any `0 < α` and submodular `f` nonnegative on subsets of `U` (`U.Nonempty`), every iterate
`k ≥ 1 + ⌊log U.card / log (1 + α)⌋₊` is a `(1 + α)`-approximate local maximum. -/
theorem isApproxLocalMax_localSearchSeq_of_le {f : Finset E → ℝ} {U : Finset E} (hU : U.Nonempty)
    (hf : TauCeti.IsSubmodular f) (hnonneg : ∀ A ⊆ U, 0 ≤ f A) {α : ℝ} (hα : 0 < α) {k : ℕ}
    (hk : 1 + Nat.floor (Real.log U.card / Real.log (1 + α)) ≤ k) :
    IsApproxLocalMax f U α (localSearchSeq f U hU α k) := by
  have hcard_pos : 1 ≤ U.card := hU.card_pos
  rcases eq_or_lt_of_le hcard_pos with h1 | hgt1
  · have h1_max := isApproxLocalMax_localSearchSeq_one_of_card_eq_one hU h1.symm hnonneg hα.le
    have h1k : 1 ≤ k := (Nat.le_add_right 1 _).trans hk
    rwa [localSearchSeq_eq_of_le_of_isApproxLocalMax h1_max h1k]
  · let k₀ := Nat.floor (Real.log U.card / Real.log (1 + α))
    have hk₀_max : IsApproxLocalMax f U α (localSearchSeq f U hU α k₀) := by
      by_contra hnot
      have hf0_nonneg : 0 ≤ f (localSearchInit f U hU) :=
        hnonneg _ (localSearchInit_subset f U hU)
      rcases eq_or_lt_of_le hf0_nonneg with hf0_zero | hf0_pos
      · have hall_zero : ∀ C ⊆ U, f C = 0 := fun C hC ↦
          le_antisymm
            ((submodular_le_card_mul_localSearchInit hU hgt1 hf hnonneg hC).trans_eq
              (by rw [← hf0_zero, mul_zero]))
            (hnonneg C hC)
        have hinit_max : IsApproxLocalMax f U α (localSearchSeq f U hU α 0) := by
          rw [localSearchSeq_zero]
          refine ⟨localSearchInit_subset f U hU, fun a ha ↦ ?_, fun a _ ↦ ?_⟩
          · have hins : insert a (localSearchInit f U hU) ⊆ U :=
              Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha).1,
                localSearchInit_subset f U hU⟩
            rw [hall_zero _ hins, hall_zero _ (localSearchInit_subset f U hU), mul_zero]
          · have her : (localSearchInit f U hU).erase a ⊆ U :=
              (Finset.erase_subset _ _).trans (localSearchInit_subset f U hU)
            rw [hall_zero _ her, hall_zero _ (localSearchInit_subset f U hU), mul_zero]
        exact hnot ((localSearchSeq_eq_of_le_of_isApproxLocalMax hinit_max (Nat.zero_le k₀)).symm ▸
          hinit_max)
      · have h1α : 1 < 1 + α := by linarith
        have hgrow := pow_mul_lt_f_localSearchSeq_of_not_isApproxLocalMax
          (by positivity : 0 < 1 + α) hnot
        have hcap := submodular_le_card_mul_localSearchInit hU hgt1 hf hnonneg
          (localSearchSeq_subset f U hU α (k₀ + 1))
        have hpow_lt : (1 + α) ^ (k₀ + 1) < (U.card : ℝ) :=
          lt_of_mul_lt_mul_right (hgrow.trans_le hcap) hf0_pos.le
        have hpow_pos : 0 < (1 + α) ^ (k₀ + 1) := pow_pos (by positivity) _
        have hlog_lt : Real.log ((1 + α) ^ (k₀ + 1)) < Real.log U.card :=
          Real.log_lt_log hpow_pos hpow_lt
        rw [Real.log_pow] at hlog_lt
        have hlog_pos : 0 < Real.log (1 + α) := Real.log_pos h1α
        have hdiv_lt : ((k₀ + 1 : ℕ) : ℝ) < Real.log U.card / Real.log (1 + α) :=
          (lt_div_iff₀ hlog_pos).mpr hlog_lt
        have hfloor_lt := Nat.lt_floor_add_one (Real.log U.card / Real.log (1 + α))
        push_cast at hdiv_lt
        linarith
    have hk₀_le_k : k₀ ≤ k := (Nat.le_add_left k₀ 1).trans hk
    rwa [localSearchSeq_eq_of_le_of_isApproxLocalMax hk₀_max hk₀_le_k]

/-- Explicit step budget `1 + ⌊log d / log (1 + ε / d²)⌋₊` guaranteeing convergence of
strict-improvement local search on a ground set of size `d`. -/
@[expose]
noncomputable def localSearchBudget (d : ℕ) (ε : ℝ) : ℕ :=
  1 + Nat.floor (Real.log d / Real.log (1 + ε / (d : ℝ) ^ 2))

/-- Definitional formula for `Optimization.localSearchBudget`. -/
theorem localSearchBudget_def (d : ℕ) (ε : ℝ) :
    localSearchBudget d ε = 1 + Nat.floor (Real.log d / Real.log (1 + ε / (d : ℝ) ^ 2)) := rfl

/-- `localSearchBudget d ε` is always at least `1`. -/
theorem localSearchBudget_pos (d : ℕ) (ε : ℝ) : 1 ≤ localSearchBudget d ε :=
  Nat.le_add_right 1 _

/-- Explicit `O(d² ε⁻¹ log d)` upper bound on `localSearchBudget`: when `1 ≤ d` and
`0 < ε ≤ d ^ 2`, `(localSearchBudget d ε : ℝ) ≤ 1 + 2 * d ^ 2 / ε * Real.log d`. -/
theorem localSearchBudget_le_one_add {d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hε_le : ε ≤ (d : ℝ) ^ 2) :
    (localSearchBudget d ε : ℝ) ≤ 1 + 2 * (d : ℝ) ^ 2 / ε * Real.log d := by
  rw [localSearchBudget_def, Nat.cast_add, Nat.cast_one]
  have hd_cast : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sq_pos : 0 < (d : ℝ) ^ 2 := by positivity
  let x := ε / (d : ℝ) ^ 2
  have hx_pos : 0 < x := div_pos hε hd_sq_pos
  have hx_le : x ≤ 1 := (div_le_one hd_sq_pos).mpr hε_le
  have hlog_d : 0 ≤ Real.log d := Real.log_nonneg hd_cast
  have hlog_1x : x / 2 ≤ Real.log (1 + x) := by
    have hbase := Real.le_log_one_add_of_nonneg hx_pos.le
    have hfrac : x / 2 ≤ 2 * x / (x + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    exact hfrac.trans hbase
  have hlog_pos : 0 < Real.log (1 + x) := lt_of_lt_of_le (half_pos hx_pos) hlog_1x
  have hfloor : (Nat.floor (Real.log d / Real.log (1 + x)) : ℝ) ≤
      Real.log d / Real.log (1 + x) :=
    Nat.floor_le (div_nonneg hlog_d hlog_pos.le)
  have hdiv_le : Real.log d / Real.log (1 + x) ≤ Real.log d / (x / 2) :=
    div_le_div_of_nonneg_left hlog_d (half_pos hx_pos) hlog_1x
  have hsimp : Real.log d / (x / 2) = 2 * (d : ℝ) ^ 2 / ε * Real.log d := by
    dsimp [x]
    field_simp [hε.ne', hd_sq_pos.ne']
  linarith

/-- Polynomial-logarithmic step bound for `localSearchBudget`: when `1 ≤ d` and `0 < ε ≤ d ^ 2`,
`(localSearchBudget d ε : ℝ) ≤ 3 + 2 * d ^ 2 / ε * Real.log d`. -/
theorem localSearchBudget_le {d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hε_le : ε ≤ (d : ℝ) ^ 2) :
    (localSearchBudget d ε : ℝ) ≤ 3 + 2 * (d : ℝ) ^ 2 / ε * Real.log d := by
  linarith [localSearchBudget_le_one_add hd hε hε_le]

/-- Bounded-budget output of the strict-improvement local search algorithm on `U` with parameter
`ε` (running `localSearchBudget U.card ε` steps at threshold `1 + ε / U.card ^ 2`). -/
@[expose]
noncomputable def localSearchRun (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty) (ε : ℝ) :
    Finset E :=
  localSearchSeq f U hU (ε / (U.card : ℝ) ^ 2) (localSearchBudget U.card ε)

/-- Definitional formula for `Optimization.localSearchRun`. -/
theorem localSearchRun_def (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty) (ε : ℝ) :
    localSearchRun f U hU ε =
      localSearchSeq f U hU (ε / (U.card : ℝ) ^ 2) (localSearchBudget U.card ε) := rfl

/-- The output `localSearchRun f U hU ε` is a subset of `U`. -/
theorem localSearchRun_subset (f : Finset E → ℝ) (U : Finset E) (hU : U.Nonempty) (ε : ℝ) :
    localSearchRun f U hU ε ⊆ U :=
  localSearchSeq_subset f U hU _ _

/-- **Termination guarantee of strict-improvement local search**: for any submodular `f`
nonnegative on subsets of a nonempty finite ground set `U` and any `0 < ε`,
`localSearchRun f U hU ε` is a `(1 + ε / U.card ^ 2)`-approximate local maximum on `U`. -/
theorem isApproxLocalMax_localSearchRun {f : Finset E → ℝ} {U : Finset E} (hU : U.Nonempty)
    (hf : TauCeti.IsSubmodular f) (hnonneg : ∀ A ⊆ U, 0 ≤ f A) {ε : ℝ} (hε : 0 < ε) :
    IsApproxLocalMax f U (ε / (U.card : ℝ) ^ 2) (localSearchRun f U hU ε) := by
  have hd_pos : (0 : ℝ) < (U.card : ℝ) ^ 2 := by
    have : 1 ≤ U.card := hU.card_pos
    positivity
  exact isApproxLocalMax_localSearchSeq_of_le hU hf hnonneg (div_pos hε hd_pos) le_rfl

/-- **End-to-end `(1 / 3 - ε / d)` approximation guarantee of `localSearchRun`**: for any
submodular `f` nonnegative on subsets of `U` (`U.Nonempty`), `0 < ε`, and `C ⊆ U`,
`(1 / 3 - ε / U.card) * f C ≤ max (f (localSearchRun f U hU ε)) (f (U \ localSearchRun f U hU ε))`.
-/
theorem localSearchRun_approx_bound {f : Finset E → ℝ} {U C : Finset E} (hU : U.Nonempty)
    (hf : TauCeti.IsSubmodular f) (hnonneg : ∀ A ⊆ U, 0 ≤ f A) {ε : ℝ} (hε : 0 < ε)
    (hC : C ⊆ U) :
    (1 / 3 - ε / (U.card : ℝ)) * f C ≤
      max (f (localSearchRun f U hU ε)) (f (U \ localSearchRun f U hU ε)) :=
  (isApproxLocalMax_localSearchRun hU hf hnonneg hε).approx_bound hf hnonneg hU.card_pos hε.le hC

/-- Powerset-supremum end-to-end `(1 / 3 - ε / d)` approximation guarantee for `localSearchRun`. -/
theorem localSearchRun_approx_bound_sup' {f : Finset E → ℝ} {U : Finset E} (hU : U.Nonempty)
    (hf : TauCeti.IsSubmodular f) (hnonneg : ∀ A ⊆ U, 0 ≤ f A) {ε : ℝ} (hε : 0 < ε) :
    (1 / 3 - ε / (U.card : ℝ)) * U.powerset.sup' U.powerset_nonempty f ≤
      max (f (localSearchRun f U hU ε)) (f (U \ localSearchRun f U hU ε)) :=
  (isApproxLocalMax_localSearchRun hU hf hnonneg hε).approx_bound_sup' hf hnonneg hU.card_pos hε.le

/-- **End-to-end `(1 / 2 - ε / d)` symmetric approximation guarantee of `localSearchRun`**: for any
submodular `f` symmetric on `U` and nonnegative on subsets of `U` (`U.Nonempty`), `0 < ε`, and
`C ⊆ U`, `(1 / 2 - ε / U.card) * f C ≤ f (localSearchRun f U hU ε)`. -/
theorem localSearchRun_symm_approx_bound {f : Finset E → ℝ} {U C : Finset E} (hU : U.Nonempty)
    (hf : TauCeti.IsSubmodular f) (hsym : IsSymmetricOn f U) (hnonneg : ∀ A ⊆ U, 0 ≤ f A)
    {ε : ℝ} (hε : 0 < ε) (hC : C ⊆ U) :
    (1 / 2 - ε / (U.card : ℝ)) * f C ≤ f (localSearchRun f U hU ε) :=
  (isApproxLocalMax_localSearchRun hU hf hnonneg hε).symm_approx_bound
    hf hsym hnonneg hU.card_pos hε.le hC

/-- Powerset-supremum end-to-end `(1 / 2 - ε / d)` symmetric approximation guarantee for
`localSearchRun`. -/
theorem localSearchRun_symm_approx_bound_sup' {f : Finset E → ℝ} {U : Finset E} (hU : U.Nonempty)
    (hf : TauCeti.IsSubmodular f) (hsym : IsSymmetricOn f U) (hnonneg : ∀ A ⊆ U, 0 ≤ f A)
    {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 - ε / (U.card : ℝ)) * U.powerset.sup' U.powerset_nonempty f ≤
      f (localSearchRun f U hU ε) :=
  (isApproxLocalMax_localSearchRun hU hf hnonneg hε).symm_approx_bound_sup'
    hf hsym hnonneg hU.card_pos hε.le

end LocalSearchTrajectory

/-! ### 4. Benchmarks and hypothesis/algorithmic sharpness witnesses on `Fin 2` -/

section BenchmarksAndSharpness

private def symmCutFinTwo (S : Finset (Fin 2)) : ℝ := if S.card = 1 then 1 else 0

private lemma isSubmodular_symmCutFinTwo : TauCeti.IsSubmodular symmCutFinTwo := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have hint := isSubmodular_cutFnFinTwo.apply A B
  have hcast : ∀ S : Finset (Fin 2), symmCutFinTwo S = (cutFnFinTwo S : ℝ) := fun S ↦ by
    simp [symmCutFinTwo, cutFnFinTwo_apply]
  rw [hcast, hcast, hcast, hcast]
  exact_mod_cast hint

private lemma isSymmetricOn_symmCutFinTwo :
    IsSymmetricOn symmCutFinTwo (Finset.univ : Finset (Fin 2)) := by
  intro S hS
  have hcard : ((Finset.univ : Finset (Fin 2)) \ S).card = 2 - S.card := by
    rw [Finset.card_sdiff_of_subset hS]; simp
  have hle : S.card ≤ 2 := (Finset.card_le_card hS).trans_eq (by simp)
  simp only [symmCutFinTwo, hcard]
  have hS_nat : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hS_nat with h0 | h1 | h2
  · simp [h0]
  · simp [h1]
  · simp [h2]

private lemma not_monotone_symmCutFinTwo : ¬ Monotone symmCutFinTwo := by
  intro hmono
  have hle := hmono (Finset.subset_univ ({0} : Finset (Fin 2)))
  have h0 : symmCutFinTwo {0} = 1 := by simp [symmCutFinTwo]
  have huniv : symmCutFinTwo Finset.univ = 0 := by simp [symmCutFinTwo]
  linarith

/-- **Symmetric non-monotone cut benchmark**: on `Fin 2`, there exists a nonnegative, symmetric,
non-monotone submodular set function `f` such that for every `0 < ε`, `localSearchRun` attains the
exact powerset maximum value `1`. -/
theorem exists_symmetric_nonmonotone_localSearchRun_optimal {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Finset (Fin 2) → ℝ,
      TauCeti.IsSubmodular f ∧
      IsSymmetricOn f Finset.univ ∧
      ¬ Monotone f ∧
      (∀ A ⊆ (Finset.univ : Finset (Fin 2)), 0 ≤ f A) ∧
      f (localSearchRun f Finset.univ Finset.univ_nonempty ε) =
        (Finset.univ : Finset (Fin 2)).powerset.sup'
          (Finset.univ : Finset (Fin 2)).powerset_nonempty f ∧
      f (localSearchRun f Finset.univ Finset.univ_nonempty ε) = 1 := by
  have hinit_val :
      symmCutFinTwo (localSearchInit symmCutFinTwo Finset.univ Finset.univ_nonempty) = 1 := by
    have hcard := card_localSearchInit symmCutFinTwo Finset.univ Finset.univ_nonempty
    simp [symmCutFinTwo, hcard]
  have hinit_max :
      IsApproxLocalMax symmCutFinTwo Finset.univ
        (ε / ((Finset.univ : Finset (Fin 2)).card : ℝ) ^ 2)
        (localSearchSeq symmCutFinTwo Finset.univ Finset.univ_nonempty
          (ε / ((Finset.univ : Finset (Fin 2)).card : ℝ) ^ 2) 0) := by
    rw [localSearchSeq_zero]
    have hpos : 0 ≤ ε / ((Finset.univ : Finset (Fin 2)).card : ℝ) ^ 2 :=
      div_nonneg hε.le (sq_nonneg _)
    have hle1 : ∀ B : Finset (Fin 2), symmCutFinTwo B ≤ 1 := fun B ↦ by
      dsimp [symmCutFinTwo]; split_ifs <;> norm_num
    refine ⟨localSearchInit_subset _ _ _, fun a _ ↦ ?_, fun a _ ↦ ?_⟩
    · rw [hinit_val, mul_one]
      linarith [hle1 (insert a (localSearchInit symmCutFinTwo Finset.univ Finset.univ_nonempty))]
    · rw [hinit_val, mul_one]
      linarith [hle1 ((localSearchInit symmCutFinTwo Finset.univ Finset.univ_nonempty).erase a)]
  have hrun :
      symmCutFinTwo (localSearchRun symmCutFinTwo Finset.univ Finset.univ_nonempty ε) = 1 := by
    rw [localSearchRun_def,
      localSearchSeq_eq_of_le_of_isApproxLocalMax hinit_max (Nat.zero_le _),
      localSearchSeq_zero, hinit_val]
  have hsup : (Finset.univ : Finset (Fin 2)).powerset.sup'
      (Finset.univ : Finset (Fin 2)).powerset_nonempty symmCutFinTwo = 1 :=
    le_antisymm
      (Finset.sup'_le _ _ fun A _ ↦ by dsimp [symmCutFinTwo]; split_ifs <;> norm_num)
      ((Finset.le_sup' (f := symmCutFinTwo)
        (Finset.mem_powerset.mpr (Finset.subset_univ ({0} : Finset (Fin 2))))).trans_eq'
        (by simp [symmCutFinTwo]))
  exact ⟨symmCutFinTwo, isSubmodular_symmCutFinTwo, isSymmetricOn_symmCutFinTwo,
    not_monotone_symmCutFinTwo, fun A _ ↦ by dsimp [symmCutFinTwo]; split_ifs <;> norm_num,
    hrun.trans hsup.symm, hrun⟩

private def asymLocalTrapFinTwo (S : Finset (Fin 2)) : ℝ :=
  if S = {0} then 1 else if S = {1} then 10 else 0

private lemma isSubmodular_asymLocalTrapFinTwo : TauCeti.IsSubmodular asymLocalTrapFinTwo := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  change asymLocalTrapFinTwo (A ∪ B) + asymLocalTrapFinTwo (A ∩ B) ≤
    asymLocalTrapFinTwo A + asymLocalTrapFinTwo B
  by_cases hAB : A ⊆ B
  · rw [Finset.union_eq_right.mpr hAB, Finset.inter_eq_left.mpr hAB, add_comm]
  · by_cases hBA : B ⊆ A
    · rw [Finset.union_eq_left.mpr hBA, Finset.inter_eq_right.mpr hBA]
    · obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.mp hAB
      obtain ⟨y, hyB, hyA⟩ := Finset.not_subset.mp hBA
      have hunion : A ∪ B = Finset.univ := by
        ext z
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
      have hinter : A ∩ B = ∅ := by
        ext z
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        rintro ⟨hzA, hzB⟩
        fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
      have hu0 : asymLocalTrapFinTwo Finset.univ = 0 := by
        have hne0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
        have hne1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
        simp [asymLocalTrapFinTwo, hne0, hne1]
      have hi0 : asymLocalTrapFinTwo ∅ = 0 := by
        have hne0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
        have hne1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
        simp [asymLocalTrapFinTwo, hne0, hne1]
      have hAnonneg : 0 ≤ asymLocalTrapFinTwo A := by
        dsimp [asymLocalTrapFinTwo]; split_ifs <;> norm_num
      have hBnonneg : 0 ≤ asymLocalTrapFinTwo B := by
        dsimp [asymLocalTrapFinTwo]; split_ifs <;> norm_num
      rw [hunion, hinter, hu0, hi0]
      linarith

private lemma not_isSymmetricOn_asymLocalTrapFinTwo :
    ¬ IsSymmetricOn asymLocalTrapFinTwo (Finset.univ : Finset (Fin 2)) := by
  intro hsym
  have h := hsym (Finset.subset_univ ({0} : Finset (Fin 2)))
  have hcompl : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  rw [hcompl] at h
  simp [asymLocalTrapFinTwo, h10] at h

private lemma isApproxLocalMax_asymLocalTrapFinTwo_zero :
    IsApproxLocalMax asymLocalTrapFinTwo Finset.univ 0 {0} := by
  refine ⟨Finset.subset_univ _, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have ha1 : a = 1 := by
      have hmem : a ∈ (Finset.univ : Finset (Fin 2)) \ {0} := ha
      fin_cases a <;> simp_all
    subst ha1
    have hins : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
    have hne0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
    have hne1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
    simp [asymLocalTrapFinTwo, hins, hne0, hne1]
  · rw [Finset.mem_singleton.mp ha, Finset.erase_singleton]
    have hne0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
    have hne1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
    simp [asymLocalTrapFinTwo, hne0, hne1]

/-- **Sharpness of evaluating the complement `U \ S` without symmetry**: on `Fin 2`, there exists
an asymmetric nonnegative submodular function `f` with an exact local maximum `S` (`α = 0`) and
`C ⊆ Finset.univ` such that `f S < (1 / 3) * f C`, whereas `max (f S) (f (Finset.univ \ S)) = f C`
attains the global optimum. -/
theorem exists_asymmetric_localMax_lt_one_third_opt :
    ∃ (f : Finset (Fin 2) → ℝ) (S C : Finset (Fin 2)),
      TauCeti.IsSubmodular f ∧
      ¬ IsSymmetricOn f Finset.univ ∧
      (∀ A ⊆ (Finset.univ : Finset (Fin 2)), 0 ≤ f A) ∧
      C ⊆ Finset.univ ∧
      IsApproxLocalMax f Finset.univ 0 S ∧
      f S < (1 / 3 : ℝ) * f C ∧
      max (f S) (f (Finset.univ \ S)) = f C := by
  have hcompl : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  refine ⟨asymLocalTrapFinTwo, {0}, {1}, isSubmodular_asymLocalTrapFinTwo,
    not_isSymmetricOn_asymLocalTrapFinTwo,
    fun A _ ↦ by dsimp [asymLocalTrapFinTwo]; split_ifs <;> norm_num,
    Finset.subset_univ _, isApproxLocalMax_asymLocalTrapFinTwo_zero, ?_, ?_⟩
  · simp only [asymLocalTrapFinTwo, ↓reduceIte, h10]; norm_num
  · rw [hcompl]; simp only [asymLocalTrapFinTwo, ↓reduceIte, h10]; norm_num

private lemma nonstrict_localSearch_cycle_zero (α : ℝ) :
    let f : Finset (Fin 2) → ℝ := 0
    TauCeti.IsSubmodular f ∧
      IsSymmetricOn f Finset.univ ∧
      (∀ A ⊆ (Finset.univ : Finset (Fin 2)), 0 ≤ f A) ∧
      (({0} : Finset (Fin 2)).erase 0 = ∅ ∧ insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0}) ∧
      (1 + α) * f {0} ≤ f (({0} : Finset (Fin 2)).erase 0) ∧
      (1 + α) * f ∅ ≤ f (insert (0 : Fin 2) ∅) ∧
      localSearchStep f Finset.univ α {0} = {0} ∧
      localSearchStep f Finset.univ α ∅ = ∅ := by
  dsimp only
  have hmax0 : IsApproxLocalMax (0 : Finset (Fin 2) → ℝ) Finset.univ α {0} :=
    ⟨Finset.subset_univ _, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hmaxE : IsApproxLocalMax (0 : Finset (Fin 2) → ℝ) Finset.univ α ∅ :=
    ⟨Finset.empty_subset _, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  exact ⟨TauCeti.isSubmodular_const 0, isSymmetricOn_const 0 Finset.univ,
    fun _ _ ↦ le_rfl, ⟨Finset.erase_singleton 0, by simp⟩,
    by simp, by simp,
    localSearchStep_eq_self_of_isApproxLocalMax hmax0,
    localSearchStep_eq_self_of_isApproxLocalMax hmaxE⟩

/-- **Non-strict `≥` cycle witness**: on `Fin 2`, there exists a nonnegative symmetric submodular
function `f` for which `{0}` and `∅` form a 2-cycle `{0} ↔ ∅` under non-strict `(1 + α)`-local
transitions (`(1 + α) * f {0} ≤ f ({0}.erase 0)` and `(1 + α) * f ∅ ≤ f (insert 0 ∅)` for any `α`),
whereas strict `>` local search (`localSearchStep`) halts immediately on both sets. -/
theorem exists_nonstrict_localSearch_cycle (α : ℝ) :
    ∃ f : Finset (Fin 2) → ℝ,
      TauCeti.IsSubmodular f ∧
      IsSymmetricOn f Finset.univ ∧
      (∀ A ⊆ (Finset.univ : Finset (Fin 2)), 0 ≤ f A) ∧
      (({0} : Finset (Fin 2)).erase 0 = ∅ ∧ insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0}) ∧
      (1 + α) * f {0} ≤ f (({0} : Finset (Fin 2)).erase 0) ∧
      (1 + α) * f ∅ ≤ f (insert (0 : Fin 2) ∅) ∧
      localSearchStep f Finset.univ α {0} = {0} ∧
      localSearchStep f Finset.univ α ∅ = ∅ :=
  ⟨0, nonstrict_localSearch_cycle_zero α⟩

end BenchmarksAndSharpness

end Optimization

end
