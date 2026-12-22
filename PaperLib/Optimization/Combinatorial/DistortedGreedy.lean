/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Analysis.Complex.Exponential

/-!
# Single-Set Monotonization and Distorted Greedy Submodular Maximization

This module develops complement submodularity, single-set affine/positive-part/shifted
monotonization (Korte and Vygen, 2011), and the single-set distorted greedy algorithm for
maximizing differences `g - c` of a monotone submodular set function `g` and a nonnegative modular
cost `c` under a cardinality budget `m : ℕ` (Harshaw, Feldman, Ward, and Karbasi, 2019):

* **Complement submodularity and single-set monotonization**: complement submodularity
  `Optimization.isSubmodular_sdiff_const`, Korte–Vygen affine monotonization
  `Optimization.korteVygenMonotonize`, homogeneous positive-part monotonization
  `Optimization.posPartMonotonize` with nonnegative weights `Optimization.posPartMonotonizeWeight`,
  per-element shifted monotonization `Optimization.shiftedMonotonize` with weights
  `Optimization.shiftedMonotonizeWeight`, and globally monotone/submodular `S ∩ U`-clamped
  extensions.
* **Modular costs, distorted potentials, and distorted greedy trajectories**: modular penalty
  `Optimization.modularCost`, distorted potential `Optimization.distortedPotential`, raw and
  truncated distorted marginal gains (`Optimization.distortedRawGain`,
  `Optimization.distortedGain`, `Optimization.distortedBestGain`), candidate-set `U \ S` step
  `Optimization.distortedGreedyStep`, full-ground-set `U` step
  `Optimization.distortedGreedyUnivStep`, and `m`-step outputs `Optimization.distortedGreedySet`
  and `Optimization.distortedGreedyUnivSet`.
* **Potential recurrence, submodular exchange, and `(1 - e^{-1})` guarantees**: exact potential
  step identity (`Optimization.distortedPotential_succ_sub`), multi-element submodular exchange
  lower bound (`Optimization.submodular_sub_le_sum_marginalReturn_sdiff`,
  `Optimization.le_distortedBestGain`), polynomial `(1 - (1 - 1 / m) ^ m)` and `(1 - Real.exp (-1))`
  guarantees (`Optimization.distorted_greedy_bound_poly`, `Optimization.distorted_greedy_bound`,
  `Optimization.distorted_greedy_bound_sup'`, `Optimization.distorted_greedy_univ_bound`),
  baseline-shifted zero-cost bounds (`Optimization.distorted_greedy_bound_zero_cost_shifted`), and
  coupled non-monotone guarantees (`Optimization.posPartMonotonize_distorted_greedy_bound`,
  `Optimization.shiftedMonotonize_distorted_greedy_bound`), concluded by a non-monotone `Fin 2`
  benchmark (`Optimization.exists_nonmonotone_posPartMonotonize_distortedGreedy_optimal`).

## Main declarations

* `Optimization.isSubmodular_sdiff_const`, `Optimization.korteVygenMonotonize`,
  `Optimization.isSubmodular_korteVygenMonotonize`, `Optimization.monotoneOn_korteVygenMonotonize`:
  complement submodularity and Korte–Vygen affine monotonization.
* `Optimization.posPartMonotonizeWeight`, `Optimization.posPartMonotonize`,
  `Optimization.posPartMonotonize_empty`, `Optimization.posPartMonotonize_sub_sum_eq`,
  `Optimization.isSubmodular_posPartMonotonize`, `Optimization.monotoneOn_posPartMonotonize`,
  `Optimization.isSubmodular_posPartMonotonize_inter`,
  `Optimization.monotone_posPartMonotonize_inter`: homogeneous positive-part monotonization.
* `Optimization.shiftedMonotonizeWeight`, `Optimization.shiftedMonotonize`,
  `Optimization.shiftedMonotonizeWeight_nonneg`, `Optimization.isSubmodular_shiftedMonotonize`,
  `Optimization.monotoneOn_shiftedMonotonize`, `Optimization.shiftedMonotonize_empty`: per-element
  shifted monotonization.
* `Optimization.modularCost`, `Optimization.distortedPotential`, `Optimization.distortedRawGain`,
  `Optimization.distortedGain`, `Optimization.distortedBestGain`,
  `Optimization.distortedGreedyStep`, `Optimization.distortedGreedyUnivStep`,
  `Optimization.distortedGreedySeq`, `Optimization.distortedGreedySet`,
  `Optimization.distortedGreedyUnivSeq`, `Optimization.distortedGreedyUnivSet`: distorted greedy
  potentials and trajectories.
* `Optimization.distortedGreedySet_subset`, `Optimization.card_distortedGreedySet_le`,
  `Optimization.distortedPotential_succ_sub`, `Optimization.le_distortedBestGain`,
  `Optimization.distorted_greedy_bound_poly`, `Optimization.distorted_greedy_bound`,
  `Optimization.distorted_greedy_bound_sup'`, `Optimization.distorted_greedy_univ_bound`,
  `Optimization.distorted_greedy_bound_zero_cost_shifted`,
  `Optimization.posPartMonotonize_distorted_greedy_bound`,
  `Optimization.shiftedMonotonize_distorted_greedy_bound`,
  `Optimization.exists_nonmonotone_posPartMonotonize_distortedGreedy_optimal`: approximation
  guarantees and `Fin 2` non-monotone benchmark.

## References

* Zheyuan Lai, Michael C. H. Choi, *Information-theoretic coordinate subset and partition
  selection of multivariate Markov chains via submodular optimization*, arXiv:2503.23340 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### 1. Complement submodularity and single-set monotonization -/

section ComplementSubmodularity

/-- **Complement submodularity**: on any generalized Boolean algebra (in particular `Finset E`),
if `f` is submodular into an additive commutative semigroup with `≤`, then `S ↦ f (U \ S)` is
submodular for every reference element `U`. -/
theorem isSubmodular_sdiff_const {K L : Type*} [AddCommSemigroup K] [LE K]
    [GeneralizedBooleanAlgebra L] {f : L → K} (hf : TauCeti.IsSubmodular f) (U : L) :
    TauCeti.IsSubmodular (fun S ↦ f (U \ S)) := by
  rw [TauCeti.isSubmodular_def]; intro S T
  rw [sdiff_sup, sdiff_inf, add_comm]; exact hf.apply (U \ S) (U \ T)

/-- Relative complementation `S ↦ f (U \ S)` reverses monotonicity into antitonicity. -/
theorem antitone_sdiff_const_of_monotone {K L : Type*} [Preorder K]
    [GeneralizedBooleanAlgebra L] {f : L → K} (hf : Monotone f) (U : L) :
    Antitone (fun S ↦ f (U \ S)) :=
  fun _ _ hST ↦ hf (sdiff_le_sdiff_left hST)

/-- Relative complementation `S ↦ f (U \ S)` reverses antitonicity into monotonicity. -/
theorem monotone_sdiff_const_of_antitone {K L : Type*} [Preorder K]
    [GeneralizedBooleanAlgebra L] {f : L → K} (hf : Antitone f) (U : L) :
    Monotone (fun S ↦ f (U \ S)) :=
  fun _ _ hST ↦ hf (sdiff_le_sdiff_left hST)

end ComplementSubmodularity

section SingleSetMonotonize
variable {E : Type*} [DecidableEq E]

private lemma monotoneOn_add_finsetSum_of_submodular {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) {U : Finset E} {w : E → ℝ}
    (hw : ∀ e ∈ U, f (U.erase e) - f U ≤ w e) {S T : Finset E} (hST : S ⊆ T) (hTU : T ⊆ U) :
    f S + ∑ e ∈ S, w e ≤ f T + ∑ e ∈ T, w e := by
  have hstep : ∀ D : Finset E, Disjoint S D → S ∪ D ⊆ U →
      f S + ∑ e ∈ S, w e ≤ f (S ∪ D) + ∑ e ∈ S ∪ D, w e := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert a D' haD ih =>
      intro hdisj hsubU
      rw [Finset.disjoint_insert_right] at hdisj
      rw [Finset.union_insert] at hsubU ⊢
      have haU : a ∈ U := hsubU (Finset.mem_insert_self a _)
      have hSD_U : S ∪ D' ⊆ U := (Finset.subset_insert a _).trans hsubU
      have haSD : a ∉ S ∪ D' := by simp [hdisj.1, haD]
      have hdim := hf.marginalReturn_le_of_subset
        (Finset.subset_erase.mpr ⟨hSD_U, haSD⟩) (Finset.notMem_erase a U)
      rw [marginalReturn_def, marginalReturn_def, Finset.insert_erase haU] at hdim
      rw [Finset.sum_insert haSD]
      linarith [ih hdisj.2 hSD_U, hw a haU]
  have heq : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hST
  simpa only [heq] using hstep (T \ S) Finset.disjoint_sdiff (by rwa [heq])

private def interLatticeHom (U : Finset E) : LatticeHom (Finset E) (Finset E) where
  toFun S := S ∩ U
  map_sup' S T := by ext x; simp [or_and_right]
  map_inf' S T := by ext x; simp

/-- **Korte–Vygen affine monotonization** `f S - β + ∑ e ∈ S, (f (U.erase e) - f U)`. -/
def korteVygenMonotonize (f : Finset E → ℝ) (β : ℝ) (U S : Finset E) : ℝ :=
  f S - β + ∑ e ∈ S, (f (U.erase e) - f U)

/-- Definitional formula for `Optimization.korteVygenMonotonize`. -/
theorem korteVygenMonotonize_def (f : Finset E → ℝ) (β : ℝ) (U S : Finset E) :
    korteVygenMonotonize f β U S = f S - β + ∑ e ∈ S, (f (U.erase e) - f U) := rfl

/-- Value of `korteVygenMonotonize` on `∅`. -/
@[simp, grind =] theorem korteVygenMonotonize_empty (f : Finset E → ℝ) (β : ℝ) (U : Finset E) :
    korteVygenMonotonize f β U ∅ = f ∅ - β := by simp [korteVygenMonotonize]

/-- If `f` is submodular, then `korteVygenMonotonize f β U` is submodular on `Finset E`. -/
theorem isSubmodular_korteVygenMonotonize {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (β : ℝ) (U : Finset E) : TauCeti.IsSubmodular (korteVygenMonotonize f β U) := by
  convert (hf.add (TauCeti.isSubmodular_const (-β))).add
    (TauCeti.isSubmodular_finsetSum (fun e ↦ f (U.erase e) - f U)) using 1
  ext S; simp [korteVygenMonotonize_def, sub_eq_add_neg]

/-- If `f` is submodular, `korteVygenMonotonize f β U` is monotone on subsets of `U`. -/
theorem monotoneOn_korteVygenMonotonize {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (β : ℝ) {S T U : Finset E} (hST : S ⊆ T) (hTU : T ⊆ U) :
    korteVygenMonotonize f β U S ≤ korteVygenMonotonize f β U T := by
  have h := monotoneOn_add_finsetSum_of_submodular hf (U := U)
    (w := fun e ↦ f (U.erase e) - f U) (fun _ _ ↦ le_rfl) hST hTU
  simp only [korteVygenMonotonize_def]; linarith

/-- Clamping `korteVygenMonotonize f β U` to `S ∩ U` agrees with `korteVygenMonotonize` on
`S ⊆ U`. -/
theorem korteVygenMonotonize_inter_eq_of_subset (f : Finset E → ℝ) (β : ℝ) {U S : Finset E}
    (hSU : S ⊆ U) : korteVygenMonotonize f β U (S ∩ U) = korteVygenMonotonize f β U S := by
  rw [Finset.inter_eq_left.mpr hSU]

/-- Clamping `korteVygenMonotonize f β U` to `S ∩ U` yields a globally submodular set function. -/
theorem isSubmodular_korteVygenMonotonize_inter {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (β : ℝ) (U : Finset E) :
    TauCeti.IsSubmodular (fun S ↦ korteVygenMonotonize f β U (S ∩ U)) :=
  (isSubmodular_korteVygenMonotonize hf β U).comp_latticeHom (interLatticeHom U)

/-- Clamping `korteVygenMonotonize f β U` to `S ∩ U` yields a globally monotone set function. -/
theorem monotone_korteVygenMonotonize_inter {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (β : ℝ) (U : Finset E) : Monotone (fun S ↦ korteVygenMonotonize f β U (S ∩ U)) :=
  fun _ _ hST ↦ monotoneOn_korteVygenMonotonize hf β
    (Finset.inter_subset_inter_right hST) Finset.inter_subset_right

/-- Nonnegative modular weight `max 0 (f (U.erase e) - f U)` for positive-part monotonization. -/
def posPartMonotonizeWeight (f : Finset E → ℝ) (U : Finset E) (e : E) : ℝ :=
  max 0 (f (U.erase e) - f U)

/-- Definitional formula for `Optimization.posPartMonotonizeWeight`. -/
theorem posPartMonotonizeWeight_def (f : Finset E → ℝ) (U : Finset E) (e : E) :
    posPartMonotonizeWeight f U e = max 0 (f (U.erase e) - f U) := rfl

/-- `posPartMonotonizeWeight` is everywhere nonnegative. -/
theorem posPartMonotonizeWeight_nonneg (f : Finset E → ℝ) (U : Finset E) (e : E) :
    0 ≤ posPartMonotonizeWeight f U e := le_max_left _ _

/-- `posPartMonotonizeWeight f U e` dominates `f (U.erase e) - f U`. -/
theorem le_posPartMonotonizeWeight (f : Finset E → ℝ) (U : Finset E) (e : E) :
    f (U.erase e) - f U ≤ posPartMonotonizeWeight f U e := le_max_right _ _

/-- **Homogeneous positive-part monotonization** `f S + ∑ e ∈ S, max 0 (f (U.erase e) - f U)`. -/
def posPartMonotonize (f : Finset E → ℝ) (U S : Finset E) : ℝ :=
  f S + ∑ e ∈ S, posPartMonotonizeWeight f U e

/-- Definitional formula for `Optimization.posPartMonotonize`. -/
theorem posPartMonotonize_def (f : Finset E → ℝ) (U S : Finset E) :
    posPartMonotonize f U S = f S + ∑ e ∈ S, posPartMonotonizeWeight f U e := rfl

/-- Value of `posPartMonotonize` on `∅`. -/
@[simp, grind =] theorem posPartMonotonize_empty (f : Finset E → ℝ) (U : Finset E) :
    posPartMonotonize f U ∅ = f ∅ := by simp [posPartMonotonize]

/-- Subtracting the positive-part modular weights recovers `f S`. -/
@[simp, grind =] theorem posPartMonotonize_sub_sum_eq (f : Finset E → ℝ) (U S : Finset E) :
    posPartMonotonize f U S - ∑ e ∈ S, posPartMonotonizeWeight f U e = f S :=
  add_sub_cancel_right _ _

/-- If `f` is submodular, then `posPartMonotonize f U` is submodular on `Finset E`. -/
theorem isSubmodular_posPartMonotonize {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (U : Finset E) : TauCeti.IsSubmodular (posPartMonotonize f U) :=
  hf.add (TauCeti.isSubmodular_finsetSum (posPartMonotonizeWeight f U))

/-- If `f` is submodular, `posPartMonotonize f U` is monotone on subsets of `U`. -/
theorem monotoneOn_posPartMonotonize {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    {S T U : Finset E} (hST : S ⊆ T) (hTU : T ⊆ U) :
    posPartMonotonize f U S ≤ posPartMonotonize f U T :=
  monotoneOn_add_finsetSum_of_submodular hf
    (fun e _ ↦ le_posPartMonotonizeWeight f U e) hST hTU

/-- Clamping `posPartMonotonize f U` to `S ∩ U` agrees on `S ⊆ U`. -/
theorem posPartMonotonize_inter_eq_of_subset (f : Finset E → ℝ) {U S : Finset E} (hSU : S ⊆ U) :
    posPartMonotonize f U (S ∩ U) = posPartMonotonize f U S := by
  rw [Finset.inter_eq_left.mpr hSU]

/-- Clamping `posPartMonotonize f U` to `S ∩ U` yields a globally submodular set function. -/
theorem isSubmodular_posPartMonotonize_inter {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (U : Finset E) : TauCeti.IsSubmodular (fun S ↦ posPartMonotonize f U (S ∩ U)) :=
  (isSubmodular_posPartMonotonize hf U).comp_latticeHom (interLatticeHom U)

/-- Clamping `posPartMonotonize f U` to `S ∩ U` yields a globally monotone set function. -/
theorem monotone_posPartMonotonize_inter {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (U : Finset E) : Monotone (fun S ↦ posPartMonotonize f U (S ∩ U)) :=
  fun _ _ hST ↦ monotoneOn_posPartMonotonize hf
    (Finset.inter_subset_inter_right hST) Finset.inter_subset_right

/-- When `f ∅ = 0` and `f` is submodular, `S ↦ posPartMonotonize f U (S ∩ U)` is a polymatroid
rank function on `Finset E`. -/
theorem isPolymatroidFn_posPartMonotonize_inter {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (U : Finset E) :
    IsPolymatroidFn (fun S ↦ posPartMonotonize f U (S ∩ U)) :=
  ⟨by simp [h0], monotone_posPartMonotonize_inter hf U, isSubmodular_posPartMonotonize_inter hf U⟩

/-- Per-element shifted modular weight `-β + (f (U.erase e) - f U)`. -/
def shiftedMonotonizeWeight (f : Finset E → ℝ) (U : Finset E) (β : ℝ) (e : E) : ℝ :=
  -β + (f (U.erase e) - f U)

/-- Definitional formula for `Optimization.shiftedMonotonizeWeight`. -/
theorem shiftedMonotonizeWeight_def (f : Finset E → ℝ) (U : Finset E) (β : ℝ) (e : E) :
    shiftedMonotonizeWeight f U β e = -β + (f (U.erase e) - f U) := rfl

/-- Pointwise nonnegativity of `shiftedMonotonizeWeight f U β e` when `β ≤ f (U.erase e) - f U`. -/
theorem shiftedMonotonizeWeight_nonneg_of_le {f : Finset E → ℝ} {U : Finset E} {β : ℝ} {e : E}
    (hβ : β ≤ f (U.erase e) - f U) :
    0 ≤ shiftedMonotonizeWeight f U β e := by
  rw [shiftedMonotonizeWeight_def]; linarith

/-- Whenever `∀ e ∈ U, β ≤ f (U.erase e) - f U`, every `e ∈ U` has nonnegative
`shiftedMonotonizeWeight f U β e`. -/
theorem shiftedMonotonizeWeight_nonneg {f : Finset E → ℝ} {U : Finset E} {β : ℝ}
    (hβ : ∀ e ∈ U, β ≤ f (U.erase e) - f U) {e : E} (he : e ∈ U) :
    0 ≤ shiftedMonotonizeWeight f U β e :=
  shiftedMonotonizeWeight_nonneg_of_le (hβ e he)

/-- Whenever `β ≤ 0`, `shiftedMonotonizeWeight f U β e` dominates `f (U.erase e) - f U`. -/
theorem le_shiftedMonotonizeWeight_of_nonpos (f : Finset E → ℝ) (U : Finset E) {β : ℝ}
    (hβ0 : β ≤ 0) (e : E) :
    f (U.erase e) - f U ≤ shiftedMonotonizeWeight f U β e := by
  rw [shiftedMonotonizeWeight_def]; linarith

/-- **Per-element shifted monotonization** `f S + ∑ e ∈ S, (-β + (f (U.erase e) - f U))`. -/
def shiftedMonotonize (f : Finset E → ℝ) (U : Finset E) (β : ℝ) (S : Finset E) : ℝ :=
  f S + ∑ e ∈ S, shiftedMonotonizeWeight f U β e

/-- Definitional formula for `Optimization.shiftedMonotonize`. -/
theorem shiftedMonotonize_def (f : Finset E → ℝ) (U : Finset E) (β : ℝ) (S : Finset E) :
    shiftedMonotonize f U β S = f S + ∑ e ∈ S, shiftedMonotonizeWeight f U β e := rfl

/-- Value of `shiftedMonotonize` on `∅`. -/
@[simp, grind =] theorem shiftedMonotonize_empty (f : Finset E → ℝ) (U : Finset E) (β : ℝ) :
    shiftedMonotonize f U β ∅ = f ∅ := by simp [shiftedMonotonize]

/-- Subtracting the shifted modular weights recovers `f S`. -/
@[simp, grind =] theorem shiftedMonotonize_sub_sum_eq (f : Finset E → ℝ) (U : Finset E) (β : ℝ)
    (S : Finset E) :
    shiftedMonotonize f U β S - ∑ e ∈ S, shiftedMonotonizeWeight f U β e = f S :=
  add_sub_cancel_right _ _

/-- If `f` is submodular, then `shiftedMonotonize f U β` is submodular on `Finset E`. -/
theorem isSubmodular_shiftedMonotonize {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (U : Finset E) (β : ℝ) : TauCeti.IsSubmodular (shiftedMonotonize f U β) :=
  hf.add (TauCeti.isSubmodular_finsetSum (shiftedMonotonizeWeight f U β))

/-- If `f` is submodular and `β ≤ 0`, `shiftedMonotonize f U β` is monotone on subsets of `U`. -/
theorem monotoneOn_shiftedMonotonize {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    {β : ℝ} (hβ0 : β ≤ 0) {S T U : Finset E} (hST : S ⊆ T) (hTU : T ⊆ U) :
    shiftedMonotonize f U β S ≤ shiftedMonotonize f U β T :=
  monotoneOn_add_finsetSum_of_submodular hf
    (fun e _ ↦ le_shiftedMonotonizeWeight_of_nonpos f U hβ0 e) hST hTU

/-- Clamping `shiftedMonotonize f U β` to `S ∩ U` agrees on `S ⊆ U`. -/
theorem shiftedMonotonize_inter_eq_of_subset (f : Finset E → ℝ) (β : ℝ) {U S : Finset E}
    (hSU : S ⊆ U) : shiftedMonotonize f U β (S ∩ U) = shiftedMonotonize f U β S := by
  rw [Finset.inter_eq_left.mpr hSU]

/-- Clamping `shiftedMonotonize f U β` to `S ∩ U` yields a globally submodular set function. -/
theorem isSubmodular_shiftedMonotonize_inter {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (U : Finset E) (β : ℝ) :
    TauCeti.IsSubmodular (fun S ↦ shiftedMonotonize f U β (S ∩ U)) :=
  (isSubmodular_shiftedMonotonize hf U β).comp_latticeHom (interLatticeHom U)

/-- When `f` is submodular and `β ≤ 0`, clamping `shiftedMonotonize f U β` to `S ∩ U` yields a
globally monotone set function. -/
theorem monotone_shiftedMonotonize_inter {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (U : Finset E) {β : ℝ} (hβ0 : β ≤ 0) :
    Monotone (fun S ↦ shiftedMonotonize f U β (S ∩ U)) :=
  fun _ _ hST ↦ monotoneOn_shiftedMonotonize hf hβ0
    (Finset.inter_subset_inter_right hST) Finset.inter_subset_right

end SingleSetMonotonize

/-! ### 2. Modular costs, distorted potentials, and single-set distorted greedy trajectories -/

section DistortedGreedyDefs
variable {E : Type*}

/-- Modular set cost `c(S) = ∑ e ∈ S, w₀ e`. -/
def modularCost (w₀ : E → ℝ) (S : Finset E) : ℝ := ∑ e ∈ S, w₀ e

/-- Definitional formula for `Optimization.modularCost`. -/
theorem modularCost_def (w₀ : E → ℝ) (S : Finset E) : modularCost w₀ S = ∑ e ∈ S, w₀ e := rfl

/-- Any modular cost vanishes on the empty set. -/
@[simp, grind =] theorem modularCost_empty (w₀ : E → ℝ) : modularCost w₀ ∅ = 0 := by
  simp [modularCost]

/-- The zero weight function induces identically zero modular cost. -/
@[simp, grind =] theorem modularCost_zero (S : Finset E) : modularCost (0 : E → ℝ) S = 0 := by
  simp [modularCost]

/-- Nonnegative element weights on `S` yield a nonnegative modular cost `modularCost w₀ S`. -/
theorem modularCost_nonneg {w₀ : E → ℝ} {S : Finset E} (hw : ∀ e ∈ S, 0 ≤ w₀ e) :
    0 ≤ modularCost w₀ S :=
  Finset.sum_nonneg fun e he ↦ hw e he

/-- Nonnegative element weights on `U` make `modularCost w₀` monotone on subsets of `U`. -/
theorem modularCost_mono_of_nonneg_on {w₀ : E → ℝ} {S T U : Finset E}
    (hw : ∀ e ∈ U, 0 ≤ w₀ e) (hST : S ⊆ T) (hTU : T ⊆ U) :
    modularCost w₀ S ≤ modularCost w₀ T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun e heT _ ↦ hw e (hTU heT)

/-- Globally nonnegative weights make `modularCost w₀` monotone with respect to `⊆`. -/
theorem modularCost_mono_of_nonneg {w₀ : E → ℝ} (hw : ∀ e, 0 ≤ w₀ e) {S T : Finset E}
    (hST : S ⊆ T) : modularCost w₀ S ≤ modularCost w₀ T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun e _ _ ↦ hw e

/-- Inserting `e ∉ S` adds `w₀ e` to `modularCost w₀ S`. -/
theorem modularCost_insert_of_notMem [DecidableEq E] (w₀ : E → ℝ) {e : E} {S : Finset E}
    (he : e ∉ S) : modularCost w₀ (insert e S) = modularCost w₀ S + w₀ e := by
  rw [modularCost_def, Finset.sum_insert he, modularCost_def, add_comm]

/-- **Distorted potential** `Φ_i(S) = (1 - 1 / m) ^ (m - i) * g S - modularCost w₀ S`. -/
noncomputable def distortedPotential (g : Finset E → ℝ) (w₀ : E → ℝ) (m i : ℕ)
    (S : Finset E) : ℝ :=
  (1 - 1 / (m : ℝ)) ^ (m - i) * g S - modularCost w₀ S

/-- Definitional formula for `Optimization.distortedPotential`. -/
theorem distortedPotential_def (g : Finset E → ℝ) (w₀ : E → ℝ) (m i : ℕ) (S : Finset E) :
    distortedPotential g w₀ m i S =
      (1 - 1 / (m : ℝ)) ^ (m - i) * g S - modularCost w₀ S := rfl

/-- At `i = 0`, `distortedPotential g w₀ m 0 S = (1 - 1 / m) ^ m * g S - modularCost w₀ S`. -/
@[simp, grind =] theorem distortedPotential_zero (g : Finset E → ℝ) (w₀ : E → ℝ) (m : ℕ)
    (S : Finset E) :
    distortedPotential g w₀ m 0 S = (1 - 1 / (m : ℝ)) ^ m * g S - modularCost w₀ S := by
  simp [distortedPotential]

/-- At `i = m`, `distortedPotential g w₀ m m S` recovers the undistorted objective
`g S - modularCost w₀ S`. -/
@[simp, grind =] theorem distortedPotential_self (g : Finset E → ℝ) (w₀ : E → ℝ) (m : ℕ)
    (S : Finset E) :
    distortedPotential g w₀ m m S = g S - modularCost w₀ S := by
  simp [distortedPotential]

variable [DecidableEq E]

/-- **Raw distorted marginal gain**
`δ_i(S, e) = (1 - 1 / m) ^ (m - (i + 1)) * marginalReturn g e S - w₀ e`. -/
noncomputable def distortedRawGain (g : Finset E → ℝ) (w₀ : E → ℝ) (m i : ℕ) (S : Finset E)
    (e : E) : ℝ :=
  (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * marginalReturn g e S - w₀ e

/-- Definitional formula for `Optimization.distortedRawGain`. -/
theorem distortedRawGain_def (g : Finset E → ℝ) (w₀ : E → ℝ) (m i : ℕ) (S : Finset E) (e : E) :
    distortedRawGain g w₀ m i S e =
      (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * marginalReturn g e S - w₀ e := rfl

/-- **Truncated distorted marginal gain** `Ψ_i(S, e) = max 0 (distortedRawGain g w₀ m i S e)`. -/
noncomputable def distortedGain (g : Finset E → ℝ) (w₀ : E → ℝ) (m i : ℕ) (S : Finset E)
    (e : E) : ℝ := max 0 (distortedRawGain g w₀ m i S e)

/-- Definitional formula for `Optimization.distortedGain`. -/
theorem distortedGain_def (g : Finset E → ℝ) (w₀ : E → ℝ) (m i : ℕ) (S : Finset E) (e : E) :
    distortedGain g w₀ m i S e = max 0 (distortedRawGain g w₀ m i S e) := rfl

/-- `distortedGain` is always nonnegative. -/
theorem distortedGain_nonneg (g : Finset E → ℝ) (w₀ : E → ℝ) (m i : ℕ) (S : Finset E) (e : E) :
    0 ≤ distortedGain g w₀ m i S e := le_max_left _ _

/-- `distortedGain` dominates `distortedRawGain`. -/
theorem distortedRawGain_le_distortedGain (g : Finset E → ℝ) (w₀ : E → ℝ) (m i : ℕ)
    (S : Finset E) (e : E) :
    distortedRawGain g w₀ m i S e ≤ distortedGain g w₀ m i S e := le_max_right _ _

/-- Step optimal truncated distorted gain `Ψ_i*(S)` over `U \ S`. -/
noncomputable def distortedBestGain (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S : Finset E) : ℝ :=
  if hne : (U \ S).Nonempty then
    let e := (Classical.choose
      (Finset.exists_max_image (U \ S).attach
        (fun x ↦ distortedRawGain g w₀ m i S x.val) hne.attach)).val
    max 0 (distortedRawGain g w₀ m i S e)
  else 0

/-- Definitional formula for `Optimization.distortedBestGain`. -/
theorem distortedBestGain_def (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S : Finset E) :
    distortedBestGain g w₀ U m i S =
      if hne : (U \ S).Nonempty then
        let e := (Classical.choose
          (Finset.exists_max_image (U \ S).attach
            (fun x ↦ distortedRawGain g w₀ m i S x.val) hne.attach)).val
        max 0 (distortedRawGain g w₀ m i S e)
      else 0 := rfl

/-- Single iteration of **distorted greedy** maximizing `distortedRawGain` over `U \ S` and
inserting the chosen element iff its raw distorted gain is strictly positive. -/
noncomputable def distortedGreedyStep (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S : Finset E) : Finset E :=
  if hne : (U \ S).Nonempty then
    let e := (Classical.choose
      (Finset.exists_max_image (U \ S).attach
        (fun x ↦ distortedRawGain g w₀ m i S x.val) hne.attach)).val
    if 0 < distortedRawGain g w₀ m i S e then insert e S else S
  else S

/-- Definitional formula for `Optimization.distortedGreedyStep`. -/
theorem distortedGreedyStep_def (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S : Finset E) :
    distortedGreedyStep g w₀ U m i S =
      if hne : (U \ S).Nonempty then
        let e := (Classical.choose
          (Finset.exists_max_image (U \ S).attach
            (fun x ↦ distortedRawGain g w₀ m i S x.val) hne.attach)).val
        if 0 < distortedRawGain g w₀ m i S e then insert e S else S
      else S := rfl

/-- Full-ground-set `argmax_{e ∈ U}` iteration (Harshaw, Feldman, Ward, and Karbasi, 2019). -/
noncomputable def distortedGreedyUnivStep (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S : Finset E) : Finset E :=
  if hU : U.Nonempty then
    let e := (Classical.choose
      (Finset.exists_max_image U.attach
        (fun x ↦ distortedRawGain g w₀ m i S x.val) hU.attach)).val
    if 0 < distortedRawGain g w₀ m i S e then insert e S else S
  else S

/-- Definitional formula for `Optimization.distortedGreedyUnivStep`. -/
theorem distortedGreedyUnivStep_def (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S : Finset E) :
    distortedGreedyUnivStep g w₀ U m i S =
      if hU : U.Nonempty then
        let e := (Classical.choose
          (Finset.exists_max_image U.attach
            (fun x ↦ distortedRawGain g w₀ m i S x.val) hU.attach)).val
        if 0 < distortedRawGain g w₀ m i S e then insert e S else S
      else S := rfl

/-- Iterated distorted greedy sequence starting from `∅`. -/
noncomputable def distortedGreedySeq (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    ℕ → Finset E
  | 0 => ∅
  | i + 1 => distortedGreedyStep g w₀ U m i (distortedGreedySeq g w₀ U m i)

@[simp, grind =] theorem distortedGreedySeq_zero (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E)
    (m : ℕ) : distortedGreedySeq g w₀ U m 0 = ∅ := rfl

@[simp, grind =] theorem distortedGreedySeq_succ (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E)
    (m i : ℕ) :
    distortedGreedySeq g w₀ U m (i + 1) =
      distortedGreedyStep g w₀ U m i (distortedGreedySeq g w₀ U m i) := rfl

/-- Final `m`-step output `S_m` of the **distorted greedy** algorithm. -/
noncomputable def distortedGreedySet (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    Finset E := distortedGreedySeq g w₀ U m m

/-- Definitional formula for `Optimization.distortedGreedySet`. -/
theorem distortedGreedySet_def (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    distortedGreedySet g w₀ U m = distortedGreedySeq g w₀ U m m := rfl

@[simp, grind =] theorem distortedGreedySet_zero (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) :
    distortedGreedySet g w₀ U 0 = ∅ := rfl

/-- Iterated full-`U` distorted greedy sequence starting from `∅`. -/
noncomputable def distortedGreedyUnivSeq (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    ℕ → Finset E
  | 0 => ∅
  | i + 1 => distortedGreedyUnivStep g w₀ U m i (distortedGreedyUnivSeq g w₀ U m i)

@[simp, grind =] theorem distortedGreedyUnivSeq_zero (g : Finset E → ℝ) (w₀ : E → ℝ)
    (U : Finset E) (m : ℕ) : distortedGreedyUnivSeq g w₀ U m 0 = ∅ := rfl

@[simp, grind =] theorem distortedGreedyUnivSeq_succ (g : Finset E → ℝ) (w₀ : E → ℝ)
    (U : Finset E) (m i : ℕ) :
    distortedGreedyUnivSeq g w₀ U m (i + 1) =
      distortedGreedyUnivStep g w₀ U m i (distortedGreedyUnivSeq g w₀ U m i) := rfl

/-- Final `m`-step output of the full-`U` distorted greedy sequence. -/
noncomputable def distortedGreedyUnivSet (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    Finset E := distortedGreedyUnivSeq g w₀ U m m

/-- Definitional formula for `Optimization.distortedGreedyUnivSet`. -/
theorem distortedGreedyUnivSet_def (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    distortedGreedyUnivSet g w₀ U m = distortedGreedyUnivSeq g w₀ U m m := rfl

@[simp, grind =] theorem distortedGreedyUnivSet_zero (g : Finset E → ℝ) (w₀ : E → ℝ)
    (U : Finset E) : distortedGreedyUnivSet g w₀ U 0 = ∅ := rfl

end DistortedGreedyDefs

/-! ### 3. Feasibility, full-`U` equivalence, potential recurrence, and approximation bounds -/

section DistortedGreedyBounds
variable {E : Type*} [DecidableEq E]

/-- Explicit characterization of the selected maximizer `e ∈ U \ S` when `(U \ S).Nonempty`. -/
theorem exists_mem_sdiff_distortedGreedyStep (g : Finset E → ℝ) (w₀ : E → ℝ) {U S : Finset E}
    (m i : ℕ) (hne : (U \ S).Nonempty) :
    ∃ e ∈ U \ S,
      (∀ x ∈ U \ S, distortedRawGain g w₀ m i S x ≤ distortedRawGain g w₀ m i S e) ∧
      distortedBestGain g w₀ U m i S = max 0 (distortedRawGain g w₀ m i S e) ∧
      distortedGreedyStep g w₀ U m i S =
        if 0 < distortedRawGain g w₀ m i S e then insert e S else S := by
  let hmax := Finset.exists_max_image (U \ S).attach
    (fun x ↦ distortedRawGain g w₀ m i S x.val) hne.attach
  let eSub := Classical.choose hmax
  refine ⟨eSub.val, eSub.property,
    fun x hx ↦ (Classical.choose_spec hmax).2 ⟨x, hx⟩ (Finset.mem_attach _ _), ?_, ?_⟩
  · simp [distortedBestGain, hne, eSub]
  · simp [distortedGreedyStep, hne, eSub]

/-- `distortedBestGain` is always nonnegative. -/
theorem distortedBestGain_nonneg (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S : Finset E) : 0 ≤ distortedBestGain g w₀ U m i S := by
  by_cases hne : (U \ S).Nonempty
  · obtain ⟨e, _, _, hbest, _⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ m i hne
    rw [hbest]; exact le_max_left _ _
  · simp [distortedBestGain, hne]

/-- Every candidate `e ∈ U \ S` has raw distorted gain bounded above by `distortedBestGain`. -/
theorem distortedRawGain_le_distortedBestGain (g : Finset E → ℝ) (w₀ : E → ℝ) {U S : Finset E}
    (m i : ℕ) {e : E} (he : e ∈ U \ S) :
    distortedRawGain g w₀ m i S e ≤ distortedBestGain g w₀ U m i S := by
  obtain ⟨e₀, _, hmax, hbest, _⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ m i ⟨e, he⟩
  rw [hbest]; exact (hmax e he).trans (le_max_right _ _)

/-- Every candidate `e ∈ U \ S` has truncated distorted gain bounded above by
`distortedBestGain`. -/
theorem distortedGain_le_distortedBestGain (g : Finset E → ℝ) (w₀ : E → ℝ) {U S : Finset E}
    (m i : ℕ) {e : E} (he : e ∈ U \ S) :
    distortedGain g w₀ m i S e ≤ distortedBestGain g w₀ U m i S :=
  max_le (distortedBestGain_nonneg g w₀ U m i S)
    (distortedRawGain_le_distortedBestGain g w₀ m i he)

/-- `distortedGreedyStep` is inflationary with respect to `⊆`. -/
theorem subset_distortedGreedyStep (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S : Finset E) : S ⊆ distortedGreedyStep g w₀ U m i S := by
  by_cases hne : (U \ S).Nonempty
  · obtain ⟨e, _, _, _, hstep⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ m i hne
    rw [hstep]; split_ifs <;> [exact Finset.subset_insert e S; exact Finset.Subset.rfl]
  · simp [distortedGreedyStep, hne]

/-- `distortedGreedyStep` preserves containment in `U`. -/
theorem distortedGreedyStep_subset_of_subset (g : Finset E → ℝ) (w₀ : E → ℝ) {U S : Finset E}
    (m i : ℕ) (hSU : S ⊆ U) : distortedGreedyStep g w₀ U m i S ⊆ U := by
  by_cases hne : (U \ S).Nonempty
  · obtain ⟨e, he, _, _, hstep⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ m i hne
    rw [hstep]; split_ifs <;> [exact Finset.insert_subset (Finset.sdiff_subset he) hSU; exact hSU]
  · simp [distortedGreedyStep, hne, hSU]

/-- Each step of `distortedGreedyStep` increases cardinality by at most `1`. -/
theorem card_distortedGreedyStep_le (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S : Finset E) : (distortedGreedyStep g w₀ U m i S).card ≤ S.card + 1 := by
  by_cases hne : (U \ S).Nonempty
  · obtain ⟨e, _, _, _, hstep⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ m i hne
    rw [hstep]; split_ifs <;> [exact Finset.card_insert_le e S; omega]
  · simp [distortedGreedyStep, hne]

/-- Every iterate `distortedGreedySeq g w₀ U m i` is contained in `U`. -/
theorem distortedGreedySeq_subset (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ) :
    distortedGreedySeq g w₀ U m i ⊆ U := by
  induction i with
  | zero => exact Finset.empty_subset U
  | succ i ih => exact distortedGreedyStep_subset_of_subset g w₀ m i ih

/-- The trajectory `i ↦ distortedGreedySeq g w₀ U m i` is monotone in `i`. -/
theorem distortedGreedySeq_mono (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    Monotone (distortedGreedySeq g w₀ U m) :=
  monotone_nat_of_le_succ fun i ↦ subset_distortedGreedyStep g w₀ U m i _

/-- Every iterate `distortedGreedySeq g w₀ U m i` has cardinality at most `i`. -/
theorem card_distortedGreedySeq_le (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ) :
    (distortedGreedySeq g w₀ U m i).card ≤ i := by
  induction i with
  | zero => simp
  | succ i ih => exact (card_distortedGreedyStep_le g w₀ U m i _).trans (Nat.add_le_add_right ih 1)

/-- `distortedGreedySet g w₀ U m` is a subset of `U`. -/
theorem distortedGreedySet_subset (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    distortedGreedySet g w₀ U m ⊆ U := distortedGreedySeq_subset g w₀ U m m

/-- `distortedGreedySet g w₀ U m` has cardinality at most `m`. -/
theorem card_distortedGreedySet_le (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    (distortedGreedySet g w₀ U m).card ≤ m := card_distortedGreedySeq_le g w₀ U m m

/-- Every iterate `distortedGreedyUnivSeq g w₀ U m i` is contained in `U`. -/
theorem distortedGreedyUnivSeq_subset (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ) :
    distortedGreedyUnivSeq g w₀ U m i ⊆ U := by
  induction i with
  | zero => exact Finset.empty_subset U
  | succ i ih =>
    rw [distortedGreedyUnivSeq_succ, distortedGreedyUnivStep_def]
    by_cases hU : U.Nonempty
    · simp only [hU, ↓reduceDIte]
      split_ifs
      · exact Finset.insert_subset (Classical.choose
          (Finset.exists_max_image U.attach
            (fun x ↦ distortedRawGain g w₀ m i (distortedGreedyUnivSeq g w₀ U m i) x.val)
            hU.attach)).property ih
      · exact ih
    · simp [hU, ih]

/-- Every iterate `distortedGreedyUnivSeq g w₀ U m i` has cardinality at most `i`. -/
theorem card_distortedGreedyUnivSeq_le (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ) :
    (distortedGreedyUnivSeq g w₀ U m i).card ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [distortedGreedyUnivSeq_succ, distortedGreedyUnivStep_def]
    by_cases hU : U.Nonempty
    · simp only [hU, ↓reduceDIte]
      split_ifs
      · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
      · omega
    · simp only [hU, ↓reduceDIte]; omega

/-- `distortedGreedyUnivSet g w₀ U m` is a subset of `U`. -/
theorem distortedGreedyUnivSet_subset (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    distortedGreedyUnivSet g w₀ U m ⊆ U := distortedGreedyUnivSeq_subset g w₀ U m m

/-- `distortedGreedyUnivSet g w₀ U m` has cardinality at most `m`. -/
theorem card_distortedGreedyUnivSet_le (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m : ℕ) :
    (distortedGreedyUnivSet g w₀ U m).card ≤ m := card_distortedGreedyUnivSeq_le g w₀ U m m

/-- Congruence of `distortedGreedyStep` when objectives agree on subsets of `U` and weights agree
on `U`. -/
theorem distortedGreedyStep_congr_of_subset {g₁ g₂ : Finset E → ℝ} {w₁ w₂ : E → ℝ}
    {U S : Finset E} (hg : ∀ ⦃T : Finset E⦄, T ⊆ U → g₁ T = g₂ T)
    (hw : ∀ e ∈ U, w₁ e = w₂ e) (m i : ℕ) (hSU : S ⊆ U) :
    distortedGreedyStep g₁ w₁ U m i S = distortedGreedyStep g₂ w₂ U m i S := by
  have hfun : ∀ x : {a // a ∈ U \ S},
      distortedRawGain g₁ w₁ m i S x.val = distortedRawGain g₂ w₂ m i S x.val := fun ⟨a, ha⟩ ↦ by
    have haU : a ∈ U := Finset.sdiff_subset ha
    simp only [distortedRawGain_def, marginalReturn_def,
      hg (Finset.insert_subset haU hSU), hg hSU, hw a haU]
  by_cases hne : (U \ S).Nonempty
  · simp only [distortedGreedyStep_def, hne, ↓reduceDIte]
    have hchoose : (Classical.choose (Finset.exists_max_image (U \ S).attach
          (fun x ↦ distortedRawGain g₁ w₁ m i S x.val) hne.attach)) =
        (Classical.choose (Finset.exists_max_image (U \ S).attach
          (fun x ↦ distortedRawGain g₂ w₂ m i S x.val) hne.attach)) := by
      congr 1; funext x; simp only [hfun]
    let x₂ := Classical.choose (Finset.exists_max_image (U \ S).attach
      (fun x ↦ distortedRawGain g₂ w₂ m i S x.val) hne.attach)
    rw [hchoose]
    change (if 0 < distortedRawGain g₁ w₁ m i S x₂.val then _ else _) = _
    rw [hfun x₂]
  · simp [distortedGreedyStep_def, hne]

/-- Congruence of `distortedGreedySet` when objectives agree on subsets of `U` and weights agree
on `U`. -/
theorem distortedGreedySet_congr_of_subset {g₁ g₂ : Finset E → ℝ} {w₁ w₂ : E → ℝ}
    {U : Finset E} (hg : ∀ ⦃T : Finset E⦄, T ⊆ U → g₁ T = g₂ T)
    (hw : ∀ e ∈ U, w₁ e = w₂ e) (m : ℕ) :
    distortedGreedySet g₁ w₁ U m = distortedGreedySet g₂ w₂ U m := by
  suffices hseq : ∀ i, distortedGreedySeq g₁ w₁ U m i = distortedGreedySeq g₂ w₂ U m i from hseq m
  intro i; induction i with
  | zero => rfl
  | succ i ih =>
    rw [distortedGreedySeq_succ, distortedGreedySeq_succ, ih]
    exact distortedGreedyStep_congr_of_subset hg hw m i (distortedGreedySeq_subset g₂ w₂ U m i)

/-- When weights are nonnegative on `U ∩ S`, maximizing truncated distorted gain over all of `U`
equals `distortedBestGain` over `U \ S` (since every `e ∈ S` satisfies
`marginalReturn g e S = 0` and hence `distortedRawGain = -w₀ e ≤ 0`). -/
theorem sup'_univ_distortedRawGain_max_zero_eq (g : Finset E → ℝ) {w₀ : E → ℝ}
    {U S : Finset E} (hU : U.Nonempty) (hw : ∀ e ∈ U ∩ S, 0 ≤ w₀ e) (m i : ℕ) :
    max 0 (U.sup' hU (distortedRawGain g w₀ m i S)) = distortedBestGain g w₀ U m i S := by
  have hmemS_le : ∀ e ∈ U, e ∈ S → distortedRawGain g w₀ m i S e ≤ 0 := fun e heU heS ↦ by
    simp only [distortedRawGain_def, marginalReturn_of_mem g heS, mul_zero, zero_sub]
    linarith [hw e (Finset.mem_inter.mpr ⟨heU, heS⟩)]
  by_cases hne : (U \ S).Nonempty
  · obtain ⟨e, he, hmax, hbest, _⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ m i hne
    rw [hbest]; apply le_antisymm
    · refine max_le (le_max_left _ _) (Finset.sup'_le hU _ fun x hxU ↦ ?_)
      by_cases hxS : x ∈ S
      · exact (hmemS_le x hxU hxS).trans (le_max_left _ _)
      · exact (hmax x (Finset.mem_sdiff.mpr ⟨hxU, hxS⟩)).trans (le_max_right _ _)
    · exact max_le (le_max_left _ _)
        ((Finset.le_sup' (f := distortedRawGain g w₀ m i S) (Finset.sdiff_subset he)).trans
          (le_max_right _ _))
  · simp only [distortedBestGain, hne, ↓reduceDIte, max_eq_left_iff]
    refine Finset.sup'_le hU _ fun x hxU ↦ ?_
    by_cases hxS : x ∈ S
    · exact hmemS_le x hxU hxS
    · exact absurd ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩ hne

/-- Relational distorted-greedy transition predicate capturing any tie-breaking choice among
maximizers of `distortedRawGain` on `U \ S`. -/
def IsDistortedGreedyStep (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S S' : Finset E) : Prop :=
  (S' = S ∧ distortedBestGain g w₀ U m i S = 0) ∨
    ∃ e ∈ U \ S,
      0 < distortedRawGain g w₀ m i S e ∧
      distortedBestGain g w₀ U m i S = distortedRawGain g w₀ m i S e ∧
      S' = insert e S

/-- Definitional equality for `Optimization.IsDistortedGreedyStep`. -/
theorem isDistortedGreedyStep_def (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E) (m i : ℕ)
    (S S' : Finset E) :
    IsDistortedGreedyStep g w₀ U m i S S' =
      ((S' = S ∧ distortedBestGain g w₀ U m i S = 0) ∨
        ∃ e ∈ U \ S,
          0 < distortedRawGain g w₀ m i S e ∧
          distortedBestGain g w₀ U m i S = distortedRawGain g w₀ m i S e ∧
          S' = insert e S) := rfl

/-- `distortedGreedyStep` always satisfies `IsDistortedGreedyStep`. -/
theorem isDistortedGreedyStep_distortedGreedyStep (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E)
    (m i : ℕ) (S : Finset E) :
    IsDistortedGreedyStep g w₀ U m i S (distortedGreedyStep g w₀ U m i S) := by
  by_cases hne : (U \ S).Nonempty
  · obtain ⟨e, he, _, hbest, hstep⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ m i hne
    rw [hstep]
    by_cases hpos : 0 < distortedRawGain g w₀ m i S e
    · simp only [hpos, ↓reduceIte]
      exact Or.inr ⟨e, he, hpos, hbest.trans (max_eq_right hpos.le), rfl⟩
    · simp only [hpos, ↓reduceIte]
      exact Or.inl ⟨rfl, hbest.trans (max_eq_left (not_lt.mp hpos))⟩
  · exact Or.inl ⟨by simp [distortedGreedyStep, hne], by simp [distortedBestGain, hne]⟩

/-- When weights are nonnegative on `U ∩ S`, the full-`U` `argmax` step `distortedGreedyUnivStep`
satisfies `IsDistortedGreedyStep`. -/
theorem isDistortedGreedyStep_distortedGreedyUnivStep (g : Finset E → ℝ) {w₀ : E → ℝ}
    {U S : Finset E} (hw : ∀ e ∈ U ∩ S, 0 ≤ w₀ e) (m i : ℕ) :
    IsDistortedGreedyStep g w₀ U m i S (distortedGreedyUnivStep g w₀ U m i S) := by
  by_cases hU : U.Nonempty
  · let hmax := Finset.exists_max_image U.attach
      (fun x ↦ distortedRawGain g w₀ m i S x.val) hU.attach
    let eSub := Classical.choose hmax
    have heU : eSub.val ∈ U := eSub.property
    have heMax : ∀ x ∈ U, distortedRawGain g w₀ m i S x ≤ distortedRawGain g w₀ m i S eSub.val :=
      fun x hx ↦ (Classical.choose_spec hmax).2 ⟨x, hx⟩ (Finset.mem_attach _ _)
    have hsup_eq : U.sup' hU (distortedRawGain g w₀ m i S) =
        distortedRawGain g w₀ m i S eSub.val :=
      le_antisymm (Finset.sup'_le hU _ heMax)
        (Finset.le_sup' (f := distortedRawGain g w₀ m i S) heU)
    have hbest_eq : distortedBestGain g w₀ U m i S =
        max 0 (distortedRawGain g w₀ m i S eSub.val) := by
      rw [← sup'_univ_distortedRawGain_max_zero_eq g hU hw m i, hsup_eq]
    have hstep : distortedGreedyUnivStep g w₀ U m i S =
        if 0 < distortedRawGain g w₀ m i S eSub.val then insert eSub.val S else S := by
      simp [distortedGreedyUnivStep, hU, eSub]
    rw [hstep]
    by_cases hpos : 0 < distortedRawGain g w₀ m i S eSub.val
    · have heNotS : eSub.val ∉ S := fun heS ↦ by
        simp only [distortedRawGain_def, marginalReturn_of_mem g heS, mul_zero, zero_sub] at hpos
        linarith [hw eSub.val (Finset.mem_inter.mpr ⟨heU, heS⟩)]
      simp only [hpos, ↓reduceIte]
      exact Or.inr ⟨eSub.val, Finset.mem_sdiff.mpr ⟨heU, heNotS⟩, hpos,
        hbest_eq.trans (max_eq_right hpos.le), rfl⟩
    · simp only [hpos, ↓reduceIte]
      exact Or.inl ⟨rfl, hbest_eq.trans (max_eq_left (not_lt.mp hpos))⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
    exact Or.inl ⟨by simp [distortedGreedyUnivStep], by simp [distortedBestGain]⟩

/-- When weights are nonnegative on `S`, `distortedGreedyUnivStep` satisfies
`IsDistortedGreedyStep`. -/
theorem isDistortedGreedyStep_distortedGreedyUnivStep_of_nonneg_on_set (g : Finset E → ℝ)
    {w₀ : E → ℝ} (U : Finset E) {S : Finset E} (hw : ∀ e ∈ S, 0 ≤ w₀ e) (m i : ℕ) :
    IsDistortedGreedyStep g w₀ U m i S (distortedGreedyUnivStep g w₀ U m i S) :=
  isDistortedGreedyStep_distortedGreedyUnivStep g
    (fun e he ↦ hw e (Finset.mem_inter.mp he).2) m i

/-- When weights are nonnegative on `S` and positive maximizers on `U \ S` are unique (or no
positive distorted gain exists), `distortedGreedyUnivStep` coincides with `distortedGreedyStep`. -/
theorem distortedGreedyUnivStep_eq_distortedGreedyStep_of_unique (g : Finset E → ℝ) {w₀ : E → ℝ}
    {U S : Finset E} (hw : ∀ e ∈ S, 0 ≤ w₀ e) (m i : ℕ)
    (huniq : ∀ e₁ ∈ U \ S, ∀ e₂ ∈ U \ S,
      0 < distortedRawGain g w₀ m i S e₁ →
      distortedRawGain g w₀ m i S e₁ = distortedRawGain g w₀ m i S e₂ → e₁ = e₂) :
    distortedGreedyUnivStep g w₀ U m i S = distortedGreedyStep g w₀ U m i S := by
  have h1 := isDistortedGreedyStep_distortedGreedyUnivStep_of_nonneg_on_set g U hw m i
  have h2 := isDistortedGreedyStep_distortedGreedyStep g w₀ U m i S
  rcases h1 with ⟨heq1, hbest0⟩ | ⟨e₁, he₁, hpos₁, hbest₁, heq1⟩
  · rcases h2 with ⟨heq2, _⟩ | ⟨e₂, _, hpos₂, hbest₂, _⟩
    · exact heq1.trans heq2.symm
    · linarith [hbest0.symm.trans hbest₂]
  · rcases h2 with ⟨_, hbest0⟩ | ⟨e₂, he₂, _, hbest₂, heq2⟩
    · linarith [hbest0.symm.trans hbest₁]
    · rw [heq1, heq2, huniq e₁ he₁ e₂ he₂ hpos₁ (hbest₁.symm.trans hbest₂)]

/-- Any transition satisfying `IsDistortedGreedyStep` preserves containment in `U`. -/
theorem IsDistortedGreedyStep.subset_of_subset {g : Finset E → ℝ} {w₀ : E → ℝ}
    {U S S' : Finset E} {m i : ℕ}
    (hstep : IsDistortedGreedyStep g w₀ U m i S S') (hSU : S ⊆ U) : S' ⊆ U := by
  rcases hstep with ⟨rfl, _⟩ | ⟨e, he, _, _, rfl⟩
  · exact hSU
  · exact Finset.insert_subset (Finset.sdiff_subset he) hSU

/-- **Potential step identity** for any transition satisfying `IsDistortedGreedyStep`. -/
theorem IsDistortedGreedyStep.potential_sub {g : Finset E → ℝ} {w₀ : E → ℝ}
    {U S S' : Finset E} {m i : ℕ}
    (hstep : IsDistortedGreedyStep g w₀ U m i S S') (hi : i < m) :
    distortedPotential g w₀ m (i + 1) S' - distortedPotential g w₀ m i S =
      distortedBestGain g w₀ U m i S +
        1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g S := by
  have hpow : (1 - 1 / (m : ℝ)) ^ (m - i) =
      (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (1 - 1 / (m : ℝ)) := by
    rw [show m - i = (m - (i + 1)) + 1 by omega, pow_succ]
  have halg : distortedPotential g w₀ m (i + 1) S' - distortedPotential g w₀ m i S =
      ((1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (g S' - g S) -
        (modularCost w₀ S' - modularCost w₀ S)) +
        1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g S := by
    simp only [distortedPotential_def, hpow]; ring
  rw [halg]
  rcases hstep with ⟨rfl, hbest⟩ | ⟨e, he, _, hbest, rfl⟩
  · rw [hbest]; ring
  · rw [hbest, modularCost_insert_of_notMem w₀ (Finset.mem_sdiff.mp he).2,
      distortedRawGain_def, marginalReturn_def]
    ring

/-- Single-step potential recurrence for `distortedGreedyStep` at iteration `i < m`. -/
theorem distortedPotential_step_sub (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E)
    {m i : ℕ} (hi : i < m) (S : Finset E) :
    distortedPotential g w₀ m (i + 1) (distortedGreedyStep g w₀ U m i S) -
        distortedPotential g w₀ m i S =
      distortedBestGain g w₀ U m i S +
        1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g S :=
  (isDistortedGreedyStep_distortedGreedyStep g w₀ U m i S).potential_sub hi

/-- **Potential Step Identity**: along `distortedGreedySeq`, for every `i < m`,
`Φ_{i+1}(S_{i+1}) - Φ_i(S_i) = Ψ_i*(S_i) + (1 / m) * (1 - 1 / m) ^ (m - (i + 1)) * g(S_i)`. -/
theorem distortedPotential_succ_sub (g : Finset E → ℝ) (w₀ : E → ℝ) (U : Finset E)
    {m i : ℕ} (hi : i < m) :
    distortedPotential g w₀ m (i + 1) (distortedGreedySeq g w₀ U m (i + 1)) -
        distortedPotential g w₀ m i (distortedGreedySeq g w₀ U m i) =
      distortedBestGain g w₀ U m i (distortedGreedySeq g w₀ U m i) +
        1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) *
          g (distortedGreedySeq g w₀ U m i) :=
  distortedPotential_step_sub g w₀ U hi _

/-- **Multi-element submodular exchange bound** on subsets of `U`: if `g` is submodular and
monotone on subsets of `U`, then for any `S ⊆ U` and `OPT ⊆ U`,
`g OPT - g S ≤ ∑ e ∈ OPT \ S, marginalReturn g e S`. -/
theorem submodular_sub_le_sum_marginalReturn_sdiff {g : Finset E → ℝ}
    (hg : TauCeti.IsSubmodular g) {U S OPT : Finset E}
    (hmono : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ⊆ U → g A ≤ g B)
    (hSU : S ⊆ U) (hOPTU : OPT ⊆ U) :
    g OPT - g S ≤ ∑ e ∈ OPT \ S, marginalReturn g e S := by
  have hle : g OPT ≤ g (S ∪ OPT) :=
    hmono Finset.subset_union_right (Finset.union_subset hSU hOPTU)
  have hsub :=
    submodular_le_sum_singleton (contractSetFn_empty_right g S) (hg.contractSetFn S) (OPT \ S)
  have hunion : (OPT \ S) ∪ S = S ∪ OPT := by
    rw [Finset.sdiff_union_self_eq_union, Finset.union_comm]
  rw [contractSetFn_def, hunion] at hsub
  have hsum : ∑ e ∈ OPT \ S, contractSetFn g S {e} = ∑ e ∈ OPT \ S, marginalReturn g e S :=
    Finset.sum_congr rfl fun e _ ↦ by rw [contractSetFn_def, Finset.singleton_union]; rfl
  linarith

/-- Global monotonicity form of `submodular_sub_le_sum_marginalReturn_sdiff`: for monotone
submodular `g : Finset E → ℝ`, `g OPT - g S ≤ ∑ e ∈ OPT \ S, marginalReturn g e S`. -/
theorem submodular_sub_le_sum_marginalReturn {g : Finset E → ℝ}
    (hg : TauCeti.IsSubmodular g) (hmono : Monotone g) (S OPT : Finset E) :
    g OPT - g S ≤ ∑ e ∈ OPT \ S, marginalReturn g e S :=
  submodular_sub_le_sum_marginalReturn_sdiff (U := S ∪ OPT) hg (fun _ _ hAB _ ↦ hmono hAB)
    Finset.subset_union_left Finset.subset_union_right

/-- Step-gain lower bound from any `S ⊆ U` against any `OPT ⊆ U` with `OPT.card ≤ m` at `i < m`
under monotonicity of `g` on subsets of `U`. -/
theorem le_distortedBestGain_of_subset {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    {U S OPT : Finset E} (hmono : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ⊆ U → g A ≤ g B)
    {w₀ : E → ℝ} (hw : ∀ e ∈ U, 0 ≤ w₀ e) {m i : ℕ} (hi : i < m)
    (hSU : S ⊆ U) (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    1 / (m : ℝ) *
        ((1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (g OPT - g S) - modularCost w₀ OPT) ≤
      distortedBestGain g w₀ U m i S := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hbase_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hm1
  have hpow_nn : 0 ≤ (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) := pow_nonneg hbase_nn _
  have hdiff_sub : OPT \ S ⊆ U \ S := Finset.sdiff_subset_sdiff hOPTU Finset.Subset.rfl
  have hdiff_card : (OPT \ S).card ≤ m := (Finset.card_le_card Finset.sdiff_subset).trans hcard
  have hsum_le_best :
      ∑ e ∈ OPT \ S, distortedRawGain g w₀ m i S e ≤
        (m : ℝ) * distortedBestGain g w₀ U m i S := by
    calc
      ∑ e ∈ OPT \ S, distortedRawGain g w₀ m i S e
        ≤ ∑ _e ∈ OPT \ S, distortedBestGain g w₀ U m i S :=
          Finset.sum_le_sum fun e he ↦
            distortedRawGain_le_distortedBestGain g w₀ m i (hdiff_sub he)
      _ = ((OPT \ S).card : ℝ) * distortedBestGain g w₀ U m i S := by simp
      _ ≤ (m : ℝ) * distortedBestGain g w₀ U m i S :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff_card)
            (distortedBestGain_nonneg g w₀ U m i S)
  have hsum_expand :
      ∑ e ∈ OPT \ S, distortedRawGain g w₀ m i S e =
        (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (∑ e ∈ OPT \ S, marginalReturn g e S) -
          ∑ e ∈ OPT \ S, w₀ e := by
    simp only [distortedRawGain_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hexch :
      (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (g OPT - g S) ≤
        (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (∑ e ∈ OPT \ S, marginalReturn g e S) :=
    mul_le_mul_of_nonneg_left
      (submodular_sub_le_sum_marginalReturn_sdiff hg hmono hSU hOPTU) hpow_nn
  have hw_le : ∑ e ∈ OPT \ S, w₀ e ≤ modularCost w₀ OPT := by
    rw [modularCost_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun e heOPT _ ↦ hw e (hOPTU heOPT)
  have hm_mul : (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (g OPT - g S) - modularCost w₀ OPT ≤
      (m : ℝ) * distortedBestGain g w₀ U m i S := by linarith
  calc
    1 / (m : ℝ) * ((1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (g OPT - g S) - modularCost w₀ OPT)
      ≤ 1 / (m : ℝ) * ((m : ℝ) * distortedBestGain g w₀ U m i S) :=
        mul_le_mul_of_nonneg_left hm_mul (by positivity)
    _ = distortedBestGain g w₀ U m i S := by field_simp [hm_pos.ne']

/-- **Step Gain Lower Bound** along `distortedGreedySeq`: for monotone submodular `g`, nonnegative
weights on `U`, `i < m`, and `OPT ⊆ U` with `OPT.card ≤ m`,
`Ψ_i*(S_i) ≥ (1 / m) * ((1 - 1 / m) ^ (m - (i + 1)) * (g OPT - g S_i) - modularCost w₀ OPT)`. -/
theorem le_distortedBestGain {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g) (hmono : Monotone g)
    {w₀ : E → ℝ} {U OPT : Finset E} (hw : ∀ e ∈ U, 0 ≤ w₀ e) {m i : ℕ} (hi : i < m)
    (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    1 / (m : ℝ) *
        ((1 - 1 / (m : ℝ)) ^ (m - (i + 1)) *
          (g OPT - g (distortedGreedySeq g w₀ U m i)) - modularCost w₀ OPT) ≤
      distortedBestGain g w₀ U m i (distortedGreedySeq g w₀ U m i) :=
  le_distortedBestGain_of_subset hg (fun _ _ hAB _ ↦ hmono hAB) hw hi
    (distortedGreedySeq_subset g w₀ U m i) hOPTU hcard

/-- Potential increment lower bound combining the step identity and step-gain bound at `i < m`. -/
theorem distortedPotential_succ_sub_ge {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    (hmono : Monotone g) {w₀ : E → ℝ} {U OPT : Finset E} (hw : ∀ e ∈ U, 0 ≤ w₀ e)
    {m i : ℕ} (hi : i < m) (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g OPT -
        1 / (m : ℝ) * modularCost w₀ OPT ≤
      distortedPotential g w₀ m (i + 1) (distortedGreedySeq g w₀ U m (i + 1)) -
        distortedPotential g w₀ m i (distortedGreedySeq g w₀ U m i) := by
  linarith [distortedPotential_succ_sub g w₀ U hi,
    le_distortedBestGain hg hmono hw hi hOPTU hcard]

private lemma sum_distorted_weights (m : ℕ) :
    ∑ i ∈ Finset.range m, 1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) =
      1 - (1 - 1 / (m : ℝ)) ^ m := by
  have hrefl : ∑ i ∈ Finset.range m, (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) =
      ∑ i ∈ Finset.range m, (1 - 1 / (m : ℝ)) ^ i := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [show m - (i + 1) = m - 1 - i by omega]]
    exact Finset.sum_range_reflect (fun r ↦ (1 - 1 / (m : ℝ)) ^ r) m
  rw [← Finset.mul_sum, hrefl]
  linarith [geom_sum_mul (1 - 1 / (m : ℝ)) m]

private lemma distorted_greedy_bound_raw_of_seq {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    {U OPT : Finset E} (hmono : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ⊆ U → g A ≤ g B)
    {w₀ : E → ℝ} (hw : ∀ e ∈ U, 0 ≤ w₀ e) {m : ℕ} (hm : 1 ≤ m) {seq : ℕ → Finset E}
    (h0 : seq 0 = ∅) (hstep : ∀ i < m, IsDistortedGreedyStep g w₀ U m i (seq i) (seq (i + 1)))
    (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - modularCost w₀ OPT ≤
      g (seq m) - modularCost w₀ (seq m) - (1 - 1 / (m : ℝ)) ^ m * g ∅ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hsubU : ∀ i ≤ m, seq i ⊆ U := fun i ↦ by
    induction i with
    | zero => intro _; rw [h0]; exact Finset.empty_subset U
    | succ i ih =>
      intro hi; exact (hstep i (Nat.lt_of_succ_le hi)).subset_of_subset (ih (by omega))
  have htel : ∑ i ∈ Finset.range m,
      (distortedPotential g w₀ m (i + 1) (seq (i + 1)) -
        distortedPotential g w₀ m i (seq i)) =
      g (seq m) - modularCost w₀ (seq m) - (1 - 1 / (m : ℝ)) ^ m * g ∅ := by
    rw [Finset.sum_range_sub (fun i ↦ distortedPotential g w₀ m i (seq i)) m, h0]; simp
  have hsum_lb : ∑ i ∈ Finset.range m,
      (1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g OPT -
        1 / (m : ℝ) * modularCost w₀ OPT) ≤
      ∑ i ∈ Finset.range m,
        (distortedPotential g w₀ m (i + 1) (seq (i + 1)) -
          distortedPotential g w₀ m i (seq i)) :=
    Finset.sum_le_sum fun i hi ↦ by
      have him := Finset.mem_range.mp hi
      linarith [(hstep i him).potential_sub him,
        le_distortedBestGain_of_subset hg hmono hw him (hsubU i him.le) hOPTU hcard]
  have hlhs : ∑ i ∈ Finset.range m,
      (1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g OPT -
        1 / (m : ℝ) * modularCost w₀ OPT) =
      (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - modularCost w₀ OPT := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_distorted_weights m,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hm_ne]
  linarith

private lemma one_sub_div_pow_mul_nonneg {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 - 1 / (m : ℝ)) ^ m * x := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hbase_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hm
  exact mul_nonneg (pow_nonneg hbase_nn m) hx

private lemma distorted_greedy_bound_poly_of_subset {g : Finset E → ℝ}
    (hg : TauCeti.IsSubmodular g) {U OPT : Finset E}
    (hmono : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ⊆ U → g A ≤ g B) (hg0 : 0 ≤ g ∅)
    {w₀ : E → ℝ} (hw : ∀ e ∈ U, 0 ≤ w₀ e) {m : ℕ} (hm : 1 ≤ m) (hOPTU : OPT ⊆ U)
    (hcard : OPT.card ≤ m) :
    (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - modularCost w₀ OPT ≤
      g (distortedGreedySet g w₀ U m) - modularCost w₀ (distortedGreedySet g w₀ U m) := by
  have hraw := distorted_greedy_bound_raw_of_seq hg hmono hw hm
    (seq := distortedGreedySeq g w₀ U m) rfl
    (fun i _ ↦ isDistortedGreedyStep_distortedGreedyStep g w₀ U m i _) hOPTU hcard
  rw [← distortedGreedySet_def] at hraw
  linarith [one_sub_div_pow_mul_nonneg hm hg0]

/-- **Raw Distorted Greedy Bound** (`1 ≤ m`, no sign assumption on `g ∅`):
`(1 - (1 - 1 / m) ^ m) * g OPT - c(OPT) ≤ g S_m - c(S_m) - (1 - 1 / m) ^ m * g ∅`. -/
theorem distorted_greedy_bound_raw {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    (hmono : Monotone g) {w₀ : E → ℝ} {U OPT : Finset E} (hw : ∀ e ∈ U, 0 ≤ w₀ e)
    {m : ℕ} (hm : 1 ≤ m) (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - modularCost w₀ OPT ≤
      g (distortedGreedySet g w₀ U m) - modularCost w₀ (distortedGreedySet g w₀ U m) -
        (1 - 1 / (m : ℝ)) ^ m * g ∅ :=
  distorted_greedy_bound_raw_of_seq hg (fun _ _ hAB _ ↦ hmono hAB) hw hm
    (seq := distortedGreedySeq g w₀ U m) rfl
    (fun i _ ↦ isDistortedGreedyStep_distortedGreedyStep g w₀ U m i _) hOPTU hcard

/-- **Polynomial Distorted Greedy Bound** (`1 ≤ m`, `0 ≤ g ∅`):
`(1 - (1 - 1 / m) ^ m) * g OPT - c(OPT) ≤ g S_m - c(S_m)`. -/
theorem distorted_greedy_bound_poly {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    (hmono : Monotone g) (hg0 : 0 ≤ g ∅) {w₀ : E → ℝ} {U OPT : Finset E}
    (hw : ∀ e ∈ U, 0 ≤ w₀ e) {m : ℕ} (hm : 1 ≤ m) (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - modularCost w₀ OPT ≤
      g (distortedGreedySet g w₀ U m) - modularCost w₀ (distortedGreedySet g w₀ U m) :=
  distorted_greedy_bound_poly_of_subset hg (fun _ _ hAB _ ↦ hmono hAB) hg0 hw hm hOPTU hcard

/-- Constrained **Distorted Greedy `(1 - e^{-1})` Guarantee** (valid for all `m : ℕ`, requiring
monotonicity of `g` only on subsets of `U`). -/
theorem distorted_greedy_bound_of_subset {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    {U OPT : Finset E} (hmono : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ⊆ U → g A ≤ g B)
    (hg0 : 0 ≤ g ∅) {w₀ : E → ℝ} (hw : ∀ e ∈ U, 0 ≤ w₀ e) (m : ℕ) (hOPTU : OPT ⊆ U)
    (hcard : OPT.card ≤ m) :
    (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤
      g (distortedGreedySet g w₀ U m) - modularCost w₀ (distortedGreedySet g w₀ U m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
    simp only [distortedGreedySet_zero, modularCost_empty, sub_zero]
    nlinarith [Real.exp_pos (-1)]
  · have hpoly := distorted_greedy_bound_poly_of_subset hg hmono hg0 hw hm hOPTU hcard
    have hOPT_nn : 0 ≤ g OPT := hg0.trans (hmono (Finset.empty_subset OPT) hOPTU)
    have hexp : (1 - 1 / (m : ℝ)) ^ m ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hm)
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) hOPT_nn) _).trans hpoly

/-- **Distorted Greedy `(1 - e^{-1})` Guarantee** (Harshaw, Feldman, Ward, and Karbasi, 2019,
valid for all `m : ℕ`). -/
theorem distorted_greedy_bound {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    (hmono : Monotone g) (hg0 : 0 ≤ g ∅) {w₀ : E → ℝ} {U OPT : Finset E}
    (hw : ∀ e ∈ U, 0 ≤ w₀ e) (m : ℕ) (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤
      g (distortedGreedySet g w₀ U m) - modularCost w₀ (distortedGreedySet g w₀ U m) :=
  distorted_greedy_bound_of_subset hg (fun _ _ hAB _ ↦ hmono hAB) hg0 hw m hOPTU hcard

/-- Supremum form of `distorted_greedy_bound` over `{S ∈ U.powerset | S.card ≤ m}`. -/
theorem distorted_greedy_bound_sup' {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    (hmono : Monotone g) (hg0 : 0 ≤ g ∅) {w₀ : E → ℝ} {U : Finset E}
    (hw : ∀ e ∈ U, 0 ≤ w₀ e) (m : ℕ) :
    let feas := U.powerset.filter (fun S ↦ S.card ≤ m)
    have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, by simp⟩⟩
    feas.sup' hne (fun OPT ↦ (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT) ≤
      g (distortedGreedySet g w₀ U m) - modularCost w₀ (distortedGreedySet g w₀ U m) := by
  intro feas hne; refine Finset.sup'_le hne _ fun OPT hOPT ↦ ?_
  rcases Finset.mem_filter.mp hOPT with ⟨hpow, hcard⟩
  exact distorted_greedy_bound hg hmono hg0 hw m (Finset.mem_powerset.mp hpow) hcard

/-- Polynomial bound (`1 ≤ m`) for the full-`U` `argmax` variant `distortedGreedyUnivSet`. -/
theorem distorted_greedy_univ_bound_poly {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    (hmono : Monotone g) (hg0 : 0 ≤ g ∅) {w₀ : E → ℝ} {U OPT : Finset E}
    (hw : ∀ e ∈ U, 0 ≤ w₀ e) {m : ℕ} (hm : 1 ≤ m) (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - modularCost w₀ OPT ≤
      g (distortedGreedyUnivSet g w₀ U m) - modularCost w₀ (distortedGreedyUnivSet g w₀ U m) := by
  have hraw := distorted_greedy_bound_raw_of_seq hg (fun _ _ hAB _ ↦ hmono hAB) hw hm
    (seq := distortedGreedyUnivSeq g w₀ U m) rfl
    (fun i _ ↦ isDistortedGreedyStep_distortedGreedyUnivStep g
      (fun e he ↦ hw e (Finset.mem_inter.mp he).1) m i) hOPTU hcard
  rw [← distortedGreedyUnivSet_def] at hraw
  linarith [one_sub_div_pow_mul_nonneg hm hg0]

/-- Full-`U` `argmax` variant (`distortedGreedyUnivSet`) enjoys the `(1 - e^{-1})` bound for all
`m : ℕ`. -/
theorem distorted_greedy_univ_bound {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    (hmono : Monotone g) (hg0 : 0 ≤ g ∅) {w₀ : E → ℝ} {U OPT : Finset E}
    (hw : ∀ e ∈ U, 0 ≤ w₀ e) (m : ℕ) (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤
      g (distortedGreedyUnivSet g w₀ U m) - modularCost w₀ (distortedGreedyUnivSet g w₀ U m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
    simp only [distortedGreedyUnivSet_zero, modularCost_empty, sub_zero]
    nlinarith [Real.exp_pos (-1)]
  · have hpoly := distorted_greedy_univ_bound_poly hg hmono hg0 hw hm hOPTU hcard
    have hOPT_nn : 0 ≤ g OPT := hg0.trans (hmono (Finset.empty_subset OPT))
    have hexp : (1 - 1 / (m : ℝ)) ^ m ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hm)
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) hOPT_nn) _).trans hpoly

/-- **Baseline-Shifted Polynomial Zero-Cost Bound** (`w₀ = 0`, `1 ≤ m`, no sign assumption on
`g ∅`). -/
theorem distorted_greedy_bound_zero_cost_shifted_poly {g : Finset E → ℝ}
    (hg : TauCeti.IsSubmodular g) (hmono : Monotone g) {U OPT : Finset E} {m : ℕ} (hm : 1 ≤ m)
    (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    (1 - (1 - 1 / (m : ℝ)) ^ m) * (g OPT - g ∅) ≤ g (distortedGreedySet g 0 U m) - g ∅ := by
  have hraw := distorted_greedy_bound_raw hg hmono (w₀ := 0) (fun _ _ ↦ le_rfl) hm hOPTU hcard
  simp only [modularCost_zero, sub_zero] at hraw
  linarith

/-- **Baseline-Shifted Zero-Cost `(1 - e^{-1})` Bound** (`w₀ = 0`, all `m : ℕ`, no sign assumption
on `g ∅`). -/
theorem distorted_greedy_bound_zero_cost_shifted {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g)
    (hmono : Monotone g) {U OPT : Finset E} (m : ℕ) (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    (1 - Real.exp (-1)) * (g OPT - g ∅) ≤ g (distortedGreedySet g 0 U m) - g ∅ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]; simp
  · have hpoly := distorted_greedy_bound_zero_cost_shifted_poly hg hmono hm hOPTU hcard
    have hexp : (1 - 1 / (m : ℝ)) ^ m ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hm)
    exact (mul_le_mul_of_nonneg_right (by linarith)
      (sub_nonneg.mpr (hmono (Finset.empty_subset OPT)))).trans hpoly

/-- Polynomial (`1 ≤ m`) positive-part monotonized distorted greedy guarantee for non-monotone
submodular `f : Finset E → ℝ` with `0 ≤ f ∅`. -/
theorem posPartMonotonize_distorted_greedy_bound_poly {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) (hf0 : 0 ≤ f ∅) {U OPT : Finset E} {m : ℕ} (hm : 1 ≤ m)
    (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    let g := posPartMonotonize f U
    let w₀ := posPartMonotonizeWeight f U
    let S_m := distortedGreedySet g w₀ U m
    S_m ⊆ U ∧ S_m.card ≤ m ∧
      (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - modularCost w₀ OPT ≤ f S_m := by
  intro g w₀ S_m
  refine ⟨distortedGreedySet_subset g w₀ U m, card_distortedGreedySet_le g w₀ U m, ?_⟩
  have hpoly := distorted_greedy_bound_poly_of_subset (isSubmodular_posPartMonotonize hf U)
    (fun _ _ hAB hBU ↦ monotoneOn_posPartMonotonize hf hAB hBU)
    (by simpa [g] using hf0) (fun e _ ↦ posPartMonotonizeWeight_nonneg f U e) hm hOPTU hcard
  have hrec : g S_m - modularCost w₀ S_m = f S_m := by
    simpa only [g, w₀, modularCost_def] using posPartMonotonize_sub_sum_eq f U S_m
  rwa [hrec] at hpoly

/-- **Positive-Part Monotonized Distorted Greedy Guarantee**: for any (not necessarily monotone)
submodular `f : Finset E → ℝ` with `0 ≤ f ∅`, running `distortedGreedySet` on
`g = posPartMonotonize f U` and `w₀ = posPartMonotonizeWeight f U` outputs `S_m ⊆ U` with
`S_m.card ≤ m` and `(1 - Real.exp (-1)) * posPartMonotonize f U OPT - modularCost w₀ OPT ≤ f S_m`
for every `OPT ⊆ U` with `OPT.card ≤ m`. -/
theorem posPartMonotonize_distorted_greedy_bound {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (hf0 : 0 ≤ f ∅) {U OPT : Finset E} (m : ℕ) (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    let g := posPartMonotonize f U
    let w₀ := posPartMonotonizeWeight f U
    let S_m := distortedGreedySet g w₀ U m
    S_m ⊆ U ∧ S_m.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤ f S_m := by
  intro g w₀ S_m
  refine ⟨distortedGreedySet_subset g w₀ U m, card_distortedGreedySet_le g w₀ U m, ?_⟩
  have hbound := distorted_greedy_bound_of_subset (isSubmodular_posPartMonotonize hf U)
    (fun _ _ hAB hBU ↦ monotoneOn_posPartMonotonize hf hAB hBU)
    (by simpa [g] using hf0) (fun e _ ↦ posPartMonotonizeWeight_nonneg f U e) m hOPTU hcard
  have hrec : g S_m - modularCost w₀ S_m = f S_m := by
    simpa only [g, w₀, modularCost_def] using posPartMonotonize_sub_sum_eq f U S_m
  rwa [hrec] at hbound

/-- Polynomial (`1 ≤ m`) per-element shifted monotonized distorted greedy guarantee for
non-monotone submodular `f : Finset E → ℝ` with `0 ≤ f ∅`, `β ≤ 0`, and
`∀ e ∈ U, β ≤ f (U.erase e) - f U`. -/
theorem shiftedMonotonize_distorted_greedy_bound_poly {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) (hf0 : 0 ≤ f ∅) {U OPT : Finset E} {β : ℝ} (hβ0 : β ≤ 0)
    (hβ : ∀ e ∈ U, β ≤ f (U.erase e) - f U) {m : ℕ} (hm : 1 ≤ m)
    (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    let g := shiftedMonotonize f U β
    let w₀ := shiftedMonotonizeWeight f U β
    let S_m := distortedGreedySet g w₀ U m
    S_m ⊆ U ∧ S_m.card ≤ m ∧
      (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - modularCost w₀ OPT ≤ f S_m := by
  intro g w₀ S_m
  refine ⟨distortedGreedySet_subset g w₀ U m, card_distortedGreedySet_le g w₀ U m, ?_⟩
  have hpoly := distorted_greedy_bound_poly_of_subset (isSubmodular_shiftedMonotonize hf U β)
    (fun _ _ hAB hBU ↦ monotoneOn_shiftedMonotonize hf hβ0 hAB hBU)
    (by simpa [g] using hf0) (fun _ he ↦ shiftedMonotonizeWeight_nonneg hβ he) hm hOPTU hcard
  have hrec : g S_m - modularCost w₀ S_m = f S_m := by
    simpa only [g, w₀, modularCost_def] using shiftedMonotonize_sub_sum_eq f U β S_m
  rwa [hrec] at hpoly

/-- **Per-Element Shifted Monotonized Distorted Greedy Guarantee**: for any submodular
`f : Finset E → ℝ` with `0 ≤ f ∅` and shift parameter `β ≤ 0` satisfying
`∀ e ∈ U, β ≤ f (U.erase e) - f U`, running `distortedGreedySet` on `g = shiftedMonotonize f U β`
and `w₀ = shiftedMonotonizeWeight f U β` outputs `S_m ⊆ U` with `S_m.card ≤ m` and
`(1 - Real.exp (-1)) * shiftedMonotonize f U β OPT - modularCost w₀ OPT ≤ f S_m` for every
`OPT ⊆ U` with `OPT.card ≤ m`. -/
theorem shiftedMonotonize_distorted_greedy_bound {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (hf0 : 0 ≤ f ∅) {U OPT : Finset E} {β : ℝ} (hβ0 : β ≤ 0)
    (hβ : ∀ e ∈ U, β ≤ f (U.erase e) - f U) (m : ℕ) (hOPTU : OPT ⊆ U) (hcard : OPT.card ≤ m) :
    let g := shiftedMonotonize f U β
    let w₀ := shiftedMonotonizeWeight f U β
    let S_m := distortedGreedySet g w₀ U m
    S_m ⊆ U ∧ S_m.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤ f S_m := by
  intro g w₀ S_m
  refine ⟨distortedGreedySet_subset g w₀ U m, card_distortedGreedySet_le g w₀ U m, ?_⟩
  have hbound := distorted_greedy_bound_of_subset (isSubmodular_shiftedMonotonize hf U β)
    (fun _ _ hAB hBU ↦ monotoneOn_shiftedMonotonize hf hβ0 hAB hBU)
    (by simpa [g] using hf0) (fun _ he ↦ shiftedMonotonizeWeight_nonneg hβ he) m hOPTU hcard
  have hrec : g S_m - modularCost w₀ S_m = f S_m := by
    simpa only [g, w₀, modularCost_def] using shiftedMonotonize_sub_sum_eq f U β S_m
  rwa [hrec] at hbound

end DistortedGreedyBounds

/-! ### 4. Concrete `Fin 2` non-monotone benchmark -/

section BenchmarkFinTwo

private def distortedBenchCutFinTwo (S : Finset (Fin 2)) : ℝ :=
  if S = {0} then 2 else if S = {1} then 1 else 0

private lemma isSubmodular_distortedBenchCutFinTwo :
    TauCeti.IsSubmodular distortedBenchCutFinTwo := by
  rw [TauCeti.isSubmodular_def]; intro A B
  change distortedBenchCutFinTwo (A ∪ B) + distortedBenchCutFinTwo (A ∩ B) ≤
    distortedBenchCutFinTwo A + distortedBenchCutFinTwo B
  by_cases hAB : A ⊆ B
  · rw [Finset.union_eq_right.mpr hAB, Finset.inter_eq_left.mpr hAB, add_comm]
  · by_cases hBA : B ⊆ A
    · rw [Finset.union_eq_left.mpr hBA, Finset.inter_eq_right.mpr hBA]
    · obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.mp hAB
      obtain ⟨y, hyB, hyA⟩ := Finset.not_subset.mp hBA
      have hunion : A ∪ B = Finset.univ := by
        ext z; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
      have hinter : A ∩ B = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        rintro ⟨hzA, hzB⟩; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
      have hu0 : distortedBenchCutFinTwo Finset.univ = 0 := by
        have h0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
        have h1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
        simp [distortedBenchCutFinTwo, h0, h1]
      have hi0 : distortedBenchCutFinTwo ∅ = 0 := by
        have h0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
        have h1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
        simp [distortedBenchCutFinTwo, h0, h1]
      have hAnn : 0 ≤ distortedBenchCutFinTwo A := by
        dsimp [distortedBenchCutFinTwo]; split_ifs <;> norm_num
      have hBnn : 0 ≤ distortedBenchCutFinTwo B := by
        dsimp [distortedBenchCutFinTwo]; split_ifs <;> norm_num
      rw [hunion, hinter, hu0, hi0]; linarith

private lemma not_monotone_distortedBenchCutFinTwo : ¬ Monotone distortedBenchCutFinTwo := by
  intro hmono
  have h := hmono (Finset.subset_univ ({0} : Finset (Fin 2)))
  have hu0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
  have hu1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
  simp only [distortedBenchCutFinTwo, ↓reduceIte, hu0, hu1] at h
  norm_num at h

/-- **Non-monotone `Fin 2` distorted greedy benchmark**: there exists a nonnegative, normalized,
non-monotone submodular function `f : Finset (Fin 2) → ℝ` such that under budget `m = 2`,
positive-part monotonization coupled with `distortedGreedySet` selects `{0}`, attains the exact
powerset maximum `f {0} = 2`, and strictly outperforms full selection `f Finset.univ = 0`. -/
theorem exists_nonmonotone_posPartMonotonize_distortedGreedy_optimal :
    ∃ f : Finset (Fin 2) → ℝ,
      TauCeti.IsSubmodular f ∧
      ¬ Monotone f ∧
      f ∅ = 0 ∧
      (∀ A ⊆ (Finset.univ : Finset (Fin 2)), 0 ≤ f A) ∧
      let U : Finset (Fin 2) := Finset.univ
      let g := posPartMonotonize f U
      let w₀ := posPartMonotonizeWeight f U
      distortedGreedySet g w₀ U 2 = {0} ∧
        f (distortedGreedySet g w₀ U 2) = U.powerset.sup' U.powerset_nonempty f ∧
        f U < f (distortedGreedySet g w₀ U 2) := by
  have hu0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
  have hu1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
  have he0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
  have he1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  let U : Finset (Fin 2) := Finset.univ
  let g := posPartMonotonize distortedBenchCutFinTwo U
  let w₀ := posPartMonotonizeWeight distortedBenchCutFinTwo U
  have hw0 : w₀ 0 = 1 := by
    simp [w₀, U, posPartMonotonizeWeight_def, distortedBenchCutFinTwo, her0, h10, hu0, hu1]
  have hw1 : w₀ 1 = 2 := by
    simp [w₀, U, posPartMonotonizeWeight_def, distortedBenchCutFinTwo, her1, hu0, hu1]
  have hg_emp : g ∅ = 0 := by simp [g, distortedBenchCutFinTwo, he0, he1]
  have hg_0 : g {0} = 3 := by
    change posPartMonotonize _ Finset.univ _ = _
    rw [posPartMonotonize_def]
    simp only [Finset.sum_singleton, distortedBenchCutFinTwo, ↓reduceIte]
    linarith [hw0]
  have hg_1 : g {1} = 3 := by
    change posPartMonotonize _ Finset.univ _ = _
    rw [posPartMonotonize_def]
    simp only [Finset.sum_singleton, distortedBenchCutFinTwo, h10, ↓reduceIte]
    linarith [hw1]
  have hg_U : g U = 3 := by
    change posPartMonotonize _ Finset.univ Finset.univ = _
    rw [posPartMonotonize_def]
    simp only [Fin.sum_univ_two, distortedBenchCutFinTwo, hu0, hu1, ↓reduceIte]
    linarith [hw0, hw1]
  have hraw0_0 : distortedRawGain g w₀ 2 0 ∅ 0 = 1 / 2 := by
    rw [distortedRawGain_def, marginalReturn_empty, hg_0, hg_emp, hw0]; norm_num
  have hraw0_1 : distortedRawGain g w₀ 2 0 ∅ 1 = -(1 / 2) := by
    rw [distortedRawGain_def, marginalReturn_empty, hg_1, hg_emp, hw1]; norm_num
  have hstep0 : distortedGreedyStep g w₀ U 2 0 ∅ = {0} := by
    have hne : (U \ ∅).Nonempty := ⟨0, by simp [U]⟩
    obtain ⟨e, _, hmax, _, hst⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ 2 0 hne
    have hle := hmax 0 (by simp [U])
    have he_eq : e = 0 := by
      by_cases hez : e = 0
      · exact hez
      · have he1' : e = 1 := by omega
        rw [he1', hraw0_0, hraw0_1] at hle; norm_num at hle
    subst he_eq; rw [hst, hraw0_0]; norm_num
  have hstep1 : distortedGreedyStep g w₀ U 2 1 {0} = {0} := by
    have hne : (U \ {0}).Nonempty := ⟨1, by decide⟩
    obtain ⟨e, he, _, _, hst⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ 2 1 hne
    have he1' : e = 1 := by
      have hm : e ∈ (Finset.univ : Finset (Fin 2)) \ {0} := he
      fin_cases e <;> simp_all
    subst he1'
    have hins : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = U := by decide
    have hraw1 : distortedRawGain g w₀ 2 1 {0} 1 = -2 := by
      rw [distortedRawGain_def, marginalReturn_def, hins, hg_U, hg_0, hw1]; norm_num
    rw [hst, hraw1]; norm_num
  have hset : distortedGreedySet g w₀ U 2 = {0} := by
    rw [distortedGreedySet_def, distortedGreedySeq_succ, distortedGreedySeq_succ,
      distortedGreedySeq_zero, hstep0, hstep1]
  have hsup : U.powerset.sup' U.powerset_nonempty distortedBenchCutFinTwo = 2 :=
    le_antisymm
      (Finset.sup'_le _ _ fun A _ ↦ by dsimp [distortedBenchCutFinTwo]; split_ifs <;> norm_num)
      ((Finset.le_sup' (f := distortedBenchCutFinTwo)
        (Finset.mem_powerset.mpr (Finset.subset_univ ({0} : Finset (Fin 2))))).trans_eq'
        (by simp [distortedBenchCutFinTwo]))
  refine ⟨distortedBenchCutFinTwo, isSubmodular_distortedBenchCutFinTwo,
    not_monotone_distortedBenchCutFinTwo, by simp [distortedBenchCutFinTwo, he0, he1],
    fun A _ ↦ by dsimp [distortedBenchCutFinTwo]; split_ifs <;> norm_num, hset, ?_, ?_⟩
  · rw [hset, hsup]; simp [distortedBenchCutFinTwo]
  · rw [hset]; simp only [distortedBenchCutFinTwo, hu0, hu1, ↓reduceIte]; norm_num

end BenchmarkFinTwo

end Optimization

end
