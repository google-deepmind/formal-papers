module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Boolean-Lattice Möbius Inversion and Many-Body Expansion Truncation

Domain-agnostic algebraic theory of cluster terms, Boolean-lattice Möbius inversion, and exact
truncation of additive decompositions over finite index sets with values in an arbitrary
abelian group `M`.

1. **Cluster terms and MBE partial sums**: `clusterTerm`, `mbePartialSum₀`, `mbePartialSum`,
   their definitional equations, base-case evaluations (`∅`, singletons, `p = 0`), and the exact
   relation `mbePartialSum F U p = mbePartialSum₀ F U p - F ∅`.
2. **Exact Boolean-lattice Möbius inversion**: the alternating binomial identity on subset
   intervals `∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℤ) ^ (S.card - T.card) = if S = R then 1
   else 0`, exact inversion `∑ S ∈ U.powerset, clusterTerm F S = F U`, the nonempty-cluster
   identity, and exact truncation of `mbePartialSum₀` and `mbePartialSum` when `U.card ≤ p`.
3. **Additive decompositions and exact truncation**: `restrictedSum`, exact cancellation
   `clusterTerm (restrictedSum A supp term) S = ∑ a ∈ A.filter (fun a ↦ supp a = S), term a`,
   filtered partial-sum formulas, and exact recovery of `∑ a ∈ A, term a` once truncation order
   `p` covers the maximum support cardinality `r`.
4. **Internal non-vacuity and sharpness checks**: `Fin 3` (`ℤ`) checks verifying exactness of
   pairwise expansion at `p = 2` (and strict error at `p = 1`) as well as necessity of the
   empty-support vanishing condition for `mbePartialSum`.

## Main declarations

- `PaperLib.Optimization.ManyBodyExpansion.clusterTerm`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum₀`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum_eq_mbePartialSum₀_sub_empty`.
- `PaperLib.Optimization.ManyBodyExpansion.sum_powerset_neg_one_pow_card_sub_eq_ite`,
  `PaperLib.Optimization.ManyBodyExpansion.sum_clusterTerm_powerset`,
  `PaperLib.Optimization.ManyBodyExpansion.sum_nonempty_clusterTerm_powerset`,
  `PaperLib.Optimization.ManyBodyExpansion.sum_nonempty_clusterTerm_powerset_eq_iff`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum₀_eq_of_card_le`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum_eq_sub_empty_of_card_le`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum_eq_iff_of_card_le`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum_eq_of_card_le`.
- `PaperLib.Optimization.ManyBodyExpansion.restrictedSum`,
  `PaperLib.Optimization.ManyBodyExpansion.clusterTerm_restrictedSum`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum₀_restrictedSum_eq_filter`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum_restrictedSum_eq_filter`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum₀_restrictedSum_eq`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum_restrictedSum_eq_sub_empty`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum_restrictedSum_eq_iff`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum_restrictedSum_eq`,
  `PaperLib.Optimization.ManyBodyExpansion.mbePartialSum_restrictedSum_eq_of_empty_eq_zero`.

## References

* Federico Zahariev, Amr Sabry, *Scaling Local Solvers with the Many-Body Expansion*,
  arXiv:2610.30137 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization.ManyBodyExpansion

/-! ### Cluster terms and MBE partial sums -/

section ClusterTerms

variable {I M : Type*} [AddCommGroup M]

/-- The Boolean-lattice Möbius transform (cluster term) of a set function `F : Finset I → M` at
a finite subset `S : Finset I`, defined by
`clusterTerm F S = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • F T`. -/
@[expose]
def clusterTerm (F : Finset I → M) (S : Finset I) : M :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • F T

/-- Definitional expansion of `clusterTerm`. -/
theorem clusterTerm_def (F : Finset I → M) (S : Finset I) :
    clusterTerm F S = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • F T :=
  rfl

/-- The cluster term of `F` at the empty set is `F ∅`. -/
@[simp]
theorem clusterTerm_empty (F : Finset I → M) : clusterTerm F ∅ = F ∅ := by
  simp [clusterTerm]

/-- The cluster term of `F` at a singleton `{i}` is `F {i} - F ∅`. -/
@[simp]
theorem clusterTerm_singleton (F : Finset I → M) (i : I) :
    clusterTerm F {i} = F {i} - F ∅ := by
  classical
  have hp : ({i} : Finset I).powerset = {∅, {i}} := by
    ext T
    simp [Finset.subset_singleton_iff]
  rw [clusterTerm, hp, Finset.sum_pair (Finset.singleton_nonempty i).ne_empty.symm]
  simp [sub_eq_neg_add]

/-- The order-`p` many-body expansion partial sum of `F` over subsets of `U` (including the
empty-set `0`-body term), defined by
`mbePartialSum₀ F U p = ∑ S ∈ U.powerset.filter (fun S ↦ S.card ≤ p), clusterTerm F S`. -/
@[expose]
def mbePartialSum₀ (F : Finset I → M) (U : Finset I) (p : ℕ) : M :=
  ∑ S ∈ U.powerset.filter (fun S ↦ S.card ≤ p), clusterTerm F S

/-- Definitional expansion of `mbePartialSum₀`. -/
theorem mbePartialSum₀_def (F : Finset I → M) (U : Finset I) (p : ℕ) :
    mbePartialSum₀ F U p = ∑ S ∈ U.powerset.filter (fun S ↦ S.card ≤ p), clusterTerm F S :=
  rfl

/-- The order-`p` many-body expansion partial sum of `F` over nonempty subsets of `U` of
cardinality at most `p`, defined by
`mbePartialSum F U p = ∑ S ∈ U.powerset.filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ p),`
`clusterTerm F S`. -/
@[expose]
def mbePartialSum (F : Finset I → M) (U : Finset I) (p : ℕ) : M :=
  ∑ S ∈ U.powerset.filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ p), clusterTerm F S

/-- Definitional expansion of `mbePartialSum`. -/
theorem mbePartialSum_def (F : Finset I → M) (U : Finset I) (p : ℕ) :
    mbePartialSum F U p =
      ∑ S ∈ U.powerset.filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ p), clusterTerm F S :=
  rfl

/-- At truncation order `0`, `mbePartialSum₀` evaluates to `F ∅`. -/
@[simp]
theorem mbePartialSum₀_zero (F : Finset I → M) (U : Finset I) :
    mbePartialSum₀ F U 0 = F ∅ := by
  have hfilt : U.powerset.filter (fun S ↦ S.card ≤ 0) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Nat.le_zero, Finset.card_eq_zero,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, by rintro rfl; simp⟩
  rw [mbePartialSum₀_def, hfilt, Finset.sum_singleton, clusterTerm_empty]

/-- At truncation order `0`, `mbePartialSum` vanishes. -/
@[simp]
theorem mbePartialSum_zero (F : Finset I → M) (U : Finset I) :
    mbePartialSum F U 0 = 0 := by
  have hfilt : U.powerset.filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ 0) = ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
    intro _ h1 h0
    omega
  rw [mbePartialSum_def, hfilt, Finset.sum_empty]

/-- Over the empty index set, `mbePartialSum₀` evaluates to `F ∅`. -/
@[simp]
theorem mbePartialSum₀_empty (F : Finset I → M) (p : ℕ) :
    mbePartialSum₀ F ∅ p = F ∅ := by
  simp [mbePartialSum₀, Finset.filter_singleton]

/-- Over the empty index set, `mbePartialSum` vanishes. -/
@[simp]
theorem mbePartialSum_empty (F : Finset I → M) (p : ℕ) :
    mbePartialSum F ∅ p = 0 := by
  simp [mbePartialSum, Finset.filter_singleton]

/-- Removing the empty-set `0`-body term from `mbePartialSum₀` yields `mbePartialSum`. -/
theorem mbePartialSum_eq_mbePartialSum₀_sub_empty (F : Finset I → M) (U : Finset I) (p : ℕ) :
    mbePartialSum F U p = mbePartialSum₀ F U p - F ∅ := by
  classical
  have hempty : (∅ : Finset I) ∈ U.powerset.filter (fun S ↦ S.card ≤ p) := by
    simp
  have herase :
      (U.powerset.filter (fun S ↦ S.card ≤ p)).erase ∅ =
        U.powerset.filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ p) := by
    ext S
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hne, hSU, hSp⟩
      exact ⟨hSU, Nat.succ_le_of_lt (Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hne)), hSp⟩
    · rintro ⟨hSU, h1, hSp⟩
      exact ⟨Finset.ne_empty_iff_nonempty.2 (Finset.card_pos.1 (by omega)), hSU, hSp⟩
  have hadd := Finset.add_sum_erase (U.powerset.filter (fun S ↦ S.card ≤ p)) (clusterTerm F) hempty
  rw [clusterTerm_empty, herase] at hadd
  exact eq_sub_of_add_eq' hadd

end ClusterTerms

/-! ### Exact Boolean-lattice Möbius inversion -/

section MobiusInversion

variable {I M : Type*}

/-- Alternating binomial sum over subsets `T` of `S` containing `R`: the sum of
`(-1 : ℤ) ^ (S.card - T.card)` equals `1` if `S = R` and `0` otherwise. -/
theorem sum_powerset_neg_one_pow_card_sub_eq_ite [DecidableEq I] (R S : Finset I) (hRS : R ⊆ S) :
    (∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℤ) ^ (S.card - T.card)) =
      if S = R then 1 else 0 := by
  have hbij :
      (∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℤ) ^ (S.card - T.card)) =
        ∑ U ∈ (S \ R).powerset, (-1 : ℤ) ^ U.card := by
    refine Finset.sum_bij (fun T _ ↦ S \ T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hT.2
    · intro T₁ hT₁ T₂ hT₂ h
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
      have h1 : S \ (S \ T₁) = T₁ := Finset.sdiff_sdiff_eq_self hT₁.1
      have h2 : S \ (S \ T₂) = T₂ := Finset.sdiff_sdiff_eq_self hT₂.1
      rw [← h1, ← h2, h]
    · intro U hU
      rw [Finset.mem_powerset] at hU
      refine ⟨S \ U, ?_, Finset.sdiff_sdiff_eq_self (hU.trans Finset.sdiff_subset)⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.sdiff_subset, fun x hx ↦ Finset.mem_sdiff.2 ⟨hRS hx, fun hxU ↦ ?_⟩⟩
      exact (Finset.mem_sdiff.1 (hU hxU)).2 hx
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [Finset.card_sdiff_of_subset hT.1]
  rw [hbij, Finset.sum_powerset_neg_one_pow_card]
  have hiff : S \ R = ∅ ↔ S = R := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ Finset.Subset.antisymm h hRS, fun h ↦ h ▸ Finset.Subset.rfl⟩
  by_cases h : S = R
  · subst h
    simp
  · have h' : S \ R ≠ ∅ := fun h0 ↦ h (hiff.1 h0)
    simp [h, h']

variable [AddCommGroup M]

/-- Exact Boolean-lattice Möbius inversion: summing `clusterTerm F S` over all subsets `S ⊆ U`
recovers `F U`. -/
theorem sum_clusterTerm_powerset (F : Finset I → M) (U : Finset I) :
    (∑ S ∈ U.powerset, clusterTerm F S) = F U := by
  classical
  simp_rw [clusterTerm_def]
  rw [Finset.sum_comm' (t' := U.powerset) (s' := fun T ↦ U.powerset.filter (T ⊆ ·))
    fun S T ↦ by
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun ⟨hSU, hTS⟩ ↦ ⟨⟨hSU, hTS⟩, hTS.trans hSU⟩,
        fun ⟨⟨hSU, hTS⟩, _⟩ ↦ ⟨hSU, hTS⟩⟩]
  have hinner : ∀ T ∈ U.powerset,
      (∑ S ∈ U.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (S.card - T.card) • F T) =
        if T = U then F U else 0 := by
    intro T hTU
    rw [Finset.mem_powerset] at hTU
    rw [← Finset.sum_smul]
    have hpow :
        (∑ S ∈ U.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (S.card - T.card)) =
          (-1 : ℤ) ^ (U.card - T.card) *
            ∑ S ∈ U.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (U.card - S.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have hTS : T.card ≤ S.card := Finset.card_le_card hS.2
      have hSU : S.card ≤ U.card := Finset.card_le_card hS.1
      have hsplit : U.card - T.card = (S.card - T.card) + (U.card - S.card) := by omega
      rw [hsplit, pow_add, mul_assoc, ← mul_pow]
      simp
    rw [hpow, sum_powerset_neg_one_pow_card_sub_eq_ite T U hTU]
    by_cases heq : T = U
    · subst heq
      simp
    · simp [heq, Ne.symm heq]
  rw [Finset.sum_congr rfl hinner]
  simp

/-- Summing `clusterTerm F S` over all nonempty subsets `S ⊆ U` yields `F U - F ∅`. -/
theorem sum_nonempty_clusterTerm_powerset (F : Finset I → M) (U : Finset I) :
    (∑ S ∈ U.powerset.filter Finset.Nonempty, clusterTerm F S) = F U - F ∅ := by
  classical
  have hfilt : U.powerset.filter Finset.Nonempty = U.powerset.erase ∅ := by
    ext S
    simp [and_comm]
  rw [hfilt]
  have hadd := Finset.add_sum_erase U.powerset (clusterTerm F) (Finset.empty_mem_powerset U)
  rw [clusterTerm_empty, sum_clusterTerm_powerset] at hadd
  exact eq_sub_of_add_eq' hadd

/-- Summing `clusterTerm F S` over all nonempty subsets `S ⊆ U` recovers `F U` iff `F ∅ = 0`. -/
theorem sum_nonempty_clusterTerm_powerset_eq_iff (F : Finset I → M) (U : Finset I) :
    (∑ S ∈ U.powerset.filter Finset.Nonempty, clusterTerm F S) = F U ↔ F ∅ = 0 := by
  rw [sum_nonempty_clusterTerm_powerset, sub_eq_self]

/-- When `U.card ≤ p`, the `0`-included partial sum `mbePartialSum₀ F U p` equals `F U`. -/
theorem mbePartialSum₀_eq_of_card_le (F : Finset I → M) (U : Finset I) (p : ℕ)
    (hU : U.card ≤ p) :
    mbePartialSum₀ F U p = F U := by
  have hfilt : U.powerset.filter (fun S ↦ S.card ≤ p) = U.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_left_iff_imp]
    intro hSU
    exact (Finset.card_le_card hSU).trans hU
  rw [mbePartialSum₀_def, hfilt, sum_clusterTerm_powerset]

/-- When `U.card ≤ p`, the nonempty-cluster partial sum `mbePartialSum F U p` equals
`F U - F ∅`. -/
theorem mbePartialSum_eq_sub_empty_of_card_le (F : Finset I → M) (U : Finset I) (p : ℕ)
    (hU : U.card ≤ p) :
    mbePartialSum F U p = F U - F ∅ := by
  rw [mbePartialSum_eq_mbePartialSum₀_sub_empty, mbePartialSum₀_eq_of_card_le F U p hU]

/-- When `U.card ≤ p`, `mbePartialSum F U p` recovers `F U` if and only if `F ∅ = 0`. -/
theorem mbePartialSum_eq_iff_of_card_le (F : Finset I → M) (U : Finset I) (p : ℕ)
    (hU : U.card ≤ p) :
    mbePartialSum F U p = F U ↔ F ∅ = 0 := by
  rw [mbePartialSum_eq_sub_empty_of_card_le F U p hU, sub_eq_self]

/-- When `U.card ≤ p` and `F ∅ = 0`, `mbePartialSum F U p` recovers `F U` exactly. -/
theorem mbePartialSum_eq_of_card_le (F : Finset I → M) (U : Finset I) (p : ℕ)
    (hU : U.card ≤ p) (h0 : F ∅ = 0) :
    mbePartialSum F U p = F U :=
  (mbePartialSum_eq_iff_of_card_le F U p hU).2 h0

end MobiusInversion

/-! ### Additive decompositions and exact truncation -/

section AdditiveDecomposition

variable {α I M : Type*}

section Monoid

variable [AddCommMonoid M]

/-- The partial sum of `term : α → M` over those elements `a ∈ A` whose support `supp a` is
contained in `T : Finset I`. -/
noncomputable def restrictedSum (A : Finset α) (supp : α → Finset I) (term : α → M)
    (T : Finset I) : M := by
  classical
  exact ∑ a ∈ A.filter (fun a ↦ supp a ⊆ T), term a

/-- Definitional expansion of `restrictedSum` using explicit decidability of `I`. -/
theorem restrictedSum_def [DecidableEq I] (A : Finset α) (supp : α → Finset I)
    (term : α → M) (T : Finset I) :
    restrictedSum A supp term T = ∑ a ∈ A.filter (fun a ↦ supp a ⊆ T), term a := by
  classical
  unfold restrictedSum
  congr!

/-- Over an empty index family `∅`, `restrictedSum` vanishes. -/
@[simp]
theorem restrictedSum_empty (supp : α → Finset I) (term : α → M) (T : Finset I) :
    restrictedSum (∅ : Finset α) supp term T = 0 := by
  classical
  simp [restrictedSum]

/-- If every `a ∈ A` has nonempty support, then `restrictedSum A supp term ∅ = 0`. -/
theorem restrictedSum_empty_eq_zero (A : Finset α) (supp : α → Finset I) (term : α → M)
    (hne : ∀ a ∈ A, (supp a).Nonempty) :
    restrictedSum A supp term ∅ = 0 := by
  classical
  have hfilt : A.filter (fun a ↦ supp a ⊆ ∅) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
    intro ha
    exact (hne a ha).ne_empty
  rw [restrictedSum_def, hfilt, Finset.sum_empty]

/-- If `supp a ⊆ T` for every `a ∈ A`, then `restrictedSum A supp term T = ∑ a ∈ A, term a`. -/
theorem restrictedSum_eq_sum_of_subset (A : Finset α) (supp : α → Finset I) (term : α → M)
    (T : Finset I) (hsupp : ∀ a ∈ A, supp a ⊆ T) :
    restrictedSum A supp term T = ∑ a ∈ A, term a := by
  classical
  rw [restrictedSum_def, Finset.filter_eq_self.2 hsupp]

end Monoid

section Group

variable [AddCommGroup M]

/-- Exact cluster cancellation for an additive decomposition:
`clusterTerm (restrictedSum A supp term) S` sums `term a` over precisely those `a ∈ A` with
`supp a = S`. -/
theorem clusterTerm_restrictedSum [DecidableEq I] (A : Finset α) (supp : α → Finset I)
    (term : α → M) (S : Finset I) :
    clusterTerm (restrictedSum A supp term) S =
      ∑ a ∈ A.filter (fun a ↦ supp a = S), term a := by
  classical
  simp_rw [clusterTerm_def, restrictedSum_def, Finset.smul_sum]
  rw [Finset.sum_comm' (t' := A.filter (fun a ↦ supp a ⊆ S))
    (s' := fun a ↦ S.powerset.filter (supp a ⊆ ·)) fun T a ↦ by
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun ⟨hTS, ha, haT⟩ ↦ ⟨⟨hTS, haT⟩, ⟨ha, haT.trans hTS⟩⟩,
        fun ⟨⟨hTS, haT⟩, ⟨ha, _⟩⟩ ↦ ⟨hTS, ⟨ha, haT⟩⟩⟩]
  have hinner : ∀ a ∈ A.filter (fun a ↦ supp a ⊆ S),
      (∑ T ∈ S.powerset.filter (supp a ⊆ ·), (-1 : ℤ) ^ (S.card - T.card) • term a) =
        if supp a = S then term a else 0 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [← Finset.sum_smul, sum_powerset_neg_one_pow_card_sub_eq_ite (supp a) S ha.2]
    by_cases heq : supp a = S
    · simp [heq]
    · simp [heq, Ne.symm heq]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨ha, _⟩, heq⟩ ↦ ⟨ha, heq⟩, fun ⟨ha, heq⟩ ↦ ⟨⟨ha, heq ▸ Finset.Subset.rfl⟩, heq⟩⟩

/-- Filtered formula for `mbePartialSum₀` applied to `restrictedSum`. -/
theorem mbePartialSum₀_restrictedSum_eq_filter [DecidableEq I] (A : Finset α)
    (supp : α → Finset I) (term : α → M) (U : Finset I) (p : ℕ) :
    mbePartialSum₀ (restrictedSum A supp term) U p =
      ∑ a ∈ A.filter (fun a ↦ supp a ⊆ U ∧ (supp a).card ≤ p), term a := by
  rw [mbePartialSum₀_def]
  simp_rw [clusterTerm_restrictedSum]
  have hcongr :
      (∑ S ∈ U.powerset.filter (fun S ↦ S.card ≤ p),
          ∑ a ∈ A.filter (fun a ↦ supp a = S), term a) =
        ∑ S ∈ U.powerset.filter (fun S ↦ S.card ≤ p),
          ∑ a ∈ (A.filter (fun a ↦ supp a ⊆ U ∧ (supp a).card ≤ p)).filter
            (fun a ↦ supp a = S), term a := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    congr 1
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨ha, hsupp⟩ ↦ ⟨⟨ha, hsupp ▸ hS.1, hsupp ▸ hS.2⟩, hsupp⟩,
      fun ⟨⟨ha, _⟩, hsupp⟩ ↦ ⟨ha, hsupp⟩⟩
  rw [hcongr]
  refine Finset.sum_fiberwise_of_maps_to (g := supp) ?_ term
  intro a ha
  rw [Finset.mem_filter] at ha
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ha.2

/-- Filtered formula for `mbePartialSum` applied to `restrictedSum`. -/
theorem mbePartialSum_restrictedSum_eq_filter [DecidableEq I] (A : Finset α)
    (supp : α → Finset I) (term : α → M) (U : Finset I) (p : ℕ) :
    mbePartialSum (restrictedSum A supp term) U p =
      ∑ a ∈ A.filter (fun a ↦ supp a ⊆ U ∧ 1 ≤ (supp a).card ∧ (supp a).card ≤ p), term a := by
  rw [mbePartialSum_def]
  simp_rw [clusterTerm_restrictedSum]
  have hcongr :
      (∑ S ∈ U.powerset.filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ p),
          ∑ a ∈ A.filter (fun a ↦ supp a = S), term a) =
        ∑ S ∈ U.powerset.filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ p),
          ∑ a ∈ (A.filter (fun a ↦ supp a ⊆ U ∧ 1 ≤ (supp a).card ∧ (supp a).card ≤ p)).filter
            (fun a ↦ supp a = S), term a := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    congr 1
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨ha, hsupp⟩ ↦ ⟨⟨ha, hsupp ▸ hS.1, hsupp ▸ hS.2⟩, hsupp⟩,
      fun ⟨⟨ha, _⟩, hsupp⟩ ↦ ⟨ha, hsupp⟩⟩
  rw [hcongr]
  refine Finset.sum_fiberwise_of_maps_to (g := supp) ?_ term
  intro a ha
  rw [Finset.mem_filter] at ha
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ha.2

/-- Exact truncation for `mbePartialSum₀`: if every support `supp a` (`a ∈ A`) is contained in `U`
and has cardinality at most `r ≤ p`, then `mbePartialSum₀ (restrictedSum A supp term) U p` equals
the full sum `∑ a ∈ A, term a`. -/
theorem mbePartialSum₀_restrictedSum_eq (A : Finset α) (supp : α → Finset I) (term : α → M)
    (U : Finset I) (p : ℕ) {r : ℕ} (hsupp : ∀ a ∈ A, supp a ⊆ U)
    (hcard : ∀ a ∈ A, (supp a).card ≤ r) (hrp : r ≤ p) :
    mbePartialSum₀ (restrictedSum A supp term) U p = ∑ a ∈ A, term a := by
  classical
  rw [mbePartialSum₀_restrictedSum_eq_filter]
  rw [Finset.filter_eq_self.2 fun a ha ↦ ⟨hsupp a ha, (hcard a ha).trans hrp⟩]

/-- Exact truncation for `mbePartialSum` up to the `0`-body term: under the same support bounds,
`mbePartialSum (restrictedSum A supp term) U p` equals
`(∑ a ∈ A, term a) - restrictedSum A supp term ∅`. -/
theorem mbePartialSum_restrictedSum_eq_sub_empty (A : Finset α) (supp : α → Finset I)
    (term : α → M) (U : Finset I) (p : ℕ) {r : ℕ} (hsupp : ∀ a ∈ A, supp a ⊆ U)
    (hcard : ∀ a ∈ A, (supp a).card ≤ r) (hrp : r ≤ p) :
    mbePartialSum (restrictedSum A supp term) U p =
      (∑ a ∈ A, term a) - restrictedSum A supp term ∅ := by
  rw [mbePartialSum_eq_mbePartialSum₀_sub_empty,
    mbePartialSum₀_restrictedSum_eq A supp term U p hsupp hcard hrp]

/-- Exact truncation biconditional for `mbePartialSum`: under `supp a ⊆ U` and
`(supp a).card ≤ r ≤ p` for all `a ∈ A`, `mbePartialSum (restrictedSum A supp term) U p` equals
`∑ a ∈ A, term a` if and only if `restrictedSum A supp term ∅ = 0`. -/
theorem mbePartialSum_restrictedSum_eq_iff (A : Finset α) (supp : α → Finset I)
    (term : α → M) (U : Finset I) (p : ℕ) {r : ℕ} (hsupp : ∀ a ∈ A, supp a ⊆ U)
    (hcard : ∀ a ∈ A, (supp a).card ≤ r) (hrp : r ≤ p) :
    mbePartialSum (restrictedSum A supp term) U p = ∑ a ∈ A, term a ↔
      restrictedSum A supp term ∅ = 0 := by
  rw [mbePartialSum_restrictedSum_eq_sub_empty A supp term U p hsupp hcard hrp, sub_eq_self]

/-- Exact truncation for `mbePartialSum` when `restrictedSum A supp term ∅ = 0`. -/
theorem mbePartialSum_restrictedSum_eq_of_empty_eq_zero (A : Finset α) (supp : α → Finset I)
    (term : α → M) (U : Finset I) (p : ℕ) {r : ℕ} (hsupp : ∀ a ∈ A, supp a ⊆ U)
    (hcard : ∀ a ∈ A, (supp a).card ≤ r) (hrp : r ≤ p)
    (h0 : restrictedSum A supp term ∅ = 0) :
    mbePartialSum (restrictedSum A supp term) U p = ∑ a ∈ A, term a :=
  (mbePartialSum_restrictedSum_eq_iff A supp term U p hsupp hcard hrp).2 h0

/-- Exact truncation for `mbePartialSum` when every element `a ∈ A` has nonempty support of
cardinality at most `r ≤ p`. -/
theorem mbePartialSum_restrictedSum_eq (A : Finset α) (supp : α → Finset I) (term : α → M)
    (U : Finset I) (p : ℕ) {r : ℕ} (hsupp : ∀ a ∈ A, supp a ⊆ U)
    (hne : ∀ a ∈ A, (supp a).Nonempty) (hcard : ∀ a ∈ A, (supp a).card ≤ r) (hrp : r ≤ p) :
    mbePartialSum (restrictedSum A supp term) U p = ∑ a ∈ A, term a :=
  mbePartialSum_restrictedSum_eq_of_empty_eq_zero A supp term U p hsupp hcard hrp
    (restrictedSum_empty_eq_zero A supp term hne)

end Group

end AdditiveDecomposition

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

/-- Pairwise support family on `Fin 3` assigning each index `0, 1, 2` a two-element subset
`{0, 1}`, `{1, 2}`, `{0, 2}`. -/
private def pairwiseSupport : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}

private lemma pairwiseSupport_card (k : Fin 3) : (pairwiseSupport k).card = 2 := by
  fin_cases k <;> decide

private theorem mbePartialSum_pairwise_two_eq :
    mbePartialSum (restrictedSum Finset.univ pairwiseSupport (fun _ ↦ (1 : ℤ)))
        Finset.univ 2 = ∑ _ : Fin 3, (1 : ℤ) := by
  refine mbePartialSum_restrictedSum_eq Finset.univ pairwiseSupport (fun _ ↦ (1 : ℤ))
    Finset.univ 2 (r := 2) (fun _ _ ↦ Finset.subset_univ _) ?_ ?_ le_rfl
  · intro k _
    rw [← Finset.card_pos, pairwiseSupport_card]
    decide
  · intro k _
    rw [pairwiseSupport_card]

private theorem mbePartialSum_pairwise_one_ne :
    mbePartialSum (restrictedSum Finset.univ pairwiseSupport (fun _ ↦ (1 : ℤ)))
        Finset.univ 1 ≠ ∑ _ : Fin 3, (1 : ℤ) := by
  rw [mbePartialSum_restrictedSum_eq_filter]
  have hfilt :
      (Finset.univ : Finset (Fin 3)).filter
        (fun k ↦ pairwiseSupport k ⊆ Finset.univ ∧ 1 ≤ (pairwiseSupport k).card ∧
          (pairwiseSupport k).card ≤ 1) = ∅ := by
    ext k
    simp [pairwiseSupport_card]
  rw [hfilt, Finset.sum_empty]
  decide

private theorem mbePartialSum_const_term_ne (p : ℕ) :
    mbePartialSum (restrictedSum (Finset.univ : Finset (Fin 3)) (fun _ ↦ (∅ : Finset (Fin 3)))
        (fun k ↦ if k = 0 then (1 : ℤ) else 0)) Finset.univ p = 0 ∧
      (0 : ℤ) ≠ ∑ k : Fin 3, (if k = 0 then (1 : ℤ) else 0) := by
  refine ⟨?_, by decide⟩
  rw [mbePartialSum_restrictedSum_eq_filter]
  have hfilt :
      (Finset.univ : Finset (Fin 3)).filter
        (fun _ : Fin 3 ↦ (∅ : Finset (Fin 3)) ⊆ Finset.univ ∧
          1 ≤ (∅ : Finset (Fin 3)).card ∧ (∅ : Finset (Fin 3)).card ≤ p) = ∅ := by
    ext k
    simp
  rw [hfilt, Finset.sum_empty]

end Witnesses

end PaperLib.Optimization.ManyBodyExpansion
