module

public import PaperLib.Order.UpperLower.Filtering
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Lattice of Subdiagonal Inversion Sequences

This module develops the finite distributive lattice $\Delta_n = \prod_{i=0}^{n-1} \{0, \dots, i\}$
of length-$n$ subdiagonal (inversion) sequences, modeled directly as the canonical dependent product
`Combinatorics.InversionSequence n := (i : Fin n) → Fin ((i : ℕ) + 1)`. Through Mathlib's
pointwise product instances, `InversionSequence n` inherits `CompleteDistribLattice`,
`BoundedOrder`, `Fintype`, `DecidableEq`, and `DecidableLE` without wrapper overhead.

We establish its cardinality $n!$, canonical constructors (`constCap`, `ofBound`, `indicatorMax`,
`update`), the rank function $\mathrm{rank}(\rho) = \sum_{i=0}^{n-1} \rho_i$ with covering
and coatom characterizations, the nonzero support $\mathrm{supp}(\rho)$, the binary
$\{0, 1\}$-bounded subclass `IsZeroOne`, bridges to `PaperLib.Order.UpperLower.Filtering`, and
explicit nontrivial witnesses on $\Delta_3$.

## Main declarations

- `Combinatorics.InversionSequence`, `Combinatorics.InversionSequence.val_le_coe`,
  `Combinatorics.InversionSequence.val_zero`, `Combinatorics.InversionSequence.card`:
  canonical product-of-chains carrier $\Delta_n$, coordinate bounds, and cardinality $n!$.
- `Combinatorics.InversionSequence.bot_apply`, `Combinatorics.InversionSequence.top_apply`,
  `Combinatorics.InversionSequence.constCap`, `Combinatorics.InversionSequence.ofBound`,
  `Combinatorics.InversionSequence.indicatorMax`, `Combinatorics.InversionSequence.update`:
  extremal elements, capped constant strategies, bounded constructors, maximal-on-subset
  indicators, and single-coordinate updates.
- `Combinatorics.InversionSequence.rank`, `Combinatorics.InversionSequence.rank_bot`,
  `Combinatorics.InversionSequence.rank_top`, `Combinatorics.InversionSequence.rank_mono`,
  `Combinatorics.InversionSequence.rank_strictMono`,
  `Combinatorics.InversionSequence.rank_le_choose_two`,
  `Combinatorics.InversionSequence.rank_eq_zero_iff`,
  `Combinatorics.InversionSequence.rank_eq_choose_two_iff`,
  `Combinatorics.InversionSequence.covBy_iff_le_and_rank_eq`,
  `Combinatorics.InversionSequence.isCoatom_iff_rank_eq`,
  `Combinatorics.InversionSequence.isCoatom_iff_existsUnique_pred`:
  rank function, strict monotonicity, graded covering relation, and coatom characterizations.
- `Combinatorics.InversionSequence.support`, `Combinatorics.InversionSequence.mem_support`,
  `Combinatorics.InversionSequence.zero_notMem_support`,
  `Combinatorics.InversionSequence.support_bot`, `Combinatorics.InversionSequence.support_top`,
  `Combinatorics.InversionSequence.support_indicatorMax`,
  `Combinatorics.InversionSequence.support_mono`,
  `Combinatorics.InversionSequence.le_indicatorMax_support`,
  `Combinatorics.InversionSequence.card_support_indicatorMax_le`:
  nonzero coordinate support and its relation to `indicatorMax`.
- `Combinatorics.InversionSequence.IsZeroOne`, `Combinatorics.InversionSequence.isZeroOne_iff`,
  `Combinatorics.InversionSequence.isZeroOne_iff_le_constCap_one`,
  `Combinatorics.InversionSequence.isZeroOne_bot`:
  binary $\{0, 1\}$ inversion sequences and principal-downset characterization.
- `Combinatorics.InversionSequence.isFilteringSubset_iff_empty_or_principal_invSeq`,
  `Combinatorics.InversionSequence.isFilteringSubset_iff_isUpperSet_and_inf_mem_invSeq`,
  `Combinatorics.InversionSequence.upperClosure_singleton_eq_Ici`:
  filtering-subset and principal-filter bridges via `PaperLib.Order.UpperLower.Filtering`.
- `Combinatorics.InversionSequence.nontrivial_of_two_le`,
  `Combinatorics.InversionSequence.coatomWitness3`,
  `Combinatorics.InversionSequence.isCoatom_coatomWitness3`,
  `Combinatorics.InversionSequence.rank_coatomWitness3`,
  `Combinatorics.InversionSequence.not_isCoatom_bot_three`,
  `Combinatorics.InversionSequence.isZeroOne_constCap_one_three`,
  `Combinatorics.InversionSequence.not_isZeroOne_top_three`,
  `Combinatorics.InversionSequence.nonPrincipalUpperWitness3`,
  `Combinatorics.InversionSequence.isUpperSet_nonPrincipalUpperWitness3`,
  `Combinatorics.InversionSequence.not_isPrincipalFilteringSubset_nonPrincipalUpperWitness3`:
  nontrivial positive, negative, and separation witnesses on $\Delta_3$.

## References

* Kyle Celano, Abigail Ollson, Niraj Velankar, Jun Yan, *An Erdős--Szekeres type result for
  words with repeats*, arXiv:2510.23573 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-- The finite distributive lattice $\Delta_n = \prod_{i=0}^{n-1} \{0, \dots, i\}$ of length-$n$
subdiagonal (inversion) sequences, carrying pointwise order, lattice, bounded-order, and `Fintype`
instances from Mathlib's `Pi` instances. -/
abbrev InversionSequence (n : ℕ) : Type := (i : Fin n) → Fin ((i : ℕ) + 1)

namespace InversionSequence

section Basic

variable {n : ℕ}

/-- Every coordinate `ρ i` of an inversion sequence satisfies `(ρ i : ℕ) ≤ i`. -/
theorem val_le_coe (ρ : InversionSequence n) (i : Fin n) : (ρ i : ℕ) ≤ i :=
  Nat.le_of_lt_succ (ρ i).isLt

/-- The initial coordinate `ρ ⟨0, h⟩` of a nonempty inversion sequence is always `0`. -/
theorem val_zero (ρ : InversionSequence n) (h : 0 < n) : (ρ ⟨0, h⟩ : ℕ) = 0 :=
  Nat.eq_zero_of_le_zero (val_le_coe ρ ⟨0, h⟩)

/-- The cardinality of `InversionSequence n` is `n!`. -/
theorem card (n : ℕ) : Fintype.card (InversionSequence n) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, mul_comm]

/-- Coordinatewise value of the bottom element `⊥ : InversionSequence n`. -/
theorem bot_apply (i : Fin n) : ((⊥ : InversionSequence n) i : ℕ) = 0 := rfl

/-- Coordinatewise value of the top element `⊤ : InversionSequence n`. -/
theorem top_apply (i : Fin n) : ((⊤ : InversionSequence n) i : ℕ) = i := rfl

/-- Coordinatewise characterization of `≤` on `InversionSequence n`. -/
theorem le_iff {ρ₁ ρ₂ : InversionSequence n} :
    ρ₁ ≤ ρ₂ ↔ ∀ i : Fin n, (ρ₁ i : ℕ) ≤ (ρ₂ i : ℕ) :=
  Iff.rfl

/-- Coordinatewise value of the meet `ρ₁ ⊓ ρ₂`. -/
theorem val_inf (ρ₁ ρ₂ : InversionSequence n) (i : Fin n) :
    ((ρ₁ ⊓ ρ₂) i : ℕ) = min (ρ₁ i : ℕ) (ρ₂ i : ℕ) := by
  change (min (ρ₁ i) (ρ₂ i) : ℕ) = min (ρ₁ i : ℕ) (ρ₂ i : ℕ)
  exact Fin.val_min (ρ₁ i) (ρ₂ i)

/-- Coordinatewise value of the join `ρ₁ ⊔ ρ₂`. -/
theorem val_sup (ρ₁ ρ₂ : InversionSequence n) (i : Fin n) :
    ((ρ₁ ⊔ ρ₂) i : ℕ) = max (ρ₁ i : ℕ) (ρ₂ i : ℕ) := by
  change (max (ρ₁ i) (ρ₂ i) : ℕ) = max (ρ₁ i : ℕ) (ρ₂ i : ℕ)
  exact Fin.val_max (ρ₁ i) (ρ₂ i)

end Basic

section Constructors

variable {n : ℕ}

/-- The `k`-capped constant inversion sequence `i ↦ min k i`. -/
def constCap (n k : ℕ) : InversionSequence n :=
  fun i ↦ ⟨min k i, Nat.lt_succ_of_le (min_le_right k (i : ℕ))⟩

/-- Definitional unfolding of `constCap`. -/
theorem constCap_def (n k : ℕ) :
    constCap n k = fun i ↦ ⟨min k i, Nat.lt_succ_of_le (min_le_right k (i : ℕ))⟩ := rfl

/-- Coordinatewise value of `constCap n k`. -/
@[simp, grind =] theorem val_constCap (n k : ℕ) (i : Fin n) :
    ((constCap n k) i : ℕ) = min k i := rfl

/-- Capping at `0` yields the bottom element `⊥`. -/
theorem constCap_zero (n : ℕ) : constCap n 0 = ⊥ :=
  funext fun i ↦ Fin.ext (by rw [val_constCap, bot_apply, Nat.zero_min])

/-- Capping at any `k ≥ n - 1` yields the top element `⊤`. -/
theorem constCap_eq_top_of_sub_le {n k : ℕ} (hk : n - 1 ≤ k) : constCap n k = ⊤ :=
  funext fun i ↦ Fin.ext (by
    rw [val_constCap, top_apply, min_eq_right]
    omega)

/-- `constCap n` is monotone in the cap parameter `k`. -/
theorem constCap_mono (n : ℕ) : Monotone (constCap n) :=
  fun _ _ hk i ↦ show ((constCap n _) i : ℕ) ≤ ((constCap n _) i : ℕ) by
    rw [val_constCap, val_constCap]
    exact min_le_min_right (i : ℕ) hk

/-- Construct an inversion sequence from a subdiagonal function `r : Fin n → ℕ`. -/
def ofBound {n : ℕ} (r : Fin n → ℕ) (hr : ∀ i : Fin n, r i ≤ i) : InversionSequence n :=
  fun i ↦ ⟨r i, Nat.lt_succ_of_le (hr i)⟩

/-- Definitional unfolding of `ofBound`. -/
theorem ofBound_def (r : Fin n → ℕ) (hr : ∀ i : Fin n, r i ≤ i) :
    ofBound r hr = fun i ↦ ⟨r i, Nat.lt_succ_of_le (hr i)⟩ := rfl

/-- Coordinatewise value of `ofBound r hr`. -/
@[simp, grind =] theorem val_ofBound (r : Fin n → ℕ) (hr : ∀ i : Fin n, r i ≤ i) (i : Fin n) :
    ((ofBound r hr) i : ℕ) = r i := rfl

/-- The inversion sequence taking its maximum value `i` on `S` and `0` outside `S`. -/
def indicatorMax {n : ℕ} (S : Finset (Fin n)) : InversionSequence n :=
  fun i ↦ if i ∈ S then Fin.last (i : ℕ) else 0

/-- Definitional unfolding of `indicatorMax`. -/
theorem indicatorMax_def (S : Finset (Fin n)) :
    indicatorMax S = fun i ↦ if i ∈ S then Fin.last (i : ℕ) else 0 := rfl

/-- Coordinatewise value of `indicatorMax S`. -/
@[simp, grind =] theorem val_indicatorMax (S : Finset (Fin n)) (i : Fin n) :
    ((indicatorMax S) i : ℕ) = if i ∈ S then (i : ℕ) else 0 := by
  dsimp [indicatorMax]
  split_ifs <;> simp

/-- `indicatorMax ∅` is the bottom element `⊥`. -/
theorem indicatorMax_empty : indicatorMax (∅ : Finset (Fin n)) = ⊥ :=
  funext fun i ↦ Fin.ext (by rw [val_indicatorMax, bot_apply]; simp)

/-- `indicatorMax Finset.univ` is the top element `⊤`. -/
theorem indicatorMax_univ : indicatorMax (Finset.univ : Finset (Fin n)) = ⊤ :=
  funext fun i ↦ Fin.ext (by rw [val_indicatorMax, top_apply]; simp)

/-- `indicatorMax` is monotone under finset inclusion. -/
theorem indicatorMax_mono : Monotone (indicatorMax (n := n)) := by
  intro S₁ S₂ hS i
  change ((indicatorMax S₁) i : ℕ) ≤ ((indicatorMax S₂) i : ℕ)
  rw [val_indicatorMax, val_indicatorMax]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (hS h₁) h₂
  · exact Nat.zero_le _
  · exact le_rfl

/-- Replace coordinate `i` of an inversion sequence `ρ` by `v : Fin ((i : ℕ) + 1)`. -/
def update {n : ℕ} (ρ : InversionSequence n) (i : Fin n) (v : Fin ((i : ℕ) + 1)) :
    InversionSequence n :=
  Function.update ρ i v

/-- Definitional unfolding of `update`. -/
theorem update_def (ρ : InversionSequence n) (i : Fin n) (v : Fin ((i : ℕ) + 1)) :
    update ρ i v = Function.update ρ i v := rfl

/-- Evaluating `update ρ i v` at the updated coordinate `i`. -/
@[simp, grind =] theorem update_self (ρ : InversionSequence n) (i : Fin n)
    (v : Fin ((i : ℕ) + 1)) : update ρ i v i = v := by
  rw [update_def]
  exact Function.update_self i v ρ

/-- Evaluating `update ρ i v` at any coordinate `j ≠ i`. -/
@[simp, grind =] theorem update_of_ne (ρ : InversionSequence n) (i : Fin n)
    (v : Fin ((i : ℕ) + 1)) {j : Fin n} (h : j ≠ i) : update ρ i v j = ρ j := by
  rw [update_def]
  exact Function.update_of_ne h v ρ

end Constructors

section Rank

variable {n : ℕ}

/-- The rank (total coordinate sum) of an inversion sequence `ρ`. -/
def rank {n : ℕ} (ρ : InversionSequence n) : ℕ :=
  ∑ i : Fin n, (ρ i : ℕ)

/-- Definitional unfolding of `rank`. -/
theorem rank_def (ρ : InversionSequence n) : rank ρ = ∑ i : Fin n, (ρ i : ℕ) := rfl

/-- The bottom inversion sequence has rank `0`. -/
@[simp, grind =] theorem rank_bot : rank (⊥ : InversionSequence n) = 0 := by
  simp only [rank_def, bot_apply, Finset.sum_const_zero]

/-- The top inversion sequence has rank `n.choose 2`. -/
@[simp, grind =] theorem rank_top : rank (⊤ : InversionSequence n) = n.choose 2 := by
  simp only [rank_def, top_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id, Nat.choose_two_right]

/-- `rank` is monotone on `InversionSequence n`. -/
theorem rank_mono : Monotone (rank (n := n)) :=
  fun _ _ h ↦ Finset.sum_le_sum fun i _ ↦ h i

/-- `rank` is strictly monotone on `InversionSequence n`. -/
theorem rank_strictMono : StrictMono (rank (n := n)) := by
  intro ρ₁ ρ₂ hlt
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hlt
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hi⟩

/-- Every inversion sequence of length `n` has rank at most `n.choose 2`. -/
theorem rank_le_choose_two (ρ : InversionSequence n) : rank ρ ≤ n.choose 2 :=
  rank_top (n := n) ▸ rank_mono (le_top : ρ ≤ ⊤)

/-- An inversion sequence has rank `0` if and only if it is `⊥`. -/
theorem rank_eq_zero_iff (ρ : InversionSequence n) : rank ρ = 0 ↔ ρ = ⊥ := by
  rw [rank_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    exact funext fun i ↦ Fin.ext (by rw [bot_apply]; exact h i (Finset.mem_univ i))
  · rintro rfl i _
    exact bot_apply i

/-- An inversion sequence has rank `n.choose 2` if and only if it is `⊤`. -/
theorem rank_eq_choose_two_iff (ρ : InversionSequence n) : rank ρ = n.choose 2 ↔ ρ = ⊤ := by
  constructor
  · intro h
    by_contra hne
    have hlt : rank ρ < rank (⊤ : InversionSequence n) :=
      rank_strictMono (lt_top_iff_ne_top.mpr hne)
    rw [rank_top] at hlt
    omega
  · rintro rfl
    exact rank_top

/-- Effect of a single-coordinate update on `rank`, stated without natural-number subtraction. -/
theorem rank_update (ρ : InversionSequence n) (i : Fin n) (v : Fin ((i : ℕ) + 1)) :
    rank (update ρ i v) + (ρ i : ℕ) = rank ρ + (v : ℕ) := by
  rw [rank_def, rank_def]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ((update ρ i v) j : ℕ)) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (ρ j : ℕ)) (Finset.mem_univ i)]
  have hsum :
      ∑ j ∈ Finset.univ.erase i, ((update ρ i v) j : ℕ) =
        ∑ j ∈ Finset.univ.erase i, (ρ j : ℕ) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [update_of_ne ρ i v (Finset.ne_of_mem_erase hj)]
  rw [update_self, hsum]
  omega

/-- Covering in `InversionSequence n` is characterized by order and unit rank increase. -/
theorem covBy_iff_le_and_rank_eq (ρ₁ ρ₂ : InversionSequence n) :
    ρ₁ ⋖ ρ₂ ↔ ρ₁ ≤ ρ₂ ∧ rank ρ₂ = rank ρ₁ + 1 := by
  constructor
  · intro hcov
    refine ⟨hcov.le, ?_⟩
    obtain ⟨i, hi, heq⟩ := Pi.covBy_iff.mp hcov
    have hstep : (ρ₁ i : ℕ) + 1 = (ρ₂ i : ℕ) :=
      Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hi)
    rw [rank_def, rank_def,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (ρ₂ j : ℕ)) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (ρ₁ j : ℕ)) (Finset.mem_univ i)]
    have hsum :
        ∑ j ∈ Finset.univ.erase i, (ρ₂ j : ℕ) = ∑ j ∈ Finset.univ.erase i, (ρ₁ j : ℕ) :=
      Finset.sum_congr rfl fun j hj ↦ congrArg Fin.val (heq j (Finset.ne_of_mem_erase hj)).symm
    rw [hsum]
    omega
  · rintro ⟨hle, hrank⟩
    have hlt : ρ₁ < ρ₂ := lt_of_le_of_ne hle fun h ↦ by subst h; omega
    refine ⟨hlt, fun ρ h₁ h₂ ↦ ?_⟩
    have hr₁ : rank ρ₁ < rank ρ := rank_strictMono h₁
    have hr₂ : rank ρ < rank ρ₂ := rank_strictMono h₂
    omega

/-- An inversion sequence is a coatom if and only if its rank is `n.choose 2 - 1`
(expressed as `rank ρ + 1 = n.choose 2` to avoid natural-number subtraction). -/
theorem isCoatom_iff_rank_eq (ρ : InversionSequence n) :
    IsCoatom ρ ↔ rank ρ + 1 = n.choose 2 := by
  rw [← covBy_top_iff, covBy_iff_le_and_rank_eq, rank_top]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨le_top, h.symm⟩⟩

/-- An inversion sequence is a coatom if and only if there is a unique coordinate `i` strictly one
below its maximum `i` while every other coordinate attains its maximum. -/
theorem isCoatom_iff_existsUnique_pred (ρ : InversionSequence n) :
    IsCoatom ρ ↔
      ∃! i : Fin n, (ρ i : ℕ) + 1 = i ∧ ∀ j : Fin n, j ≠ i → (ρ j : ℕ) = j := by
  rw [← covBy_top_iff, Pi.covBy_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hstep : (ρ i : ℕ) + 1 = i := by
      simpa only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, top_apply] using hi
    have hrest : ∀ j : Fin n, j ≠ i → (ρ j : ℕ) = j := fun j hj ↦ by
      simpa only [top_apply] using congrArg Fin.val (heq j hj)
    refine ⟨i, ⟨hstep, hrest⟩, ?_⟩
    rintro i' ⟨hi'step, _⟩
    by_contra hne
    have hval := hrest i' hne
    omega
  · rintro ⟨i, ⟨hstep, hrest⟩, _⟩
    refine ⟨i, ?_, fun j hj ↦ Fin.ext (by rw [top_apply]; exact hrest j hj)⟩
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, top_apply]
    exact hstep

end Rank

section Support

variable {n : ℕ}

/-- The set of coordinates where an inversion sequence `ρ` is nonzero. -/
def support {n : ℕ} (ρ : InversionSequence n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (ρ i : ℕ) ≠ 0

/-- Definitional unfolding of `support`. -/
theorem support_def (ρ : InversionSequence n) :
    support ρ = Finset.univ.filter (fun i : Fin n ↦ (ρ i : ℕ) ≠ 0) := rfl

/-- Membership criterion for `support ρ`. -/
@[simp, grind =] theorem mem_support {ρ : InversionSequence n} {i : Fin n} :
    i ∈ support ρ ↔ (ρ i : ℕ) ≠ 0 := by
  simp [support]

/-- Index `0` never lies in the support of an inversion sequence. -/
theorem zero_notMem_support (ρ : InversionSequence n) (h : 0 < n) :
    (⟨0, h⟩ : Fin n) ∉ support ρ := by
  rw [mem_support, val_zero ρ h]
  exact not_not.mpr rfl

/-- The bottom inversion sequence has empty support. -/
@[simp, grind =] theorem support_bot : support (⊥ : InversionSequence n) = ∅ := by
  ext i
  rw [mem_support, bot_apply]
  simp

/-- The support of `⊤` consists of all nonzero indices. -/
theorem support_top :
    support (⊤ : InversionSequence n) = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ≠ 0 := by
  ext i
  rw [mem_support, top_apply, Finset.mem_filter]
  simp

/-- The support of `indicatorMax S` is obtained from `S` by removing index `0` if present. -/
theorem support_indicatorMax (S : Finset (Fin n)) :
    support (indicatorMax S) = S.filter fun i : Fin n ↦ (i : ℕ) ≠ 0 := by
  ext i
  simp only [mem_support, val_indicatorMax, Finset.mem_filter]
  split_ifs with h <;> simp [h]

/-- `support` is monotone on `InversionSequence n`. -/
theorem support_mono : Monotone (support (n := n)) := by
  intro ρ₁ ρ₂ h i hi
  rw [mem_support] at hi ⊢
  have hle : (ρ₁ i : ℕ) ≤ (ρ₂ i : ℕ) := h i
  omega

/-- Every inversion sequence is bounded above by `indicatorMax (support ρ)`. -/
theorem le_indicatorMax_support (ρ : InversionSequence n) :
    ρ ≤ indicatorMax (support ρ) := by
  intro i
  change (ρ i : ℕ) ≤ ((indicatorMax (support ρ)) i : ℕ)
  rw [val_indicatorMax]
  split_ifs with hi
  · exact val_le_coe ρ i
  · have hzero : (ρ i : ℕ) = 0 := not_not.mp (mt mem_support.mpr hi)
    omega

/-- The support of `indicatorMax S` has cardinality at most `S.card`. -/
theorem card_support_indicatorMax_le (S : Finset (Fin n)) :
    (support (indicatorMax S)).card ≤ S.card := by
  rw [support_indicatorMax]
  exact Finset.card_filter_le S _

end Support

section ZeroOne

variable {n : ℕ}

/-- Predicate stating that every coordinate of `ρ` belongs to `{0, 1}`. -/
def IsZeroOne {n : ℕ} (ρ : InversionSequence n) : Prop :=
  ∀ i : Fin n, (ρ i : ℕ) ≤ 1

/-- Definitional unfolding of `IsZeroOne`. -/
theorem isZeroOne_def (ρ : InversionSequence n) :
    IsZeroOne ρ = (∀ i : Fin n, (ρ i : ℕ) ≤ 1) := rfl

/-- Coordinatewise characterization of `IsZeroOne`. -/
@[simp, grind =] theorem isZeroOne_iff {ρ : InversionSequence n} :
    IsZeroOne ρ ↔ ∀ i : Fin n, (ρ i : ℕ) ≤ 1 := Iff.rfl

/-- An inversion sequence is binary (`{0, 1}`-valued) if and only if it is at most
`constCap n 1`. -/
theorem isZeroOne_iff_le_constCap_one (ρ : InversionSequence n) :
    IsZeroOne ρ ↔ ρ ≤ constCap n 1 := by
  constructor
  · intro h i
    change (ρ i : ℕ) ≤ ((constCap n 1) i : ℕ)
    rw [val_constCap]
    exact le_min (h i) (val_le_coe ρ i)
  · intro h i
    have hi : (ρ i : ℕ) ≤ ((constCap n 1) i : ℕ) := h i
    rw [val_constCap] at hi
    exact hi.trans (min_le_left 1 (i : ℕ))

/-- The bottom inversion sequence is binary. -/
theorem isZeroOne_bot : IsZeroOne (⊥ : InversionSequence n) :=
  fun i ↦ by rw [bot_apply]; exact Nat.zero_le 1

/-- `constCap n 1` is binary for every `n`. -/
theorem isZeroOne_constCap_one (n : ℕ) : IsZeroOne (constCap n 1) :=
  (isZeroOne_iff_le_constCap_one (constCap n 1)).mpr le_rfl

/-- `IsZeroOne` is downward closed in `InversionSequence n`. -/
theorem isZeroOne_of_le {ρ₁ ρ₂ : InversionSequence n} (h : ρ₁ ≤ ρ₂) (h₂ : IsZeroOne ρ₂) :
    IsZeroOne ρ₁ :=
  fun i ↦ le_trans (h i) (h₂ i)

end ZeroOne

section FilteringBridge

variable {n : ℕ}

/-- In the finite lattice `InversionSequence n`, a subset is filtering if and only if it is empty
or principal filtering (`Set.Ici ρ`). -/
theorem isFilteringSubset_iff_empty_or_principal_invSeq {F : Set (InversionSequence n)} :
    IsFilteringSubset F ↔ F = ∅ ∨ IsPrincipalFilteringSubset F :=
  isFilteringSubset_iff_empty_or_principal

/-- A subset of `InversionSequence n` is filtering if and only if it is an upper set closed under
binary meets `⊓`. -/
theorem isFilteringSubset_iff_isUpperSet_and_inf_mem_invSeq {F : Set (InversionSequence n)} :
    IsFilteringSubset F ↔
      IsUpperSet F ∧ ∀ ⦃x y : InversionSequence n⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F :=
  isFilteringSubset_iff_isUpperSet_and_inf_mem

/-- The upper closure of a singleton `{ρ}` in `InversionSequence n` is the principal upper ray
`Set.Ici ρ`. -/
theorem upperClosure_singleton_eq_Ici (ρ : InversionSequence n) :
    (upperClosure ({ρ} : Set (InversionSequence n)) : Set (InversionSequence n)) =
      Set.Ici ρ := by
  rw [upperClosure_singleton, UpperSet.coe_Ici]

end FilteringBridge

section Witnesses

/-- For every `n ≥ 2`, `InversionSequence n` is nontrivial (witnessed by `⊥ ≠ ⊤`). -/
theorem nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (InversionSequence n) := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hval := congrArg (fun ρ : InversionSequence n ↦ (ρ ⟨1, by omega⟩ : ℕ)) h
  rw [bot_apply, top_apply] at hval
  exact Nat.zero_ne_one hval

/-- Explicit coatom witness `011` in `InversionSequence 3`, obtained from `⊤` by decrementing
coordinate `2` to `1`. -/
def coatomWitness3 : InversionSequence 3 :=
  update (⊤ : InversionSequence 3) (2 : Fin 3) ⟨1, by decide⟩

/-- Definitional unfolding of `coatomWitness3`. -/
theorem coatomWitness3_def :
    coatomWitness3 = update (⊤ : InversionSequence 3) (2 : Fin 3) ⟨1, by decide⟩ := rfl

/-- `coatomWitness3` has rank `2`. -/
theorem rank_coatomWitness3 : rank coatomWitness3 = 2 := by
  have h := rank_update (⊤ : InversionSequence 3) (2 : Fin 3) ⟨1, by decide⟩
  rw [← coatomWitness3_def, rank_top, top_apply] at h
  change rank coatomWitness3 + 2 = (3 : ℕ).choose 2 + 1 at h
  have hchoose : (3 : ℕ).choose 2 = 3 := by decide
  omega

/-- `coatomWitness3` is a coatom of `InversionSequence 3`. -/
theorem isCoatom_coatomWitness3 : IsCoatom coatomWitness3 := by
  rw [isCoatom_iff_rank_eq, rank_coatomWitness3]
  decide

/-- The bottom element `⊥` of `InversionSequence 3` is not a coatom. -/
theorem not_isCoatom_bot_three : ¬ IsCoatom (⊥ : InversionSequence 3) := by
  rw [isCoatom_iff_rank_eq, rank_bot]
  decide

/-- `constCap 3 1` is a binary (`IsZeroOne`) inversion sequence in `InversionSequence 3`. -/
theorem isZeroOne_constCap_one_three : IsZeroOne (constCap 3 1) :=
  isZeroOne_constCap_one 3

/-- The top element `⊤` of `InversionSequence 3` is not binary (`¬ IsZeroOne`). -/
theorem not_isZeroOne_top_three : ¬ IsZeroOne (⊤ : InversionSequence 3) := by
  intro h
  have h2 := h (2 : Fin 3)
  rw [top_apply] at h2
  change 2 ≤ 1 at h2
  omega

/-- Non-principal upper set `{011, 002, 012}` in `InversionSequence 3`, generated by the two
incomparable coatoms `011` (`coatomWitness3`) and `002`. -/
def nonPrincipalUpperWitness3 : Set (InversionSequence 3) :=
  Set.Ici coatomWitness3 ∪ Set.Ici (update (⊤ : InversionSequence 3) (1 : Fin 3) 0)

/-- Definitional unfolding of `nonPrincipalUpperWitness3`. -/
theorem nonPrincipalUpperWitness3_def :
    nonPrincipalUpperWitness3 =
      Set.Ici coatomWitness3 ∪ Set.Ici (update (⊤ : InversionSequence 3) (1 : Fin 3) 0) := rfl

/-- Membership criterion for `nonPrincipalUpperWitness3`. -/
@[simp, grind =] theorem mem_nonPrincipalUpperWitness3_iff {ρ : InversionSequence 3} :
    ρ ∈ nonPrincipalUpperWitness3 ↔
      coatomWitness3 ≤ ρ ∨ update (⊤ : InversionSequence 3) (1 : Fin 3) 0 ≤ ρ := Iff.rfl

/-- `nonPrincipalUpperWitness3` is an upper set in `InversionSequence 3`. -/
theorem isUpperSet_nonPrincipalUpperWitness3 : IsUpperSet nonPrincipalUpperWitness3 :=
  (IsUpperSet.Ici coatomWitness3).union
    (IsUpperSet.Ici (update (⊤ : InversionSequence 3) (1 : Fin 3) 0))

/-- `nonPrincipalUpperWitness3` is nonempty. -/
theorem nonempty_nonPrincipalUpperWitness3 : nonPrincipalUpperWitness3.Nonempty :=
  ⟨coatomWitness3, Set.mem_union_left _ Set.self_mem_Ici⟩

/-- `nonPrincipalUpperWitness3` is not a principal filtering subset of `InversionSequence 3`. -/
theorem not_isPrincipalFilteringSubset_nonPrincipalUpperWitness3 :
    ¬ IsPrincipalFilteringSubset nonPrincipalUpperWitness3 := by
  rintro ⟨ρ, hρ⟩
  have h1 : ρ ≤ coatomWitness3 := by
    have hmem : coatomWitness3 ∈ Set.Ici ρ :=
      hρ ▸ Set.mem_union_left _ Set.self_mem_Ici
    exact hmem
  have h2 : ρ ≤ update (⊤ : InversionSequence 3) (1 : Fin 3) 0 := by
    have hmem : update (⊤ : InversionSequence 3) (1 : Fin 3) 0 ∈ Set.Ici ρ :=
      hρ ▸ Set.mem_union_right _ Set.self_mem_Ici
    exact hmem
  have hρ_mem : ρ ∈ nonPrincipalUpperWitness3 := hρ.symm ▸ Set.self_mem_Ici
  have hρ1 : (ρ (1 : Fin 3) : ℕ) ≤ 0 := by
    have := h2 (1 : Fin 3)
    rw [update_self] at this
    exact this
  have hρ2 : (ρ (2 : Fin 3) : ℕ) ≤ 1 := by
    have := h1 (2 : Fin 3)
    rw [coatomWitness3_def, update_self] at this
    exact this
  rcases mem_nonPrincipalUpperWitness3_iff.mp hρ_mem with hc1 | hc2
  · have hle : (coatomWitness3 (1 : Fin 3) : ℕ) ≤ (ρ (1 : Fin 3) : ℕ) := hc1 (1 : Fin 3)
    have hc1_val : (coatomWitness3 (1 : Fin 3) : ℕ) = 1 := by
      rw [coatomWitness3_def, update_of_ne (h := by decide), top_apply]
      rfl
    omega
  · have hle : ((update (⊤ : InversionSequence 3) (1 : Fin 3) 0) (2 : Fin 3) : ℕ) ≤
        (ρ (2 : Fin 3) : ℕ) := hc2 (2 : Fin 3)
    have hc2_val : ((update (⊤ : InversionSequence 3) (1 : Fin 3) 0) (2 : Fin 3) : ℕ) = 2 := by
      rw [update_of_ne (h := by decide), top_apply]
      rfl
    omega

/-- `nonPrincipalUpperWitness3` is not a filtering subset of `InversionSequence 3`. -/
theorem not_isFilteringSubset_nonPrincipalUpperWitness3 :
    ¬ IsFilteringSubset nonPrincipalUpperWitness3 := fun hF ↦ by
  rcases isFilteringSubset_iff_empty_or_principal_invSeq.mp hF with hemp | hprinc
  · exact nonempty_nonPrincipalUpperWitness3.ne_empty hemp
  · exact not_isPrincipalFilteringSubset_nonPrincipalUpperWitness3 hprinc

end Witnesses

end InversionSequence

end Combinatorics
