module

public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Cycle-Type Characterizations and Small-Degree Derangements

This module establishes general cycle-type, conjugacy, order, and sign characterizations of
fixed-point-free permutations (`derangements`), together with explicit classifications of
derangements of small finite degrees $n \in \{2, 3, 4\}$:

- On arbitrary types, derangements are non-identity on nonempty domains
  (`Equiv.Perm.ne_one_of_mem_derangements`), invariant under conjugation
  (`Equiv.Perm.IsConj.mem_derangements_iff`), and have order at least $2$ on finite nonempty types
  (`Equiv.Perm.two_le_orderOf_of_mem_derangements`).
- On finite types, fixed-point-freeness is characterized by `σ.cycleType.sum = Fintype.card α`
  (`Equiv.Perm.mem_derangements_iff_sum_cycleType_eq_card`), transferring across equal cycle types
  and equal cardinalities (`Equiv.Perm.mem_derangements_congr_of_cycleType_eq`,
  `Equiv.Perm.mem_derangements_iff_of_cycleType_eq`) and yielding positive cycle count
  (`Equiv.Perm.card_cycleType_pos_of_mem_derangements`) and the cycle-count sign formula
  (`Equiv.Perm.sign_of_mem_derangements`).
- On $\mathrm{Fin}\ 2$ and $\mathrm{Fin}\ 3$, the derangement sets equal $\{`Equiv.swap`\ 0\ 1\}$
  (`Equiv.Perm.toFinset_derangements_two`, `Equiv.Perm.mem_derangements_fin_two_iff`) and
  $\{`finRotate`\ 3, (`finRotate`\ 3)^{-1}\}$ (`Equiv.Perm.toFinset_derangements_three`,
  `Equiv.Perm.mem_derangements_fin_three_iff`), where every derangement of $\mathrm{Fin}\ 3$ is an
  even $3$-cycle (`Equiv.Perm.cycleType_of_mem_derangements_fin_three`,
  `Equiv.Perm.isThreeCycle_of_mem_derangements_fin_three`,
  `Equiv.Perm.sign_of_mem_derangements_fin_three`).
- On $\mathrm{Fin}\ 4$, the $9$ derangements (`Equiv.Perm.card_derangements_fin4`) partition
  disjointly (`Equiv.Perm.mem_derangements_fin4_iff`,
  `Equiv.Perm.not_isFin4FourCycle_and_isFin4DoubleTransposition`) into $6$ odd $4$-cycles of cycle
  type $\{4\}$ conjugate to `finRotate` $4$ (`Equiv.Perm.IsFin4FourCycle`,
  `Equiv.Perm.card_fourCycles_fin4`, `Equiv.Perm.isFin4FourCycle_iff_cycleType_eq`,
  `Equiv.Perm.isFin4FourCycle_iff_isConj_finRotate`) and $3$ even double transpositions of cycle
  type $\{2, 2\}$ conjugate to `Equiv.Perm.fin4DoubleSwap`
  (`Equiv.Perm.IsFin4DoubleTransposition`, `Equiv.Perm.card_doubleTranspositions_fin4`,
  `Equiv.Perm.isFin4DoubleTransposition_iff_cycleType_eq`,
  `Equiv.Perm.isFin4DoubleTransposition_iff_isConj_fin4DoubleSwap`).

## Main declarations

- `Equiv.Perm.ne_one_of_mem_derangements`, `Equiv.Perm.IsConj.mem_derangements_iff`,
  `Equiv.Perm.two_le_orderOf_of_mem_derangements`,
  `Equiv.Perm.mem_derangements_iff_sum_cycleType_eq_card`,
  `Equiv.Perm.card_cycleType_pos_of_mem_derangements`,
  `Equiv.Perm.mem_derangements_congr_of_cycleType_eq`,
  `Equiv.Perm.mem_derangements_iff_of_cycleType_eq`, `Equiv.Perm.sign_of_mem_derangements`:
  general conjugacy, order, cycle-type, and sign characterizations of derangements.
- `Equiv.Perm.toFinset_derangements_two`, `Equiv.Perm.mem_derangements_fin_two_iff`,
  `Equiv.Perm.toFinset_derangements_three`, `Equiv.Perm.mem_derangements_fin_three_iff`,
  `Equiv.Perm.cycleType_of_mem_derangements_fin_three`,
  `Equiv.Perm.isThreeCycle_of_mem_derangements_fin_three`,
  `Equiv.Perm.sign_of_mem_derangements_fin_three`: explicit derangement classifications on
  $\mathrm{Fin}\ 2$ and $\mathrm{Fin}\ 3$.
- `Equiv.Perm.fin4DoubleSwap`, `Equiv.Perm.IsFin4FourCycle`,
  `Equiv.Perm.IsFin4DoubleTransposition`: the standard double transposition $(0\ 1)(2\ 3)$ and
  predicates for $4$-cycles and double transpositions on $\mathrm{Fin}\ 4$.
- `Equiv.Perm.card_derangements_fin4`, `Equiv.Perm.card_fourCycles_fin4`,
  `Equiv.Perm.card_doubleTranspositions_fin4`, `Equiv.Perm.mem_derangements_fin4_iff`,
  `Equiv.Perm.isFin4FourCycle_iff_cycleType_eq`, `Equiv.Perm.sign_of_isFin4FourCycle`,
  `Equiv.Perm.isFin4DoubleTransposition_iff_cycleType_eq`,
  `Equiv.Perm.sign_of_isFin4DoubleTransposition`,
  `Equiv.Perm.isFin4FourCycle_iff_isConj_finRotate`,
  `Equiv.Perm.isFin4FourCycle_iff_exists_conj_finRotate`,
  `Equiv.Perm.isFin4DoubleTransposition_iff_isConj_fin4DoubleSwap`,
  `Equiv.Perm.isFin4DoubleTransposition_iff_exists_conj_fin4DoubleSwap`,
  `Equiv.Perm.exists_conj_finRotate_or_fin4DoubleSwap_of_mem_derangements`: cardinality,
  disjoint-dichotomy, cycle-type, sign, and conjugacy classifications of derangements of
  $\mathrm{Fin}\ 4$.

## References

* Mario Midence-Ordóñez, *A bijection between vertices of rank 1 in increasing trees and
  derangements*, arXiv:2210.05016 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

/-! ### General Cycle-Type Characterizations of Derangements -/

section General

/-- On a nonempty type $\alpha$, no derangement equals the identity permutation $1$. -/
theorem ne_one_of_mem_derangements {α : Type*} [Nonempty α] {σ : Perm α}
    (hσ : σ ∈ derangements α) : σ ≠ 1 := by
  rintro rfl
  obtain ⟨x⟩ := ‹Nonempty α›
  exact hσ x rfl

private lemma conj_mem_derangements {α : Type*} {σ : Perm α} (hσ : σ ∈ derangements α)
    (c : Perm α) : c * σ * c⁻¹ ∈ derangements α := by
  intro x hx
  have h : (c⁻¹ * (c * σ * c⁻¹)) x = c⁻¹ x := by rw [mul_apply, hx]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_apply] at h
  exact hσ (c⁻¹ x) h

/-- Conjugation in $\mathrm{Perm}(\alpha)$ preserves membership in `derangements`: conjugate
permutations are simultaneously derangements or non-derangements. -/
theorem IsConj.mem_derangements_iff {α : Type*} {σ τ : Perm α} (h : IsConj σ τ) :
    σ ∈ derangements α ↔ τ ∈ derangements α := by
  refine ⟨fun hσ ↦ ?_, fun hτ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := isConj_iff.mp h
    exact conj_mem_derangements hσ c
  · obtain ⟨c, rfl⟩ := isConj_iff.mp h.symm
    exact conj_mem_derangements hτ c

/-- Every derangement of a finite nonempty type $\alpha$ has multiplicative order at least $2$. -/
theorem two_le_orderOf_of_mem_derangements {α : Type*} [Finite α] [Nonempty α] {σ : Perm α}
    (hσ : σ ∈ derangements α) : 2 ≤ orderOf σ := by
  have hpos : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  have hne : orderOf σ ≠ 1 := mt orderOf_eq_one_iff.mp (ne_one_of_mem_derangements hσ)
  omega

end General

section CycleType

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A permutation $\sigma$ of a finite type $\alpha$ is a derangement if and only if the lengths in
its cycle type sum to $|\alpha|$. -/
theorem mem_derangements_iff_sum_cycleType_eq_card {σ : Perm α} :
    σ ∈ derangements α ↔ σ.cycleType.sum = Fintype.card α := by
  rw [sum_cycleType, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  exact forall_congr' fun _ ↦ mem_supportFinset_iff.symm

/-- Every derangement of a finite nonempty type $\alpha$ has at least one cycle in its cycle
decomposition (`0 < σ.cycleType.card`). -/
theorem card_cycleType_pos_of_mem_derangements [Nonempty α] {σ : Perm α}
    (hσ : σ ∈ derangements α) : 0 < σ.cycleType.card :=
  card_cycleType_pos.mpr (ne_one_of_mem_derangements hσ)

/-- The sign of a derangement $\sigma$ of a finite type $\alpha$ equals
$(-1)^{|\alpha| + c(\sigma)}$, where $c(\sigma)$ is the number of disjoint cycles of $\sigma$. -/
theorem sign_of_mem_derangements {σ : Perm α} (hσ : σ ∈ derangements α) :
    Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card α + σ.cycleType.card) := by
  rw [sign_of_cycleType, mem_derangements_iff_sum_cycleType_eq_card.mp hσ]

end CycleType

/-- Between finite types $\alpha$ and $\beta$ of equal cardinality, permutations with equal cycle
types are simultaneously derangements or non-derangements. -/
theorem mem_derangements_congr_of_cycleType_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {σ : Perm α} {τ : Perm β}
    (hcard : Fintype.card α = Fintype.card β) (hcyc : σ.cycleType = τ.cycleType) :
    σ ∈ derangements α ↔ τ ∈ derangements β := by
  rw [mem_derangements_iff_sum_cycleType_eq_card, mem_derangements_iff_sum_cycleType_eq_card,
    hcyc, hcard]

section CycleTypeSame

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On a finite type $\alpha$, permutations with equal cycle types are simultaneously derangements
or non-derangements. -/
theorem mem_derangements_iff_of_cycleType_eq {σ τ : Perm α} (hcyc : σ.cycleType = τ.cycleType) :
    σ ∈ derangements α ↔ τ ∈ derangements α :=
  mem_derangements_congr_of_cycleType_eq rfl hcyc

end CycleTypeSame

/-! ### Small-Degree Classifications ($n = 2$ and $n = 3$) -/

section SmallDegree

/-- The finite set of derangements of $\mathrm{Fin}\ 2$ consists solely of the transposition
exchanging $0$ and $1$. -/
theorem toFinset_derangements_two :
    (derangements (Fin 2)).toFinset = {Equiv.swap 0 1} := by
  decide

/-- A permutation of $\mathrm{Fin}\ 2$ is a derangement if and only if it equals the transposition
exchanging $0$ and $1$. -/
theorem mem_derangements_fin_two_iff (σ : Perm (Fin 2)) :
    σ ∈ derangements (Fin 2) ↔ σ = Equiv.swap 0 1 := by
  rw [← Set.mem_toFinset, toFinset_derangements_two, Finset.mem_singleton]

/-- The finite set of derangements of $\mathrm{Fin}\ 3$ consists of the cyclic shift `finRotate` $3$
and its inverse. -/
theorem toFinset_derangements_three :
    (derangements (Fin 3)).toFinset = {finRotate 3, (finRotate 3)⁻¹} := by
  decide

/-- A permutation of $\mathrm{Fin}\ 3$ is a derangement if and only if it equals `finRotate` $3$ or
its inverse. -/
theorem mem_derangements_fin_three_iff (σ : Perm (Fin 3)) :
    σ ∈ derangements (Fin 3) ↔ σ = finRotate 3 ∨ σ = (finRotate 3)⁻¹ := by
  rw [← Set.mem_toFinset, toFinset_derangements_three, Finset.mem_insert, Finset.mem_singleton]

/-- Every derangement of $\mathrm{Fin}\ 3$ has cycle type $\{3\}$. -/
theorem cycleType_of_mem_derangements_fin_three {σ : Perm (Fin 3)}
    (hσ : σ ∈ derangements (Fin 3)) : σ.cycleType = {3} := by
  rcases (mem_derangements_fin_three_iff σ).mp hσ with rfl | rfl
  · exact cycleType_finRotate
  · rw [cycleType_inv]
    exact cycleType_finRotate

/-- Every derangement of $\mathrm{Fin}\ 3$ is a $3$-cycle (`Equiv.Perm.IsThreeCycle`). -/
theorem isThreeCycle_of_mem_derangements_fin_three {σ : Perm (Fin 3)}
    (hσ : σ ∈ derangements (Fin 3)) : σ.IsThreeCycle :=
  cycleType_of_mem_derangements_fin_three hσ

/-- Every derangement of $\mathrm{Fin}\ 3$ is an even permutation (`Perm.sign σ = 1`). -/
theorem sign_of_mem_derangements_fin_three {σ : Perm (Fin 3)}
    (hσ : σ ∈ derangements (Fin 3)) : Perm.sign σ = 1 :=
  (isThreeCycle_of_mem_derangements_fin_three hσ).sign

end SmallDegree

/-! ### Four-Element Derangement Classification ($n = 4$) -/

section Fin4

/-- The standard product of two disjoint transpositions $(0\ 1)(2\ 3)$ in
$\mathrm{Perm}(\mathrm{Fin}\ 4)$. -/
def fin4DoubleSwap : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Definitional unfolding of `Equiv.Perm.fin4DoubleSwap` as $(0\ 1)(2\ 3)$. -/
lemma fin4DoubleSwap_def : fin4DoubleSwap = Equiv.swap 0 1 * Equiv.swap 2 3 := rfl

/-- Evaluation of `Equiv.Perm.fin4DoubleSwap` at $0$. -/
@[simp, grind =]
lemma fin4DoubleSwap_zero : fin4DoubleSwap 0 = 1 := by decide

/-- Evaluation of `Equiv.Perm.fin4DoubleSwap` at $1$. -/
@[simp, grind =]
lemma fin4DoubleSwap_one : fin4DoubleSwap 1 = 0 := by decide

/-- Evaluation of `Equiv.Perm.fin4DoubleSwap` at $2$. -/
@[simp, grind =]
lemma fin4DoubleSwap_two : fin4DoubleSwap 2 = 3 := by decide

/-- Evaluation of `Equiv.Perm.fin4DoubleSwap` at $3$. -/
@[simp, grind =]
lemma fin4DoubleSwap_three : fin4DoubleSwap 3 = 2 := by decide

/-- `Equiv.Perm.fin4DoubleSwap` is pointwise involutive on $\mathrm{Fin}\ 4$. -/
@[simp, grind =]
lemma fin4DoubleSwap_apply_apply (i : Fin 4) : fin4DoubleSwap (fin4DoubleSwap i) = i := by
  revert i
  decide

/-- `Equiv.Perm.fin4DoubleSwap` squares to the identity permutation $1$. -/
@[simp, grind =]
lemma fin4DoubleSwap_mul_self : fin4DoubleSwap * fin4DoubleSwap = 1 := by decide

/-- `Equiv.Perm.fin4DoubleSwap` equals its own inverse in $\mathrm{Perm}(\mathrm{Fin}\ 4)$. -/
@[simp, grind =]
lemma fin4DoubleSwap_inv : fin4DoubleSwap⁻¹ = fin4DoubleSwap := by decide

/-- `Equiv.Perm.fin4DoubleSwap` has cycle type $\{2, 2\}$. -/
@[simp]
lemma cycleType_fin4DoubleSwap : fin4DoubleSwap.cycleType = {2, 2} := by
  rw [fin4DoubleSwap_def]
  exact cycleType_swap_mul_swap_of_nodup (by decide)

/-- `Equiv.Perm.fin4DoubleSwap` is an even permutation (`Perm.sign fin4DoubleSwap = 1`). -/
@[simp]
lemma sign_fin4DoubleSwap : Perm.sign fin4DoubleSwap = 1 := by decide

/-- A permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\ 4)$ is a $4$-cycle if it is a derangement
of $\mathrm{Fin}\ 4$ and satisfies $\sigma(\sigma(0)) \ne 0$. -/
def IsFin4FourCycle (σ : Perm (Fin 4)) : Prop :=
  σ ∈ derangements (Fin 4) ∧ σ (σ 0) ≠ 0

/-- Definitional unfolding of `Equiv.Perm.IsFin4FourCycle`. -/
lemma isFin4FourCycle_def (σ : Perm (Fin 4)) :
    IsFin4FourCycle σ = (σ ∈ derangements (Fin 4) ∧ σ (σ 0) ≠ 0) := rfl

/-- Characterization of `Equiv.Perm.IsFin4FourCycle` by fixed-point-freeness and
$\sigma(\sigma(0)) \ne 0$. -/
@[simp, grind =]
lemma isFin4FourCycle_iff (σ : Perm (Fin 4)) :
    IsFin4FourCycle σ ↔ σ ∈ derangements (Fin 4) ∧ σ (σ 0) ≠ 0 := Iff.rfl

/-- Decidability of `Equiv.Perm.IsFin4FourCycle`. -/
instance instDecidablePredIsFin4FourCycle : DecidablePred IsFin4FourCycle :=
  fun σ ↦ decidable_of_iff (σ ∈ derangements (Fin 4) ∧ σ (σ 0) ≠ 0) (isFin4FourCycle_iff σ).symm

/-- A permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\ 4)$ is a product of two disjoint
transpositions if it is a derangement of $\mathrm{Fin}\ 4$ and satisfies $\sigma(\sigma(i)) = i$
for every $i \in \mathrm{Fin}\ 4$. -/
def IsFin4DoubleTransposition (σ : Perm (Fin 4)) : Prop :=
  σ ∈ derangements (Fin 4) ∧ ∀ i : Fin 4, σ (σ i) = i

/-- Definitional unfolding of `Equiv.Perm.IsFin4DoubleTransposition`. -/
lemma isFin4DoubleTransposition_def (σ : Perm (Fin 4)) :
    IsFin4DoubleTransposition σ = (σ ∈ derangements (Fin 4) ∧ ∀ i : Fin 4, σ (σ i) = i) := rfl

/-- Characterization of `Equiv.Perm.IsFin4DoubleTransposition` by fixed-point-freeness and
pointwise involutivity. -/
@[simp, grind =]
lemma isFin4DoubleTransposition_iff (σ : Perm (Fin 4)) :
    IsFin4DoubleTransposition σ ↔ σ ∈ derangements (Fin 4) ∧ ∀ i : Fin 4, σ (σ i) = i := Iff.rfl

/-- Decidability of `Equiv.Perm.IsFin4DoubleTransposition`. -/
instance instDecidablePredIsFin4DoubleTransposition : DecidablePred IsFin4DoubleTransposition :=
  fun σ ↦ decidable_of_iff (σ ∈ derangements (Fin 4) ∧ ∀ i : Fin 4, σ (σ i) = i)
    (isFin4DoubleTransposition_iff σ).symm

/-- The cyclic shift `finRotate` $4$ on $\mathrm{Fin}\ 4$ is a derangement. -/
lemma finRotate_four_mem_derangements : finRotate 4 ∈ derangements (Fin 4) := by decide

/-- The cyclic shift `finRotate` $4$ on $\mathrm{Fin}\ 4$ satisfies `Equiv.Perm.IsFin4FourCycle`. -/
lemma isFin4FourCycle_finRotate_four : IsFin4FourCycle (finRotate 4) := by decide

/-- The standard double transposition `Equiv.Perm.fin4DoubleSwap` is a derangement of
$\mathrm{Fin}\ 4$. -/
lemma fin4DoubleSwap_mem_derangements : fin4DoubleSwap ∈ derangements (Fin 4) := by decide

/-- The standard double transposition `Equiv.Perm.fin4DoubleSwap` satisfies
`Equiv.Perm.IsFin4DoubleTransposition`. -/
lemma isFin4DoubleTransposition_fin4DoubleSwap : IsFin4DoubleTransposition fin4DoubleSwap := by
  decide

/-- Non-vacuity witness: `derangements` is inhabited on $\mathrm{Fin}\ 4$. -/
lemma exists_mem_derangements_fin4 : ∃ σ : Perm (Fin 4), σ ∈ derangements (Fin 4) :=
  ⟨finRotate 4, finRotate_four_mem_derangements⟩

/-- Non-tautology witness: the transposition exchanging $0$ and $1$ on $\mathrm{Fin}\ 4$ is a
non-identity permutation that is not a derangement. -/
lemma exists_notMem_derangements_fin4 : ∃ σ : Perm (Fin 4), σ ∉ derangements (Fin 4) :=
  ⟨Equiv.swap 0 1, by decide⟩

/-- Non-vacuity witness: `Equiv.Perm.IsFin4FourCycle` is satisfiable on $\mathrm{Fin}\ 4$. -/
lemma exists_isFin4FourCycle : ∃ σ : Perm (Fin 4), IsFin4FourCycle σ :=
  ⟨finRotate 4, isFin4FourCycle_finRotate_four⟩

/-- Non-tautology witness: `Equiv.Perm.fin4DoubleSwap` does not satisfy
`Equiv.Perm.IsFin4FourCycle`. -/
lemma exists_not_isFin4FourCycle : ∃ σ : Perm (Fin 4), ¬ IsFin4FourCycle σ :=
  ⟨fin4DoubleSwap, by decide⟩

/-- Non-vacuity witness: `Equiv.Perm.IsFin4DoubleTransposition` is satisfiable on
$\mathrm{Fin}\ 4$. -/
lemma exists_isFin4DoubleTransposition : ∃ σ : Perm (Fin 4), IsFin4DoubleTransposition σ :=
  ⟨fin4DoubleSwap, isFin4DoubleTransposition_fin4DoubleSwap⟩

/-- Non-tautology witness: `finRotate` $4$ does not satisfy
`Equiv.Perm.IsFin4DoubleTransposition`. -/
lemma exists_not_isFin4DoubleTransposition : ∃ σ : Perm (Fin 4), ¬ IsFin4DoubleTransposition σ :=
  ⟨finRotate 4, by decide⟩

/-- There are exactly $9$ derangements in $\mathrm{Perm}(\mathrm{Fin}\ 4)$. -/
theorem card_derangements_fin4 : (derangements (Fin 4)).toFinset.card = 9 := by
  rw [Set.toFinset_card, card_derangements_eq_numDerangements, Fintype.card_fin]
  rfl

/-- There are exactly $6$ four-cycles in $\mathrm{Perm}(\mathrm{Fin}\ 4)$. -/
theorem card_fourCycles_fin4 : (Finset.univ.filter IsFin4FourCycle).card = 6 := by
  decide

/-- There are exactly $3$ products of two disjoint transpositions in
$\mathrm{Perm}(\mathrm{Fin}\ 4)$. -/
theorem card_doubleTranspositions_fin4 :
    (Finset.univ.filter IsFin4DoubleTransposition).card = 3 := by
  decide

/-- Every derangement of $\mathrm{Fin}\ 4$ is either a $4$-cycle or a product of two disjoint
transpositions. -/
theorem isFin4FourCycle_or_isFin4DoubleTransposition_of_mem_derangements {σ : Perm (Fin 4)}
    (hσ : σ ∈ derangements (Fin 4)) :
    IsFin4FourCycle σ ∨ IsFin4DoubleTransposition σ := by
  revert hσ σ
  decide

/-- No permutation of $\mathrm{Fin}\ 4$ is simultaneously a $4$-cycle and a product of two disjoint
transpositions. -/
theorem not_isFin4FourCycle_and_isFin4DoubleTransposition (σ : Perm (Fin 4)) :
    ¬ (IsFin4FourCycle σ ∧ IsFin4DoubleTransposition σ) := by
  rintro ⟨⟨_, hne⟩, _, hinv⟩
  exact hne (hinv 0)

/-- A permutation of $\mathrm{Fin}\ 4$ is a derangement if and only if it is either a $4$-cycle or
a product of two disjoint transpositions. -/
theorem mem_derangements_fin4_iff (σ : Perm (Fin 4)) :
    σ ∈ derangements (Fin 4) ↔ IsFin4FourCycle σ ∨ IsFin4DoubleTransposition σ :=
  ⟨isFin4FourCycle_or_isFin4DoubleTransposition_of_mem_derangements,
    fun h ↦ h.elim And.left And.left⟩

private lemma multiset_eq_four_or_two_two {m : Multiset ℕ} (hsum : m.sum = 4)
    (hge : ∀ c ∈ m, 2 ≤ c) : m = {4} ∨ m = {2, 2} := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hsum (by decide)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hm0
  have hmc : m = c ::ₘ m.erase c := (Multiset.cons_erase hc).symm
  have hc2 : 2 ≤ c := hge c hc
  have hsum' : c + (m.erase c).sum = 4 := by
    rw [← Multiset.sum_cons, ← hmc, hsum]
  by_cases h1 : m.erase c = 0
  · left
    have hc4 : c = 4 := by
      rw [h1, Multiset.sum_zero] at hsum'
      omega
    rw [hmc, h1, hc4]
    rfl
  · right
    obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero h1
    have hmd : m.erase c = d ::ₘ (m.erase c).erase d := (Multiset.cons_erase hd).symm
    have hd2 : 2 ≤ d := hge d (Multiset.mem_of_mem_erase hd)
    have hsum'' : c + (d + ((m.erase c).erase d).sum) = 4 := by
      rw [← Multiset.sum_cons, ← hmd, hsum']
    have hrem : (m.erase c).erase d = 0 := by
      by_contra h2
      obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero h2
      have he2 : 2 ≤ e :=
        hge e (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase he))
      have he_le : e ≤ ((m.erase c).erase d).sum := Multiset.le_sum_of_mem he
      omega
    have hcd : c = 2 ∧ d = 2 := by
      rw [hrem, Multiset.sum_zero] at hsum''
      omega
    rw [hmc, hmd, hrem, hcd.1, hcd.2]
    rfl

private lemma cycleType_eq_two_two_iff (σ : Perm (Fin 4)) :
    IsFin4DoubleTransposition σ ↔ σ.cycleType = {2, 2} := by
  constructor
  · rintro ⟨hder, hinv⟩
    have hsq : σ ^ 2 = 1 := by
      ext i : 1
      simpa only [sq, mul_apply, one_apply] using hinv i
    have hrep : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
      cycleType_of_pow_prime_eq_one hsq
    have hsum : σ.cycleType.sum = 4 := by
      simpa only [Fintype.card_fin] using mem_derangements_iff_sum_cycleType_eq_card.mp hder
    have hcard : σ.cycleType.card = 2 := by
      rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
      omega
    rw [hrep, hcard]
    rfl
  · intro hcyc
    rw [isFin4DoubleTransposition_iff]
    refine ⟨mem_derangements_iff_sum_cycleType_eq_card.mpr ?_, fun i ↦ ?_⟩
    · rw [hcyc]
      decide
    · have hsq : σ ^ 2 = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, hcyc]
        decide
      simpa only [sq, mul_apply, one_apply] using DFunLike.congr_fun hsq i

/-- A permutation of $\mathrm{Fin}\ 4$ satisfies `Equiv.Perm.IsFin4FourCycle` if and only if its
cycle type equals $\{4\}$. -/
theorem isFin4FourCycle_iff_cycleType_eq (σ : Perm (Fin 4)) :
    IsFin4FourCycle σ ↔ σ.cycleType = {4} := by
  constructor
  · intro h4
    have hsum : σ.cycleType.sum = 4 := by
      simpa only [Fintype.card_fin] using mem_derangements_iff_sum_cycleType_eq_card.mp h4.1
    rcases multiset_eq_four_or_two_two hsum (fun _ hc ↦ two_le_of_mem_cycleType hc) with h | h
    · exact h
    · exact False.elim (not_isFin4FourCycle_and_isFin4DoubleTransposition σ
        ⟨h4, (cycleType_eq_two_two_iff σ).mpr h⟩)
  · intro hcyc
    have hder : σ ∈ derangements (Fin 4) :=
      mem_derangements_iff_sum_cycleType_eq_card.mpr (by rw [hcyc]; decide)
    rcases isFin4FourCycle_or_isFin4DoubleTransposition_of_mem_derangements hder with h4 | h22
    · exact h4
    · have h22' : σ.cycleType = {2, 2} := (cycleType_eq_two_two_iff σ).mp h22
      rw [hcyc] at h22'
      exact False.elim ((by decide : ({4} : Multiset ℕ) ≠ {2, 2}) h22')

/-- Every $4$-cycle in $\mathrm{Perm}(\mathrm{Fin}\ 4)$ is an odd permutation
(`Perm.sign σ = -1`). -/
theorem sign_of_isFin4FourCycle {σ : Perm (Fin 4)} (hσ : IsFin4FourCycle σ) :
    Perm.sign σ = -1 := by
  rw [sign_of_cycleType, (isFin4FourCycle_iff_cycleType_eq σ).mp hσ]
  decide

/-- A permutation of $\mathrm{Fin}\ 4$ satisfies `Equiv.Perm.IsFin4DoubleTransposition` if and only
if its cycle type equals $\{2, 2\}$. -/
theorem isFin4DoubleTransposition_iff_cycleType_eq (σ : Perm (Fin 4)) :
    IsFin4DoubleTransposition σ ↔ σ.cycleType = {2, 2} :=
  cycleType_eq_two_two_iff σ

/-- Every product of two disjoint transpositions in $\mathrm{Perm}(\mathrm{Fin}\ 4)$ is an even
permutation (`Perm.sign σ = 1`). -/
theorem sign_of_isFin4DoubleTransposition {σ : Perm (Fin 4)} (hσ : IsFin4DoubleTransposition σ) :
    Perm.sign σ = 1 := by
  rw [sign_of_cycleType, (isFin4DoubleTransposition_iff_cycleType_eq σ).mp hσ]
  decide

/-- A permutation of $\mathrm{Fin}\ 4$ satisfies `Equiv.Perm.IsFin4FourCycle` if and only if it is
conjugate (`IsConj`) to `finRotate` $4$. -/
theorem isFin4FourCycle_iff_isConj_finRotate (σ : Perm (Fin 4)) :
    IsFin4FourCycle σ ↔ IsConj (finRotate 4) σ := by
  rw [isFin4FourCycle_iff_cycleType_eq, isConj_iff_cycleType_eq, cycleType_finRotate, eq_comm]

/-- A permutation of $\mathrm{Fin}\ 4$ satisfies `Equiv.Perm.IsFin4FourCycle` if and only if it is
of the form $\tau \cdot \mathrm{finRotate}\ 4 \cdot \tau^{-1}$ for some
$\tau \in \mathrm{Perm}(\mathrm{Fin}\ 4)$. -/
theorem isFin4FourCycle_iff_exists_conj_finRotate (σ : Perm (Fin 4)) :
    IsFin4FourCycle σ ↔ ∃ τ : Perm (Fin 4), σ = τ * finRotate 4 * τ⁻¹ := by
  rw [isFin4FourCycle_iff_isConj_finRotate, isConj_iff]
  simp only [eq_comm]

/-- A permutation of $\mathrm{Fin}\ 4$ satisfies `Equiv.Perm.IsFin4DoubleTransposition` if and only
if it is conjugate (`IsConj`) to `Equiv.Perm.fin4DoubleSwap`. -/
theorem isFin4DoubleTransposition_iff_isConj_fin4DoubleSwap (σ : Perm (Fin 4)) :
    IsFin4DoubleTransposition σ ↔ IsConj fin4DoubleSwap σ := by
  rw [isFin4DoubleTransposition_iff_cycleType_eq, isConj_iff_cycleType_eq,
    cycleType_fin4DoubleSwap, eq_comm]

/-- A permutation of $\mathrm{Fin}\ 4$ satisfies `Equiv.Perm.IsFin4DoubleTransposition` if and only
if it is of the form $\tau \cdot \mathrm{fin4DoubleSwap} \cdot \tau^{-1}$ for some
$\tau \in \mathrm{Perm}(\mathrm{Fin}\ 4)$. -/
theorem isFin4DoubleTransposition_iff_exists_conj_fin4DoubleSwap (σ : Perm (Fin 4)) :
    IsFin4DoubleTransposition σ ↔ ∃ τ : Perm (Fin 4), σ = τ * fin4DoubleSwap * τ⁻¹ := by
  rw [isFin4DoubleTransposition_iff_isConj_fin4DoubleSwap, isConj_iff]
  simp only [eq_comm]

/-- Every derangement of $\mathrm{Fin}\ 4$ is conjugate either to the cyclic shift `finRotate` $4$
or to the double transposition `Equiv.Perm.fin4DoubleSwap`. -/
theorem exists_conj_finRotate_or_fin4DoubleSwap_of_mem_derangements {σ : Perm (Fin 4)}
    (hσ : σ ∈ derangements (Fin 4)) :
    (∃ τ : Perm (Fin 4), σ = τ * finRotate 4 * τ⁻¹) ∨
      (∃ τ : Perm (Fin 4), σ = τ * fin4DoubleSwap * τ⁻¹) := by
  rcases isFin4FourCycle_or_isFin4DoubleTransposition_of_mem_derangements hσ with h4 | h22
  · exact Or.inl ((isFin4FourCycle_iff_exists_conj_finRotate σ).mp h4)
  · exact Or.inr ((isFin4DoubleTransposition_iff_exists_conj_fin4DoubleSwap σ).mp h22)

end Fin4

end Equiv.Perm
