module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Canonical Descending Tuple Rearrangement, Order-Statistic Duality, and Prefix-Sum Majorization

This module develops missing fixed-point and permutation characterizations for Mathlib's stable
descending sort permutation `Tuple.sortDesc`, defines the canonical descending rearrangement
`Tuple.descendingSort` on finite tuples $\mathrm{Fin}\,n \to \alpha$ over any `LinearOrder`, proves
reversal duality with `TauCeti.orderStatistic` alongside superlevel counting characterizations and
monotone covariance, exhibits concrete tie-breaking witnesses on $\mathrm{Fin}\,3$, and establishes
top-$k$ subset-sum and `TauCeti.prefixSum` majorization inequalities over linearly ordered
commutative additive monoids.

## Main declarations

- `Tuple.sortDesc_eq_refl_iff_antitone`, `Tuple.comp_eq_comp_sortDesc_iff_antitone`,
  `Tuple.sortDesc_perm`, `Tuple.sortDesc_revPerm`, `Tuple.sortDesc_rev`,
  `Tuple.sortDesc_comp_sortDesc`: fixed-point, permutation, reversal, and idempotence
  characterizations for `Tuple.sortDesc`.
- `Tuple.descendingSort`, `Tuple.descendingSort_def`, `Tuple.descendingSort_apply`,
  `Tuple.descendingSort_symm_apply`: canonical descending rearrangement
  $f^{\downarrow} = f \circ \mathrm{sortDesc}(f)$ of a tuple $f : \mathrm{Fin}\,n \to \alpha$.
- `Tuple.antitone_descendingSort`, `Tuple.descendingSort_le_of_le`,
  `Tuple.comp_eq_descendingSort_iff_antitone`, `Tuple.descendingSort_eq_self_iff_antitone`,
  `Tuple.descendingSort_comp_perm`, `Tuple.sortDesc_descendingSort`,
  `Tuple.descendingSort_descendingSort`, `Tuple.multiset_map_descendingSort`,
  `Tuple.range_descendingSort`, `Tuple.descendingSort_eq_comp_sort_comp_rev`: antitonicity,
  permutation invariance, idempotence, multiset and range preservation, and ascending-sort reversal
  factorization.
- `Tuple.descendingSort_apply_eq_orderStatistic_rev`, `Tuple.orderStatistic_eq_descendingSort_rev`,
  `Tuple.descendingSort_zero`, `Tuple.descendingSort_last`, `Tuple.le_descendingSort_iff`,
  `Tuple.lt_descendingSort_iff`, `Tuple.descendingSort_comp_of_monotone`: reversal duality with
  `TauCeti.orderStatistic`, extreme-entry formulas, superlevel counting characterizations, and
  commutation with monotone maps.
- `Tuple.sortDesc_fin_three_tie_example`, `Tuple.descendingSort_fin_three_tie_example`: concrete
  stable tie-breaking witnesses on $\mathrm{Fin}\,3 \to \mathbb{N}$.
- `Tuple.sum_comp_descendingSort`, `Tuple.sum_descendingSort`,
  `Tuple.sum_comp_embedding_le_sum_descendingSort`,
  `Tuple.sum_comp_embedding_le_prefixSum_descendingSort`,
  `Tuple.prefixSum_le_prefixSum_descendingSort`,
  `Tuple.prefixSum_comp_perm_le_prefixSum_descendingSort`,
  `Tuple.sum_castLE_le_sum_descendingSort`, `Tuple.sum_finset_le_sum_descendingSort`,
  `Tuple.sum_finset_le_prefixSum_descendingSort`,
  `Tuple.prefixSum_lt_prefixSum_descendingSort_fin_three_witness`: sum invariance, greedy top-$k$
  subset-sum and `TauCeti.prefixSum` majorization, and a strict-majorization witness on
  $\mathrm{Fin}\,3 \to \mathbb{Z}$.

## References

* Santiago Boza, Martin Křepela, Javier Soria, *Lorentz and Gale-Ryser theorems on general
  measure spaces*, arXiv:2103.04292 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section SortDescCharacterizations

namespace Tuple

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- The stable descending sort permutation `Tuple.sortDesc` of $f$ is the identity permutation if
and only if $f$ is antitone. -/
theorem sortDesc_eq_refl_iff_antitone {f : Fin n → α} :
    Tuple.sortDesc f = Equiv.refl _ ↔ Antitone f := by
  rw [eq_comm, Tuple.eq_sortDesc_iff, Equiv.coe_refl, Function.comp_id]
  exact and_iff_left fun _ _ hij _ ↦ hij

/-- A permuted tuple $f \circ \sigma$ agrees with $f \circ \mathrm{sortDesc}(f)$ if and only if
$f \circ \sigma$ is antitone. -/
theorem comp_eq_comp_sortDesc_iff_antitone {f : Fin n → α} {σ : Equiv.Perm (Fin n)} :
    f ∘ σ = f ∘ Tuple.sortDesc f ↔ Antitone (f ∘ σ) :=
  ⟨fun h ↦ h.symm ▸ Tuple.antitone_sortDesc f,
    fun h ↦ Tuple.unique_antitone h (Tuple.antitone_sortDesc f)⟩

/-- The stable descending sort permutation of a permutation $\sigma \in
\mathrm{Perm}(\mathrm{Fin}\,n)$ is $\sigma^{-1} \cdot \mathrm{revPerm}$. -/
@[simp, grind =]
theorem sortDesc_perm (σ : Equiv.Perm (Fin n)) :
    Tuple.sortDesc σ = σ⁻¹ * Fin.revPerm := by
  symm
  rw [Tuple.eq_sortDesc_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j _ h ↦ ?_⟩
  · simpa using Fin.rev_anti hij
  · exact le_of_eq (congrArg _ (by simpa using h))

/-- The stable descending sort permutation of `Fin.revPerm` is the identity permutation. -/
@[grind =]
theorem sortDesc_revPerm :
    Tuple.sortDesc (Fin.revPerm : Fin n → Fin n) = Equiv.refl (Fin n) := by
  rw [sortDesc_perm]
  ext i
  simp

/-- The stable descending sort permutation of `Fin.rev` is the identity permutation. -/
@[simp, grind =]
theorem sortDesc_rev :
    Tuple.sortDesc (Fin.rev : Fin n → Fin n) = Equiv.refl (Fin n) :=
  sortDesc_eq_refl_iff_antitone.mpr Fin.rev_anti

/-- Applying `Tuple.sortDesc` to an already descendingly sorted tuple $f \circ \mathrm{sortDesc}(f)$
produces the identity permutation. -/
@[simp, grind =]
theorem sortDesc_comp_sortDesc (f : Fin n → α) :
    Tuple.sortDesc (f ∘ Tuple.sortDesc f) = Equiv.refl (Fin n) :=
  sortDesc_eq_refl_iff_antitone.mpr (Tuple.antitone_sortDesc f)

end Tuple

end SortDescCharacterizations

section DescendingSort

namespace Tuple

open Finset

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- Canonical descending rearrangement $f^{\downarrow} = f \circ \mathrm{sortDesc}(f) :
\mathrm{Fin}\,n \to \alpha$ of a finite tuple $f$. -/
def descendingSort (f : Fin n → α) : Fin n → α :=
  f ∘ Tuple.sortDesc f

/-- Definitional equality for `Tuple.descendingSort` as $f \circ \mathrm{sortDesc}(f)$. -/
lemma descendingSort_def (f : Fin n → α) :
    descendingSort f = f ∘ Tuple.sortDesc f :=
  rfl

/-- Evaluates `Tuple.descendingSort` at index $i \in \mathrm{Fin}\,n$ via `Tuple.sortDesc`. -/
@[grind =]
lemma descendingSort_apply (f : Fin n → α) (i : Fin n) :
    descendingSort f i = f (Tuple.sortDesc f i) :=
  rfl

/-- Evaluating `Tuple.descendingSort` at the inverse image of $i$ under `Tuple.sortDesc` recovers
$f(i)$. -/
@[simp, grind =]
lemma descendingSort_symm_apply (f : Fin n → α) (i : Fin n) :
    descendingSort f ((Tuple.sortDesc f).symm i) = f i := by
  simp [descendingSort_apply]

/-- The descending rearrangement `Tuple.descendingSort` is antitone on $\mathrm{Fin}\,n$. -/
theorem antitone_descendingSort (f : Fin n → α) :
    Antitone (descendingSort f) :=
  Tuple.antitone_sortDesc f

/-- Pointwise order reversal for `Tuple.descendingSort`: for $i \le j$ in $\mathrm{Fin}\,n$,
$f^{\downarrow}(j) \le f^{\downarrow}(i)$. -/
theorem descendingSort_le_of_le (f : Fin n → α) {i j : Fin n} (hij : i ≤ j) :
    descendingSort f j ≤ descendingSort f i :=
  antitone_descendingSort f hij

/-- A rearranged tuple $f \circ \sigma$ equals `Tuple.descendingSort` of $f$ if and only if
$f \circ \sigma$ is antitone. -/
theorem comp_eq_descendingSort_iff_antitone {f : Fin n → α} {σ : Equiv.Perm (Fin n)} :
    f ∘ σ = descendingSort f ↔ Antitone (f ∘ σ) :=
  comp_eq_comp_sortDesc_iff_antitone

/-- `Tuple.descendingSort` of $f$ equals $f$ if and only if $f$ is antitone. -/
theorem descendingSort_eq_self_iff_antitone {f : Fin n → α} :
    descendingSort f = f ↔ Antitone f := by
  rw [eq_comm]
  simpa using comp_eq_descendingSort_iff_antitone (f := f) (σ := Equiv.refl _)

/-- Precomposing $f$ with any permutation of $\mathrm{Fin}\,n$ leaves `Tuple.descendingSort`
unchanged. -/
@[simp, grind =]
theorem descendingSort_comp_perm (f : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    descendingSort (f ∘ σ) = descendingSort f :=
  Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

/-- Sorting `Tuple.descendingSort` via `Tuple.sortDesc` yields the identity permutation. -/
@[simp, grind =]
theorem sortDesc_descendingSort (f : Fin n → α) :
    Tuple.sortDesc (descendingSort f) = Equiv.refl (Fin n) :=
  sortDesc_comp_sortDesc f

/-- Descending rearrangement is idempotent: $(f^{\downarrow})^{\downarrow} = f^{\downarrow}$. -/
@[simp, grind =]
theorem descendingSort_descendingSort (f : Fin n → α) :
    descendingSort (descendingSort f) = descendingSort f :=
  descendingSort_eq_self_iff_antitone.mpr (antitone_descendingSort f)

/-- `Tuple.descendingSort` preserves the multiset of entries of $f$. -/
@[grind =]
theorem multiset_map_descendingSort (f : Fin n → α) :
    Finset.univ.val.map (descendingSort f) = Finset.univ.val.map f := by
  rw [descendingSort_def, ← Multiset.map_map]
  exact congrArg (Multiset.map f)
    (congrArg Finset.val (Finset.map_univ_equiv (Tuple.sortDesc f)))

/-- `Tuple.descendingSort` preserves the set of values (range) of $f$. -/
@[simp, grind =]
theorem range_descendingSort (f : Fin n → α) :
    Set.range (descendingSort f) = Set.range f :=
  (Tuple.sortDesc f).surjective.range_comp f

/-- `Tuple.descendingSort` agrees with reversing the ascending rearrangement $f \circ
\mathrm{sort}(f)$ along `Fin.rev`. -/
theorem descendingSort_eq_comp_sort_comp_rev (f : Fin n → α) :
    descendingSort f = (f ∘ Tuple.sort f) ∘ Fin.rev :=
  (Tuple.comp_sort_comp_rev_eq_comp_sortDesc (f := f)).symm

/-- Entry $k$ of `Tuple.descendingSort` equals the reversed-index order statistic
`TauCeti.orderStatistic k.rev f`. -/
theorem descendingSort_apply_eq_orderStatistic_rev (f : Fin n → α) (k : Fin n) :
    descendingSort f k = TauCeti.orderStatistic k.rev f := by
  rw [descendingSort_eq_comp_sort_comp_rev, TauCeti.orderStatistic_def,
    Function.comp_apply, Function.comp_apply]

/-- The $k$-th ascending order statistic `TauCeti.orderStatistic k f` equals entry $k.\mathrm{rev}$
of `Tuple.descendingSort`. -/
theorem orderStatistic_eq_descendingSort_rev (k : Fin n) (f : Fin n → α) :
    TauCeti.orderStatistic k f = descendingSort f k.rev := by
  rw [descendingSort_apply_eq_orderStatistic_rev, Fin.rev_rev]

/-- For a nonempty tuple (`[NeZero n]`), the initial entry of `Tuple.descendingSort` is the maximum
of all entries of $f$. -/
@[simp]
theorem descendingSort_zero [NeZero n] (f : Fin n → α) :
    descendingSort f 0 = Finset.univ.sup' Finset.univ_nonempty f := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩
  rw [descendingSort_apply_eq_orderStatistic_rev, Fin.rev_zero, TauCeti.orderStatistic_last]

/-- The final entry of `Tuple.descendingSort` on $\mathrm{Fin}\,(n + 1)$ is the minimum of all
entries of $f$. -/
@[simp]
theorem descendingSort_last (f : Fin (n + 1) → α) :
    descendingSort f (Fin.last n) = Finset.univ.inf' Finset.univ_nonempty f := by
  rw [descendingSort_apply_eq_orderStatistic_rev, Fin.rev_last, TauCeti.orderStatistic_zero]

/-- Superlevel counting characterization: $t \le f^{\downarrow}(k)$ if and only if strictly more
than $k$ indices $i \in \mathrm{Fin}\,n$ satisfy $t \le f(i)$. -/
@[simp]
theorem le_descendingSort_iff (f : Fin n → α) (k : Fin n) (t : α) :
    t ≤ descendingSort f k ↔ (k : ℕ) < #{i | t ≤ f i} := by
  have hcard : #{i | t ≤ f (Tuple.sortDesc f i)} = #{i | t ≤ f i} :=
    Finset.card_equiv (Tuple.sortDesc f) (by simp)
  rw [← hcard, descendingSort_apply]
  exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc f)).symm

/-- Strict superlevel counting characterization: $t < f^{\downarrow}(k)$ if and only if strictly
more than $k$ indices $i \in \mathrm{Fin}\,n$ satisfy $t < f(i)$. -/
@[simp]
theorem lt_descendingSort_iff (f : Fin n → α) (k : Fin n) (t : α) :
    t < descendingSort f k ↔ (k : ℕ) < #{i | t < f i} := by
  have hcard : #{i | t < f (Tuple.sortDesc f i)} = #{i | t < f i} :=
    Finset.card_equiv (Tuple.sortDesc f) (by simp)
  rw [← hcard, descendingSort_apply]
  exact (Tuple.lt_card_gt_iff_apply_gt_of_antitone (Tuple.antitone_sortDesc f)).symm

/-- Applying a monotone map $g : \alpha \to \beta$ to every entry of $f$ commutes with
`Tuple.descendingSort`. -/
theorem descendingSort_comp_of_monotone {β : Type*} [LinearOrder β] {g : α → β}
    (hg : Monotone g) (f : Fin n → α) :
    descendingSort (g ∘ f) = g ∘ descendingSort f := by
  funext k
  rw [Function.comp_apply, descendingSort_apply_eq_orderStatistic_rev,
    descendingSort_apply_eq_orderStatistic_rev, TauCeti.orderStatistic_comp_of_monotone g hg]

end Tuple

end DescendingSort

section TieBreakingWitnesses

namespace Tuple

/-- Concrete tie-breaking witness on $\mathrm{Fin}\,3$: for $(2, 5, 2)$, `Tuple.sortDesc` swaps
indices $0$ and $1$ while fixing $2$, stably preserving the relative order of the tied entries at
indices $0$ and $2$. -/
theorem sortDesc_fin_three_tie_example :
    Tuple.sortDesc (fun i : Fin 3 ↦ if i = 1 then (5 : ℕ) else 2) = Equiv.swap 0 1 := by
  symm
  rw [Tuple.eq_sortDesc_iff]
  refine ⟨?_, ?_⟩
  · decide
  · intro i j hij h
    revert i j hij h
    decide

/-- Concrete tie-breaking witness on $\mathrm{Fin}\,3$: the descending rearrangement of $(2, 5, 2)$
is $(5, 2, 2)$. -/
theorem descendingSort_fin_three_tie_example :
    descendingSort (fun i : Fin 3 ↦ if i = 1 then (5 : ℕ) else 2) =
      fun i : Fin 3 ↦ if i = 0 then 5 else 2 := by
  ext i
  rw [descendingSort_apply, sortDesc_fin_three_tie_example]
  revert i
  decide

end Tuple

end TieBreakingWitnesses

section SumInvariance

namespace Tuple

/-- Summing any function $g : \alpha \to M$ into a commutative additive monoid $M$ along
`Tuple.descendingSort` equals the sum along $f$. -/
theorem sum_comp_descendingSort {n : ℕ} {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (f : Fin n → α) (g : α → M) :
    (∑ i : Fin n, g (descendingSort f i)) = ∑ i : Fin n, g (f i) :=
  (Tuple.sortDesc f).sum_comp Finset.univ (fun i ↦ g (f i)) (by simp)

/-- Over any linearly ordered type with a commutative additive monoid structure,
`Tuple.descendingSort` preserves the total sum of all entries of $f$. -/
@[grind =]
theorem sum_descendingSort {n : ℕ} {α : Type*} [LinearOrder α] [AddCommMonoid α]
    (f : Fin n → α) :
    (∑ i : Fin n, descendingSort f i) = ∑ i : Fin n, f i :=
  sum_comp_descendingSort f id

end Tuple

end SumInvariance

section PrefixSumMajorization

namespace Tuple

variable {n k : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Over a linearly ordered commutative additive monoid, the sum of $f$ along any $k$-element
embedding $e : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$ (with $k \le n$) is bounded above
by the sum of the first $k$ entries of `Tuple.descendingSort`. -/
theorem sum_comp_embedding_le_sum_descendingSort
    (f : Fin n → α) (hk : k ≤ n) (e : Fin k ↪ Fin n) :
    (∑ j : Fin k, f (e j)) ≤ ∑ j : Fin k, descendingSort f (Fin.castLE hk j) := by
  let e' : Fin k ↪ Fin n := e.trans (Tuple.sortDesc f).symm.toEmbedding
  have he' : ∀ j : Fin k, f (e j) = descendingSort f (e' j) := fun j ↦ by
    simp [e']
  simp_rw [he']
  let σ : Equiv.Perm (Fin k) := Tuple.sort e'
  have hstrict : StrictMono (e' ∘ σ) :=
    (Tuple.monotone_sort e').strictMono_of_injective (e'.injective.comp σ.injective)
  have hidx : ∀ j : Fin k, Fin.castLE hk j ≤ e' (σ j) := by
    rintro ⟨j, hj⟩
    rw [Fin.le_def]
    induction j with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm : m < k := Nat.lt_of_succ_lt hj
      have hlt : (e' ∘ σ) ⟨m, hm⟩ < (e' ∘ σ) ⟨m + 1, hj⟩ := hstrict (Nat.lt_succ_self m)
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hm) hlt)
  rw [← σ.sum_comp Finset.univ (fun j ↦ descendingSort f (e' j)) (by simp)]
  exact Finset.sum_le_sum fun j _ ↦ antitone_descendingSort f (hidx j)

/-- Over a linearly ordered commutative additive monoid, the sum of $f$ along any embedding
$e : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$ is bounded above by the length-$k$ prefix sum
`TauCeti.prefixSum k (Tuple.descendingSort f)`. -/
theorem sum_comp_embedding_le_prefixSum_descendingSort
    (f : Fin n → α) (e : Fin k ↪ Fin n) :
    (∑ j : Fin k, f (e j)) ≤ TauCeti.prefixSum k (descendingSort f) := by
  have hk : k ≤ n := by simpa using Fintype.card_le_of_embedding e
  rw [TauCeti.prefixSum_eq_sum_castLE hk]
  exact sum_comp_embedding_le_sum_descendingSort f hk e

/-- Prefix-sum majorization: for every tuple $f : \mathrm{Fin}\,n \to \alpha$ and every $k \in
\mathbb{N}$, `TauCeti.prefixSum k f` is bounded above by
`TauCeti.prefixSum k (Tuple.descendingSort f)`. -/
theorem prefixSum_le_prefixSum_descendingSort (f : Fin n → α) (k : ℕ) :
    TauCeti.prefixSum k f ≤ TauCeti.prefixSum k (descendingSort f) := by
  rcases le_total k n with hk | hk
  · rw [TauCeti.prefixSum_eq_sum_castLE hk]
    exact sum_comp_embedding_le_prefixSum_descendingSort f (Fin.castLEEmb hk)
  · rw [TauCeti.prefixSum_of_le hk, TauCeti.prefixSum_of_le hk, sum_descendingSort]

/-- Permutation prefix-sum majorization: for every permutation $\sigma \in
\mathrm{Perm}(\mathrm{Fin}\,n)$ and every $k \in \mathbb{N}$, the length-$k$ prefix sum of
$f \circ \sigma$ is bounded above by `TauCeti.prefixSum k (Tuple.descendingSort f)`. -/
theorem prefixSum_comp_perm_le_prefixSum_descendingSort
    (f : Fin n → α) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    TauCeti.prefixSum k (f ∘ σ) ≤ TauCeti.prefixSum k (descendingSort f) := by
  simpa only [descendingSort_comp_perm] using prefixSum_le_prefixSum_descendingSort (f ∘ σ) k

/-- Initial-segment sum majorization via `Fin.castLE`: for every $k \le n$, the sum of the first
$k$ entries of $f$ is at most the sum of the first $k$ entries of `Tuple.descendingSort`. -/
theorem sum_castLE_le_sum_descendingSort (f : Fin n → α) (hk : k ≤ n) :
    (∑ j : Fin k, f (Fin.castLE hk j)) ≤ ∑ j : Fin k, descendingSort f (Fin.castLE hk j) :=
  sum_comp_embedding_le_sum_descendingSort f hk (Fin.castLEEmb hk)

/-- Subset-sum majorization via `Fin.castLE`: for every subset $s \subseteq \mathrm{Fin}\,n$ of
cardinality $k$ (with $k \le n$), $\sum_{i \in s} f(i)$ is at most the sum of the first $k$ entries
of `Tuple.descendingSort`. -/
theorem sum_finset_le_sum_descendingSort
    (f : Fin n → α) (s : Finset (Fin n)) (hs : s.card = k) (hk : k ≤ n) :
    (∑ i ∈ s, f i) ≤ ∑ j : Fin k, descendingSort f (Fin.castLE hk j) := by
  let o : Fin k ↪o Fin n := s.orderEmbOfFin hs
  have hmap : s = Finset.univ.map o.toEmbedding := by
    ext i
    simp [o]
  rw [hmap, Finset.sum_map]
  exact sum_comp_embedding_le_sum_descendingSort f hk o.toEmbedding

/-- Subset-sum majorization via `TauCeti.prefixSum`: for every subset $s \subseteq \mathrm{Fin}\,n$,
$\sum_{i \in s} f(i)$ is bounded above by `TauCeti.prefixSum s.card (Tuple.descendingSort f)`. -/
theorem sum_finset_le_prefixSum_descendingSort (f : Fin n → α) (s : Finset (Fin n)) :
    (∑ i ∈ s, f i) ≤ TauCeti.prefixSum s.card (descendingSort f) := by
  have hk : s.card ≤ n := by simpa using s.card_le_univ
  rw [TauCeti.prefixSum_eq_sum_castLE hk]
  exact sum_finset_le_sum_descendingSort f s rfl hk

end Tuple

end PrefixSumMajorization

section StrictMajorizationWitness

namespace Tuple

/-- Concrete strict-majorization witness on the `[Nontrivial]` carrier $\mathbb{Z}$: for the tuple
$(-1, 4, 2) : \mathrm{Fin}\,3 \to \mathbb{Z}$, the length-$1$ prefix sum $-1$ is strictly smaller
than the length-$1$ prefix sum $4$ of its descending rearrangement. -/
theorem prefixSum_lt_prefixSum_descendingSort_fin_three_witness :
    TauCeti.prefixSum 1 (![-1, 4, 2] : Fin 3 → ℤ) <
      TauCeti.prefixSum 1 (descendingSort (![-1, 4, 2] : Fin 3 → ℤ)) := by
  have h0 : (0 : ℕ) < 3 := by decide
  rw [TauCeti.prefixSum_succ h0, TauCeti.prefixSum_succ h0, TauCeti.prefixSum_zero,
    TauCeti.prefixSum_zero, zero_add, zero_add]
  have hdesc : descendingSort (![-1, 4, 2] : Fin 3 → ℤ) ⟨0, h0⟩ = 4 := by
    change descendingSort (![-1, 4, 2] : Fin 3 → ℤ) 0 = 4
    rw [descendingSort_zero]
    decide
  rw [hdesc]
  change (![-1, 4, 2] : Fin 3 → ℤ) 0 < 4
  decide

end Tuple

end StrictMajorizationWitness
