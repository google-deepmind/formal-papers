module

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.SortableIdeal.PrefixSum
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Sturmfels's Sorting Operator, Sorted Graphs, and Sortable Ideals

For exponent tuples `α : Fin n →₀ ℕ` and monic monomials in `MvPolynomial (Fin n) R` over a
commutative semiring `R`, this module defines Sturmfels's parity-alternating sorting operator
`Finsupp.sortExpPair` (and `MvPolynomial.sortMonomialPair`), sorted exponent pairs
`Finsupp.IsSortedExpPair`, `d`-sortable finite exponent sets `Finsupp.IsSortableExpFinset`,
sorted simple graphs `Finsupp.sortedExpGraph`, sortable monomial ideals
`MvPolynomial.IsSortableIdeal`, and `MvPolynomial.sortedGraph`. Building on
`PaperLib.RingTheory.SortableIdeal.PrefixSum`, it proves sum-invariance, symmetry,
conservation, degree laws, exact floor-halving prefix-sum identities, idempotence, prefix-sum and
monotone-tuple interleaving criteria, and the exact sumset cardinality formula
`(Finset.image₂ (· + ·) B B).card = B.card + (sortedExpGraph B).edgeFinset.card`, together with
concrete `Fin 3` degree-`3` witnesses.

## Main declarations

- `Finsupp.sortExpPair`, `MvPolynomial.sortMonomialPair`: Sturmfels's sorting operator on exponent
  pairs and multivariate monomials, sum-invariance, symmetry, conservation, degree laws, exact
  floor-halving prefix-sum identities, and idempotence.
- `Finsupp.IsSortedExpPair`, `Finsupp.IsSortableExpFinset`, `Finsupp.sortedExpGraph`,
  `MvPolynomial.IsSortableIdeal`, `MvPolynomial.sortedGraph`: sorted pairs, prefix-sum and monotone
  tuple interleaving characterizations, sortable sets and ideals, sorted graphs, and the exact
  sumset count `(Finset.image₂ (· + ·) B B).card = B.card + (sortedExpGraph B).edgeFinset.card`.
- `Finsupp.benchExpU`, `Finsupp.benchExpV`, `Finsupp.benchSortableFinset`,
  `MvPolynomial.benchSortableIdeal`, `MvPolynomial.isSortableIdeal_benchSortableIdeal`: concrete
  `Fin 3` degree-`3` witnesses.

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finsupp

/-! ### 1. Sturmfels's sorting operator on exponent tuples -/

section SortExpPair
variable {n : ℕ}

/-- Sturmfels's sorting operator on exponent pairs `(α, β) : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)`, sending
even positions `2 * k < (α + β).degree` of `sortedVarTuple (α + β)` to the first output and odd
positions `2 * k + 1 < (α + β).degree` to the second output. -/
noncomputable def sortExpPair (α β : Fin n →₀ ℕ) : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
  let w := sortedVarTuple (α + β)
  (∑ k : Fin (((α + β).degree + 1) / 2), Finsupp.single (w ⟨2 * k.val, by omega⟩) 1,
   ∑ k : Fin ((α + β).degree / 2), Finsupp.single (w ⟨2 * k.val + 1, by omega⟩) 1)

/-- Definitional unfolding of `Finsupp.sortExpPair`. -/
lemma sortExpPair_def (α β : Fin n →₀ ℕ) :
    sortExpPair α β =
      (∑ k : Fin (((α + β).degree + 1) / 2),
          Finsupp.single (sortedVarTuple (α + β) ⟨2 * k.val, by omega⟩) 1,
       ∑ k : Fin ((α + β).degree / 2),
          Finsupp.single (sortedVarTuple (α + β) ⟨2 * k.val + 1, by omega⟩) 1) := rfl

/-- `sortExpPair α β` depends only on the sum `α + β`. -/
theorem sortExpPair_eq_of_add_eq {α₁ β₁ α₂ β₂ : Fin n →₀ ℕ} (h : α₁ + β₁ = α₂ + β₂) :
    sortExpPair α₁ β₁ = sortExpPair α₂ β₂ := by
  have hcongr : ∀ s : Fin n →₀ ℕ, sortExpPair α₁ β₁ =
      (∑ k : Fin ((s.degree + 1) / 2), Finsupp.single (sortedVarTuple s ⟨2 * k.val, by omega⟩) 1,
       ∑ k : Fin (s.degree / 2), Finsupp.single (sortedVarTuple s ⟨2 * k.val + 1, by omega⟩) 1) →
      s = α₂ + β₂ → sortExpPair α₁ β₁ = sortExpPair α₂ β₂ := by rintro _ h1 rfl; exact h1
  exact hcongr (α₁ + β₁) rfl h

/-- Symmetry of Sturmfels's sorting operator: `sortExpPair α β = sortExpPair β α`. -/
theorem sortExpPair_comm (α β : Fin n →₀ ℕ) : sortExpPair α β = sortExpPair β α :=
  sortExpPair_eq_of_add_eq (add_comm α β)

/-- Exact prefix-sum formula for the first component of `sortExpPair α β`. -/
@[simp, grind =] theorem prefixExpSum_sortExpPair_fst (α β : Fin n →₀ ℕ) (r : Fin n) :
    prefixExpSum (sortExpPair α β).1 r = (prefixExpSum α r + prefixExpSum β r + 1) / 2 := by
  rw [sortExpPair_def, prefixExpSum_sum]
  simp only [prefixExpSum_single, Finset.sum_boole, Nat.cast_id, sortedVarTuple_le_iff,
    prefixExpSum_add]
  set m := ((α + β).degree + 1) / 2
  set S := prefixExpSum α r + prefixExpSum β r
  have hS : (S + 1) / 2 ≤ m := by
    have hle : S ≤ (α + β).degree := by simpa [S] using prefixExpSum_le_degree (α + β) r
    omega
  have hfilt : (Finset.univ.filter fun k : Fin m ↦ 2 * k.val < S) =
      Finset.univ.filter fun k : Fin m ↦ k.val < (S + 1) / 2 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt, card_fin_filter_lt hS]

/-- Exact prefix-sum formula for the second component of `sortExpPair α β`. -/
@[simp, grind =] theorem prefixExpSum_sortExpPair_snd (α β : Fin n →₀ ℕ) (r : Fin n) :
    prefixExpSum (sortExpPair α β).2 r = (prefixExpSum α r + prefixExpSum β r) / 2 := by
  rw [sortExpPair_def, prefixExpSum_sum]
  simp only [prefixExpSum_single, Finset.sum_boole, Nat.cast_id, sortedVarTuple_le_iff,
    prefixExpSum_add]
  set m := (α + β).degree / 2
  set S := prefixExpSum α r + prefixExpSum β r
  have hS : S / 2 ≤ m := by
    have hle : S ≤ (α + β).degree := by simpa [S] using prefixExpSum_le_degree (α + β) r
    omega
  have hfilt : (Finset.univ.filter fun k : Fin m ↦ 2 * k.val + 1 < S) =
      Finset.univ.filter fun k : Fin m ↦ k.val < S / 2 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt, card_fin_filter_lt hS]

/-- Exponent-sum conservation: `(sortExpPair α β).1 + (sortExpPair α β).2 = α + β`. -/
@[simp, grind =] theorem fst_add_snd_sortExpPair (α β : Fin n →₀ ℕ) :
    (sortExpPair α β).1 + (sortExpPair α β).2 = α + β := by
  refine prefixExpSum_eq_iff.mp fun r ↦ ?_
  rw [prefixExpSum_add, prefixExpSum_sortExpPair_fst, prefixExpSum_sortExpPair_snd,
    prefixExpSum_add]; omega

/-- Degree of `(sortExpPair α β).1` is `((α + β).degree + 1) / 2`. -/
@[simp, grind =] theorem degree_sortExpPair_fst (α β : Fin n →₀ ℕ) :
    (sortExpPair α β).1.degree = ((α + β).degree + 1) / 2 := by
  rw [sortExpPair_def, degree_sum_single_one]

/-- Degree of `(sortExpPair α β).2` is `(α + β).degree / 2`. -/
@[simp, grind =] theorem degree_sortExpPair_snd (α β : Fin n →₀ ℕ) :
    (sortExpPair α β).2.degree = (α + β).degree / 2 := by
  rw [sortExpPair_def, degree_sum_single_one]

/-- When `α` and `β` both have degree `d`, `(sortExpPair α β).1` has degree `d`. -/
theorem degree_sortExpPair_fst_of_degree_eq {d : ℕ} {α β : Fin n →₀ ℕ}
    (hα : α.degree = d) (hβ : β.degree = d) : (sortExpPair α β).1.degree = d := by
  rw [degree_sortExpPair_fst, map_add, hα, hβ]; omega

/-- When `α` and `β` both have degree `d`, `(sortExpPair α β).2` has degree `d`. -/
theorem degree_sortExpPair_snd_of_degree_eq {d : ℕ} {α β : Fin n →₀ ℕ}
    (hα : α.degree = d) (hβ : β.degree = d) : (sortExpPair α β).2.degree = d := by
  rw [degree_sortExpPair_snd, map_add, hα, hβ]; omega

/-- Sorting an identical pair `(α, α)` returns `(α, α)`. -/
@[simp, grind =] theorem sortExpPair_self (α : Fin n →₀ ℕ) : sortExpPair α α = (α, α) := by
  refine Prod.ext (prefixExpSum_eq_iff.mp fun r ↦ ?_) (prefixExpSum_eq_iff.mp fun r ↦ ?_)
  · dsimp only; rw [prefixExpSum_sortExpPair_fst]; omega
  · dsimp only; rw [prefixExpSum_sortExpPair_snd]; omega

/-- Idempotence of Sturmfels's sorting operator. -/
@[simp, grind =] theorem sortExpPair_idem (α β : Fin n →₀ ℕ) :
    sortExpPair (sortExpPair α β).1 (sortExpPair α β).2 = sortExpPair α β :=
  sortExpPair_eq_of_add_eq (fst_add_snd_sortExpPair α β)

end SortExpPair

/-! ### 2. Sorted pairs, interleaving criterion, sortable sets, and sorted graphs -/

section SortedGraph
variable {n : ℕ}

/-- A pair `(α, β)` of exponent tuples is sorted if `sortExpPair α β` equals `(α, β)` or `(β, α)`.
-/
def IsSortedExpPair (α β : Fin n →₀ ℕ) : Prop :=
  sortExpPair α β = (α, β) ∨ sortExpPair α β = (β, α)

/-- Definitional unfolding of `Finsupp.IsSortedExpPair`. -/
lemma isSortedExpPair_def (α β : Fin n →₀ ℕ) :
    IsSortedExpPair α β = (sortExpPair α β = (α, β) ∨ sortExpPair α β = (β, α)) := rfl

@[grind =] lemma isSortedExpPair_iff {α β : Fin n →₀ ℕ} :
    IsSortedExpPair α β ↔ sortExpPair α β = (α, β) ∨ sortExpPair α β = (β, α) := Iff.rfl

/-- Symmetry of `IsSortedExpPair`. -/
theorem IsSortedExpPair.symm {α β : Fin n →₀ ℕ} (h : IsSortedExpPair α β) :
    IsSortedExpPair β α := by
  rcases h with h | h
  · exact Or.inr (by rw [sortExpPair_comm, h])
  · exact Or.inl (by rw [sortExpPair_comm, h])

@[grind =] lemma isSortedExpPair_comm {α β : Fin n →₀ ℕ} :
    IsSortedExpPair α β ↔ IsSortedExpPair β α := ⟨IsSortedExpPair.symm, IsSortedExpPair.symm⟩

/-- Every diagonal pair `(α, α)` is sorted. -/
@[simp] theorem isSortedExpPair_self (α : Fin n →₀ ℕ) : IsSortedExpPair α α :=
  Or.inl (sortExpPair_self α)

/-- The output of `sortExpPair α β` is always a sorted pair. -/
@[simp] theorem isSortedExpPair_sortExpPair (α β : Fin n →₀ ℕ) :
    IsSortedExpPair (sortExpPair α β).1 (sortExpPair α β).2 := Or.inl (sortExpPair_idem α β)

/-- **Prefix-sum characterization of fixed points of `sortExpPair`.** One has
`sortExpPair α β = (α, β)` iff `prefixExpSum β r ≤ prefixExpSum α r ≤ prefixExpSum β r + 1` for
every `r : Fin n`. -/
theorem sortExpPair_eq_self_iff {α β : Fin n →₀ ℕ} :
    sortExpPair α β = (α, β) ↔
      ∀ r : Fin n, prefixExpSum β r ≤ prefixExpSum α r ∧ prefixExpSum α r ≤ prefixExpSum β r + 1 :=
  by
  rw [Prod.ext_iff, ← prefixExpSum_eq_iff, ← prefixExpSum_eq_iff]
  simp only [prefixExpSum_sortExpPair_fst, prefixExpSum_sortExpPair_snd]
  exact ⟨fun ⟨h₁, h₂⟩ r ↦ by specialize h₁ r; specialize h₂ r; omega,
    fun h ↦ ⟨fun r ↦ by specialize h r; omega, fun r ↦ by specialize h r; omega⟩⟩

/-- Prefix-sum characterization of `IsSortedExpPair α β`. -/
theorem isSortedExpPair_iff_prefixExpSum {α β : Fin n →₀ ℕ} :
    IsSortedExpPair α β ↔
      (∀ r : Fin n,
        prefixExpSum β r ≤ prefixExpSum α r ∧ prefixExpSum α r ≤ prefixExpSum β r + 1) ∨
      (∀ r : Fin n,
        prefixExpSum α r ≤ prefixExpSum β r ∧ prefixExpSum β r ≤ prefixExpSum α r + 1) := by
  rw [isSortedExpPair_iff, sortExpPair_eq_self_iff, sortExpPair_comm α β, sortExpPair_eq_self_iff]

/-- Computable decidability of `IsSortedExpPair` via `isSortedExpPair_iff_prefixExpSum`. -/
instance instDecidableIsSortedExpPair (α β : Fin n →₀ ℕ) : Decidable (IsSortedExpPair α β) :=
  decidable_of_iff' _ isSortedExpPair_iff_prefixExpSum

/-- **Variable-interleaving characterization of `sortExpPair` on monotone tuples.** For monotone
maps `u v : Fin d → Fin n`, the exponent pair `(∑ j, single (u j) 1, ∑ j, single (v j) 1)` is
fixed by `sortExpPair` iff `u j ≤ v j` for all `j` and `v j₁ ≤ u j₂` whenever `j₁ + 1 = j₂`. -/
theorem sortExpPair_sum_single_eq_self_iff {d : ℕ} {u v : Fin d → Fin n}
    (hu : Monotone u) (hv : Monotone v) :
    sortExpPair (∑ j : Fin d, Finsupp.single (u j) 1) (∑ j : Fin d, Finsupp.single (v j) 1) =
      (∑ j : Fin d, Finsupp.single (u j) 1, ∑ j : Fin d, Finsupp.single (v j) 1) ↔
        (∀ j : Fin d, u j ≤ v j) ∧
          (∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → v j₁ ≤ u j₂) := by
  set α := ∑ j : Fin d, Finsupp.single (u j) 1
  set β := ∑ j : Fin d, Finsupp.single (v j) 1
  rw [sortExpPair_eq_self_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩, fun ⟨huv, hvu⟩ r ↦ ⟨?_, ?_⟩⟩
  · rw [monotone_tuple_le_iff_lt_prefixExpSum hu]
    exact lt_of_lt_of_le ((monotone_tuple_le_iff_lt_prefixExpSum hv).mp le_rfl) (h (v j)).1
  · rw [monotone_tuple_le_iff_lt_prefixExpSum hv]
    change j₁.val < prefixExpSum β (u j₂)
    have hlt : j₂.val < prefixExpSum α (u j₂) :=
      (monotone_tuple_le_iff_lt_prefixExpSum hu).mp le_rfl
    have hle := (h (u j₂)).2; omega
  · by_contra! hlt
    have hβle : prefixExpSum β r ≤ d := by simpa [β] using prefixExpSum_le_degree β r
    let j : Fin d := ⟨prefixExpSum α r, lt_of_lt_of_le hlt hβle⟩
    have hvj : v j ≤ r := (monotone_tuple_le_iff_lt_prefixExpSum hv).mpr hlt
    exact Nat.lt_irrefl _ ((monotone_tuple_le_iff_lt_prefixExpSum hu).mp ((huv j).trans hvj))
  · by_contra! hlt
    have hαle : prefixExpSum α r ≤ d := by simpa [α] using prefixExpSum_le_degree α r
    let j₁ : Fin d := ⟨prefixExpSum β r, by omega⟩
    let j₂ : Fin d := ⟨prefixExpSum β r + 1, lt_of_lt_of_le hlt hαle⟩
    have huj₂ : u j₂ ≤ r := (monotone_tuple_le_iff_lt_prefixExpSum hu).mpr hlt
    exact Nat.lt_irrefl _ ((monotone_tuple_le_iff_lt_prefixExpSum hv).mp
      ((hvu j₁ j₂ rfl).trans huj₂))

/-- Variable-interleaving characterization of `sortExpPair α β = (α, β)` for exponents written as
unit-exponent sums along monotone `u v : Fin d → Fin n`. -/
theorem sortExpPair_eq_self_iff_interleaving {d : ℕ} {α β : Fin n →₀ ℕ} {u v : Fin d → Fin n}
    (hu : Monotone u) (hv : Monotone v)
    (hα : α = ∑ j : Fin d, Finsupp.single (u j) 1)
    (hβ : β = ∑ j : Fin d, Finsupp.single (v j) 1) :
    sortExpPair α β = (α, β) ↔
      (∀ j : Fin d, u j ≤ v j) ∧ (∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → v j₁ ≤ u j₂) := by
  subst hα; subst hβ; exact sortExpPair_sum_single_eq_self_iff hu hv

/-- Variable-interleaving characterization of `IsSortedExpPair α β` on monotone tuples. -/
theorem isSortedExpPair_iff_interleaving {d : ℕ} {α β : Fin n →₀ ℕ} {u v : Fin d → Fin n}
    (hu : Monotone u) (hv : Monotone v)
    (hα : α = ∑ j : Fin d, Finsupp.single (u j) 1)
    (hβ : β = ∑ j : Fin d, Finsupp.single (v j) 1) :
    IsSortedExpPair α β ↔
      ((∀ j : Fin d, u j ≤ v j) ∧ (∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → v j₁ ≤ u j₂)) ∨
      ((∀ j : Fin d, v j ≤ u j) ∧ (∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → u j₁ ≤ v j₂)) := by
  rw [isSortedExpPair_iff, sortExpPair_eq_self_iff_interleaving hu hv hα hβ,
    sortExpPair_comm α β, sortExpPair_eq_self_iff_interleaving hv hu hβ hα]

/-- A finite set `B` of exponent tuples on `Fin n` is `d`-sortable if every element has degree `d`
and `B × B` is closed under `sortExpPair`. -/
def IsSortableExpFinset (d : ℕ) (B : Finset (Fin n →₀ ℕ)) : Prop :=
  (∀ α ∈ B, α.degree = d) ∧
    ∀ α ∈ B, ∀ β ∈ B, (sortExpPair α β).1 ∈ B ∧ (sortExpPair α β).2 ∈ B

/-- Definitional unfolding of `Finsupp.IsSortableExpFinset`. -/
lemma isSortableExpFinset_def (d : ℕ) (B : Finset (Fin n →₀ ℕ)) :
    IsSortableExpFinset d B =
      ((∀ α ∈ B, α.degree = d) ∧
        ∀ α ∈ B, ∀ β ∈ B, (sortExpPair α β).1 ∈ B ∧ (sortExpPair α β).2 ∈ B) := rfl

@[grind =] lemma isSortableExpFinset_iff {d : ℕ} {B : Finset (Fin n →₀ ℕ)} :
    IsSortableExpFinset d B ↔
      (∀ α ∈ B, α.degree = d) ∧
        ∀ α ∈ B, ∀ β ∈ B, (sortExpPair α β).1 ∈ B ∧ (sortExpPair α β).2 ∈ B := Iff.rfl

/-- Every exponent in a `d`-sortable finset `B` has total degree `d`. -/
theorem IsSortableExpFinset.degree_eq {d : ℕ} {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) {α : Fin n →₀ ℕ} (hα : α ∈ B) : α.degree = d := hB.1 α hα

/-- Closure of `B` under `(sortExpPair α β).1` for `IsSortableExpFinset d B`. -/
theorem IsSortableExpFinset.fst_mem {d : ℕ} {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) {α β : Fin n →₀ ℕ} (hα : α ∈ B) (hβ : β ∈ B) :
    (sortExpPair α β).1 ∈ B := (hB.2 α hα β hβ).1

/-- Closure of `B` under `(sortExpPair α β).2` for `IsSortableExpFinset d B`. -/
theorem IsSortableExpFinset.snd_mem {d : ℕ} {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) {α β : Fin n →₀ ℕ} (hα : α ∈ B) (hβ : β ∈ B) :
    (sortExpPair α β).2 ∈ B := (hB.2 α hα β hβ).2

/-- The sorted graph on `↥B`, where distinct vertices `u ≠ v` are adjacent iff `IsSortedExpPair`
holds on their underlying exponents. -/
def sortedExpGraph (B : Finset (Fin n →₀ ℕ)) : SimpleGraph ↥B where
  Adj u v := u ≠ v ∧ IsSortedExpPair u.val v.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Finsupp.sortedExpGraph`. -/
lemma sortedExpGraph_def (B : Finset (Fin n →₀ ℕ)) :
    sortedExpGraph B =
      { Adj := fun u v ↦ u ≠ v ∧ IsSortedExpPair u.val v.val
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] lemma sortedExpGraph_adj {B : Finset (Fin n →₀ ℕ)} {u v : ↥B} :
    (sortedExpGraph B).Adj u v ↔ u ≠ v ∧ IsSortedExpPair u.val v.val := Iff.rfl

/-- Computable decidability of adjacency in `sortedExpGraph B`. -/
instance instDecidableRelSortedExpGraphAdj (B : Finset (Fin n →₀ ℕ)) :
    DecidableRel (sortedExpGraph B).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ IsSortedExpPair u.val v.val))

/-- **Exact sumset / square-generator count.** For any `d`-sortable finite exponent set `B`,
`(Finset.image₂ (· + ·) B B).card = B.card + (sortedExpGraph B).edgeFinset.card`. -/
theorem IsSortableExpFinset.card_image₂_add {d : ℕ} {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) :
    (Finset.image₂ (· + ·) B B).card = B.card + (sortedExpGraph B).edgeFinset.card := by
  let sumEdge : Sym2 ↥B → Fin n →₀ ℕ :=
    Sym2.lift ⟨fun u v ↦ u.val + v.val, fun u v ↦ add_comm u.val v.val⟩
  let S_diag : Finset (Fin n →₀ ℕ) := B.image (fun α ↦ α + α)
  let S_off : Finset (Fin n →₀ ℕ) := (sortedExpGraph B).edgeFinset.image sumEdge
  have hunion : Finset.image₂ (· + ·) B B = S_diag ∪ S_off := by
    ext γ
    simp only [Finset.mem_image₂, Finset.mem_union, S_diag, S_off, Finset.mem_image,
      SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨α, hα, β, hβ, rfl⟩
      have hα' : (sortExpPair α β).1 ∈ B := hB.fst_mem hα hβ
      have hβ' : (sortExpPair α β).2 ∈ B := hB.snd_mem hα hβ
      have hsum := fst_add_snd_sortExpPair α β
      by_cases heq : (sortExpPair α β).1 = (sortExpPair α β).2
      · exact Or.inl ⟨(sortExpPair α β).1, hα', by rw [← hsum, heq]⟩
      · refine Or.inr ⟨s(⟨(sortExpPair α β).1, hα'⟩, ⟨(sortExpPair α β).2, hβ'⟩), ?_, hsum⟩
        rw [SimpleGraph.mem_edgeSet, sortedExpGraph_adj]
        exact ⟨fun hc ↦ heq (congrArg Subtype.val hc), isSortedExpPair_sortExpPair α β⟩
    · rintro (⟨α, hα, rfl⟩ | ⟨e, he, rfl⟩)
      · exact ⟨α, hα, α, hα, rfl⟩
      · induction e using Sym2.ind with | _ u v => exact ⟨u.val, u.property, v.val, v.property, rfl⟩
  have hdisj : Disjoint S_diag S_off := by
    rw [Finset.disjoint_left]
    intro γ hγ₁ hγ₂
    rcases Finset.mem_image.mp hγ₁ with ⟨α, _, rfl⟩
    rcases Finset.mem_image.mp hγ₂ with ⟨e, he, heq⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, sortedExpGraph_adj] at he
      have hsort : sortExpPair u.val v.val = (α, α) := by
        rw [sortExpPair_eq_of_add_eq (heq : u.val + v.val = α + α), sortExpPair_self]
      rcases he.2 with h1 | h1
      · rw [hsort, Prod.mk.injEq] at h1; exact he.1 (Subtype.ext (h1.1.symm.trans h1.2))
      · rw [hsort, Prod.mk.injEq] at h1; exact he.1 (Subtype.ext (h1.2.symm.trans h1.1))
  have hcard_diag : S_diag.card = B.card := by
    refine Finset.card_image_of_injective B fun α₁ α₂ h ↦ Finsupp.ext fun i ↦ ?_
    have hi := DFunLike.congr_fun h i; simp only [add_apply] at hi; omega
  have hcard_off : S_off.card = (sortedExpGraph B).edgeFinset.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [SimpleGraph.mem_edgeSet, sortedExpGraph_adj] at he₁ he₂
        have hsort := sortExpPair_eq_of_add_eq (heq : u₁.val + v₁.val = u₂.val + v₂.val)
        rcases he₁.2 with h₁ | h₁ <;> rcases he₂.2 with h₂ | h₂
        · rw [h₁, h₂, Prod.ext_iff] at hsort; rw [Subtype.ext hsort.1, Subtype.ext hsort.2]
        · rw [h₁, h₂, Prod.ext_iff] at hsort
          rw [Subtype.ext hsort.1, Subtype.ext hsort.2, Sym2.eq_swap]
        · rw [h₁, h₂, Prod.ext_iff] at hsort
          rw [Subtype.ext hsort.1, Subtype.ext hsort.2, Sym2.eq_swap]
        · rw [h₁, h₂, Prod.ext_iff] at hsort; rw [Subtype.ext hsort.2, Subtype.ext hsort.1]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_diag, hcard_off]

/-- Pointwise sumset cardinality `(B + B).card = B.card + (sortedExpGraph B).edgeFinset.card` for
any `d`-sortable finite exponent set `B`. -/
theorem IsSortableExpFinset.card_add {d : ℕ} {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) :
    (B + B).card = B.card + (sortedExpGraph B).edgeFinset.card := hB.card_image₂_add

end SortedGraph

end Finsupp

/-! ### 3. Monomial sorting operator, sortable ideals, and sorted graphs in `MvPolynomial` -/

namespace MvPolynomial

section SortableIdeal
variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- Monomial sorting operator on `MvPolynomial (Fin n) R`, lifting `Finsupp.sortExpPair` via
`support.sup id` so that monic monomials `(monomial α 1, monomial β 1)` map to
`(monomial (sortExpPair α β).1 1, monomial (sortExpPair α β).2 1)`. -/
noncomputable def sortMonomialPair (u v : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R × MvPolynomial (Fin n) R :=
  let p := Finsupp.sortExpPair (u.support.sup id) (v.support.sup id)
  (monomial p.1 1, monomial p.2 1)

/-- Definitional unfolding of `MvPolynomial.sortMonomialPair`. -/
lemma sortMonomialPair_def (u v : MvPolynomial (Fin n) R) :
    sortMonomialPair u v =
      (monomial (Finsupp.sortExpPair (u.support.sup id) (v.support.sup id)).1 1,
       monomial (Finsupp.sortExpPair (u.support.sup id) (v.support.sup id)).2 1) := rfl

@[simp, grind =] theorem sortMonomialPair_monomial_one (α β : Fin n →₀ ℕ) :
    sortMonomialPair (monomial α (1 : R)) (monomial β (1 : R)) =
      (monomial (Finsupp.sortExpPair α β).1 1, monomial (Finsupp.sortExpPair α β).2 1) := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [sortMonomialPair_def, support_monomial, support_monomial, ite_eq_right one_ne_zero,
      ite_eq_right one_ne_zero, Finset.sup_singleton, Finset.sup_singleton, id_eq, id_eq]

/-- Symmetry of `MvPolynomial.sortMonomialPair`. -/
theorem sortMonomialPair_comm (u v : MvPolynomial (Fin n) R) :
    sortMonomialPair u v = sortMonomialPair v u := by
  rw [sortMonomialPair_def, sortMonomialPair_def, Finsupp.sortExpPair_comm]

/-- Product conservation on monic monomials under `MvPolynomial.sortMonomialPair`. -/
theorem fst_mul_snd_sortMonomialPair_monomial_one (α β : Fin n →₀ ℕ) :
    (sortMonomialPair (monomial α (1 : R)) (monomial β (1 : R))).1 *
      (sortMonomialPair (monomial α (1 : R)) (monomial β (1 : R))).2 =
      monomial α (1 : R) * monomial β (1 : R) := by
  rw [sortMonomialPair_monomial_one, monomial_mul_monomial, monomial_mul_monomial,
    Finsupp.fst_add_snd_sortExpPair]

/-- An ideal `I` of `MvPolynomial (Fin n) R` is a sortable ideal if `I` is a monomial ideal whose
Dickson minimal exponent finset `minimalMonomialFinset I` is `d`-sortable for some `d ≥ 1`. -/
def IsSortableIdeal (I : Ideal (MvPolynomial (Fin n) R)) : Prop :=
  IsMonomialIdeal I ∧ ∃ d ≥ 1, Finsupp.IsSortableExpFinset d (minimalMonomialFinset I)

/-- Definitional unfolding of `MvPolynomial.IsSortableIdeal`. -/
lemma isSortableIdeal_def (I : Ideal (MvPolynomial (Fin n) R)) :
    IsSortableIdeal I =
      (IsMonomialIdeal I ∧ ∃ d ≥ 1, Finsupp.IsSortableExpFinset d (minimalMonomialFinset I)) := rfl

@[grind =] lemma isSortableIdeal_iff {I : Ideal (MvPolynomial (Fin n) R)} :
    IsSortableIdeal I ↔
      IsMonomialIdeal I ∧ ∃ d ≥ 1, Finsupp.IsSortableExpFinset d (minimalMonomialFinset I) :=
  Iff.rfl

/-- Every sortable ideal is a monomial ideal. -/
theorem IsSortableIdeal.isMonomialIdeal {I : Ideal (MvPolynomial (Fin n) R)}
    (hI : IsSortableIdeal I) : IsMonomialIdeal I := hI.1

/-- The sorted graph `G_{I, s}` of an ideal `I` in `MvPolynomial (Fin n) R`, defined as
`Finsupp.sortedExpGraph (minimalMonomialFinset I)`. -/
noncomputable def sortedGraph (I : Ideal (MvPolynomial (Fin n) R)) :
    SimpleGraph ↥(minimalMonomialFinset I) :=
  Finsupp.sortedExpGraph (minimalMonomialFinset I)

/-- Definitional unfolding of `MvPolynomial.sortedGraph`. -/
lemma sortedGraph_def (I : Ideal (MvPolynomial (Fin n) R)) :
    sortedGraph I = Finsupp.sortedExpGraph (minimalMonomialFinset I) := rfl

@[simp, grind =] lemma sortedGraph_adj {I : Ideal (MvPolynomial (Fin n) R)}
    {u v : ↥(minimalMonomialFinset I)} :
    (sortedGraph I).Adj u v ↔ u ≠ v ∧ Finsupp.IsSortedExpPair u.val v.val := Iff.rfl

end SortableIdeal

end MvPolynomial

/-! ### 4. Concrete `Fin 3` degree-`3` benchmark witnesses -/

namespace Finsupp

/-- Benchmark exponent `(2, 0, 1)` on `Fin 3` representing `u = x₁² x₃` of degree `3`. -/
noncomputable def benchExpU : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1

/-- Definitional unfolding of `Finsupp.benchExpU`. -/
lemma benchExpU_def : benchExpU = Finsupp.single 0 2 + Finsupp.single 2 1 := rfl

/-- Benchmark exponent `(0, 1, 2)` on `Fin 3` representing `v = x₂ x₃²` of degree `3`. -/
noncomputable def benchExpV : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 2

/-- Definitional unfolding of `Finsupp.benchExpV`. -/
lemma benchExpV_def : benchExpV = Finsupp.single 1 1 + Finsupp.single 2 2 := rfl

/-- First sorted output `(1, 1, 1)` on `Fin 3` representing `u' = x₁ x₂ x₃` of degree `3`. -/
noncomputable def benchExpU' : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

/-- Definitional unfolding of `Finsupp.benchExpU'`. -/
lemma benchExpU'_def :
    benchExpU' = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 := rfl

/-- Second sorted output `(1, 0, 2)` on `Fin 3` representing `v' = x₁ x₃²` of degree `3`. -/
noncomputable def benchExpV' : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 2

/-- Definitional unfolding of `Finsupp.benchExpV'`. -/
lemma benchExpV'_def : benchExpV' = Finsupp.single 0 1 + Finsupp.single 2 2 := rfl

/-- Sorting `(x₁² x₃, x₂ x₃²)` on `Fin 3` yields `(x₁ x₂ x₃, x₁ x₃²)`. -/
@[simp] theorem sortExpPair_benchExpU_benchExpV :
    sortExpPair benchExpU benchExpV = (benchExpU', benchExpV') := by
  refine Prod.ext (prefixExpSum_eq_iff.mp fun r ↦ ?_) (prefixExpSum_eq_iff.mp fun r ↦ ?_) <;>
    fin_cases r <;> simp [benchExpU, benchExpV, benchExpU', benchExpV']

/-- `(x₁² x₃, x₂ x₃²)` is an unsorted exponent pair on `Fin 3`. -/
theorem not_isSortedExpPair_benchExpU_benchExpV : ¬ IsSortedExpPair benchExpU benchExpV := by
  rw [isSortedExpPair_iff, sortExpPair_benchExpU_benchExpV]
  rintro (h | h) <;>
    · have h0 := congrArg (fun x : Fin 3 →₀ ℕ ↦ prefixExpSum x 0) (Prod.ext_iff.mp h).1
      simp [benchExpU, benchExpV, benchExpU'] at h0

/-- `(x₁ x₂ x₃, x₁ x₃²)` is a sorted exponent pair on `Fin 3`. -/
theorem isSortedExpPair_benchExpU'_benchExpV' : IsSortedExpPair benchExpU' benchExpV' := by
  have h := isSortedExpPair_sortExpPair benchExpU benchExpV
  rwa [sortExpPair_benchExpU_benchExpV] at h

/-- Four-element `3`-sortable benchmark finset `{x₁²x₃, x₂x₃², x₁x₂x₃, x₁x₃²}` on `Fin 3`. -/
@[no_expose] noncomputable def benchSortableFinset : Finset (Fin 3 →₀ ℕ) := by
  classical exact {benchExpU, benchExpV, benchExpU', benchExpV'}

private lemma mem_benchSortableFinset_iff (α : Fin 3 →₀ ℕ) :
    α ∈ benchSortableFinset ↔
      α = benchExpU ∨ α = benchExpV ∨ α = benchExpU' ∨ α = benchExpV' := by
  classical unfold benchSortableFinset; simp

/-- `benchSortableFinset` has cardinality `4`. -/
theorem card_benchSortableFinset : benchSortableFinset.card = 4 := by
  classical
  unfold benchSortableFinset
  have hUV : benchExpU ≠ benchExpV := fun h ↦ by
    simpa [benchExpU, benchExpV] using congrArg (fun x ↦ prefixExpSum x 0) h
  have hUU' : benchExpU ≠ benchExpU' := fun h ↦ by
    simpa [benchExpU, benchExpU'] using congrArg (fun x ↦ prefixExpSum x 0) h
  have hUV' : benchExpU ≠ benchExpV' := fun h ↦ by
    simpa [benchExpU, benchExpV'] using congrArg (fun x ↦ prefixExpSum x 0) h
  have hVU' : benchExpV ≠ benchExpU' := fun h ↦ by
    simpa [benchExpV, benchExpU'] using congrArg (fun x ↦ prefixExpSum x 0) h
  have hVV' : benchExpV ≠ benchExpV' := fun h ↦ by
    simpa [benchExpV, benchExpV'] using congrArg (fun x ↦ prefixExpSum x 0) h
  have hU'V' : benchExpU' ≠ benchExpV' := fun h ↦ by
    simpa [benchExpU', benchExpV'] using congrArg (fun x ↦ prefixExpSum x 1) h
  simp [hUV, hUU', hUV', hVU', hVV', hU'V']

/-- `benchSortableFinset` is `3`-sortable on `Fin 3`. -/
theorem isSortableExpFinset_benchSortableFinset : IsSortableExpFinset 3 benchSortableFinset := by
  have hUU' : sortExpPair benchExpU benchExpU' = (benchExpU, benchExpU') := by
    rw [sortExpPair_eq_self_iff]; intro r; fin_cases r <;> simp [benchExpU, benchExpU']
  have hUV' : sortExpPair benchExpU benchExpV' = (benchExpU, benchExpV') := by
    rw [sortExpPair_eq_self_iff]; intro r; fin_cases r <;> simp [benchExpU, benchExpV']
  have hU'V : sortExpPair benchExpU' benchExpV = (benchExpU', benchExpV) := by
    rw [sortExpPair_eq_self_iff]; intro r; fin_cases r <;> simp [benchExpU', benchExpV]
  have hV'V : sortExpPair benchExpV' benchExpV = (benchExpV', benchExpV) := by
    rw [sortExpPair_eq_self_iff]; intro r; fin_cases r <;> simp [benchExpV', benchExpV]
  have hU'V' : sortExpPair benchExpU' benchExpV' = (benchExpU', benchExpV') := by
    rw [sortExpPair_eq_self_iff]; intro r; fin_cases r <;> simp [benchExpU', benchExpV']
  have hU'U : sortExpPair benchExpU' benchExpU = (benchExpU, benchExpU') :=
    (sortExpPair_comm benchExpU' benchExpU).trans hUU'
  have hV'U : sortExpPair benchExpV' benchExpU = (benchExpU, benchExpV') :=
    (sortExpPair_comm benchExpV' benchExpU).trans hUV'
  have hVU : sortExpPair benchExpV benchExpU = (benchExpU', benchExpV') :=
    (sortExpPair_comm benchExpV benchExpU).trans sortExpPair_benchExpU_benchExpV
  have hVU' : sortExpPair benchExpV benchExpU' = (benchExpU', benchExpV) :=
    (sortExpPair_comm benchExpV benchExpU').trans hU'V
  have hVV' : sortExpPair benchExpV benchExpV' = (benchExpV', benchExpV) :=
    (sortExpPair_comm benchExpV benchExpV').trans hV'V
  have hV'U' : sortExpPair benchExpV' benchExpU' = (benchExpU', benchExpV') :=
    (sortExpPair_comm benchExpV' benchExpU').trans hU'V'
  refine ⟨fun α hα ↦ ?_, fun α hα β hβ ↦ ?_⟩
  · rcases (mem_benchSortableFinset_iff α).mp hα with rfl | rfl | rfl | rfl <;>
      simp [benchExpU, benchExpV, benchExpU', benchExpV']
  · rcases (mem_benchSortableFinset_iff α).mp hα with rfl | rfl | rfl | rfl <;>
      rcases (mem_benchSortableFinset_iff β).mp hβ with rfl | rfl | rfl | rfl <;>
      simp [mem_benchSortableFinset_iff, sortExpPair_benchExpU_benchExpV, hVU, hUU', hU'U, hUV',
        hV'U, hU'V, hVU', hV'V, hVV', hU'V', hV'U']

end Finsupp

namespace MvPolynomial

section Benchmark
variable (R : Type*) [CommSemiring R]

/-- Polynomial benchmark evaluation `sort(x₁² x₃, x₂ x₃²) = (x₁ x₂ x₃, x₁ x₃²)` on `Fin 3`. -/
theorem sortMonomialPair_bench :
    sortMonomialPair (X (0 : Fin 3) ^ 2 * X 2 : MvPolynomial (Fin 3) R) (X 1 * X 2 ^ 2) =
      (X 0 * X 1 * X 2, X 0 * X 2 ^ 2) := by
  have hu : (X (0 : Fin 3) ^ 2 * X 2 : MvPolynomial (Fin 3) R) = monomial Finsupp.benchExpU 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul, Finsupp.benchExpU]
  have hv : (X (1 : Fin 3) * X 2 ^ 2 : MvPolynomial (Fin 3) R) = monomial Finsupp.benchExpV 1 := by
    rw [X, X_pow_eq_monomial, monomial_mul_monomial, one_mul, Finsupp.benchExpV]
  have hu' : (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) R) =
      monomial Finsupp.benchExpU' 1 := by
    rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul, Finsupp.benchExpU']
  have hv' : (X (0 : Fin 3) * X 2 ^ 2 : MvPolynomial (Fin 3) R) =
      monomial Finsupp.benchExpV' 1 := by
    rw [X, X_pow_eq_monomial, monomial_mul_monomial, one_mul, Finsupp.benchExpV']
  rw [hu, hv, hu', hv', sortMonomialPair_monomial_one, Finsupp.sortExpPair_benchExpU_benchExpV]

/-- Benchmark sortable monomial ideal in `MvPolynomial (Fin 3) R` spanned by
`{x₁²x₃, x₂x₃², x₁x₂x₃, x₁x₃²}`. -/
noncomputable def benchSortableIdeal : Ideal (MvPolynomial (Fin 3) R) :=
  Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : R)) ''
    (Finsupp.benchSortableFinset : Set (Fin 3 →₀ ℕ)))

/-- Over `[Nontrivial R]`, `benchSortableIdeal R` is a genuine `IsSortableIdeal` witness of degree
`3` on `Fin 3`. -/
theorem isSortableIdeal_benchSortableIdeal [Nontrivial R] :
    IsSortableIdeal (benchSortableIdeal R) := by
  have hmon : IsMonomialIdeal (benchSortableIdeal R) := isMonomialIdeal_span_monomial_image _
  have hanti : IsAntichain (· ≤ ·) (Finsupp.benchSortableFinset : Set (Fin 3 →₀ ℕ)) := by
    intro α hα β hβ hne hle
    have hdegα : α.degree = 3 := Finsupp.isSortableExpFinset_benchSortableFinset.degree_eq hα
    have hdegβ : β.degree = 3 := Finsupp.isSortableExpFinset_benchSortableFinset.degree_eq hβ
    obtain ⟨δ, rfl⟩ := exists_add_of_le hle
    rw [map_add, hdegα] at hdegβ
    have hδ0 : δ = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    exact hne (by simp [hδ0])
  have hmin_set : (Finsupp.benchSortableFinset : Set (Fin 3 →₀ ℕ)) =
      minimalMonomialExponents (benchSortableIdeal R) :=
    (hmon.eq_minimalMonomialExponents_iff).mpr ⟨hanti, rfl⟩
  have hmin : minimalMonomialFinset (benchSortableIdeal R) = Finsupp.benchSortableFinset :=
    Finset.coe_inj.mp (by rw [coe_minimalMonomialFinset, hmin_set])
  exact ⟨hmon, 3, by omega, hmin ▸ Finsupp.isSortableExpFinset_benchSortableFinset⟩

end Benchmark

end MvPolynomial
