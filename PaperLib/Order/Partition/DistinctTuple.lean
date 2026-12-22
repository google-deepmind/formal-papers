module

public import PaperLib.Order.Partition.Mobius
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

/-!
# Distinct-Tuple Sums, Partition Möbius Inversion, Peeling Recurrences, and Permutation Orbits

Reusable infrastructure for sums over injective tuples `ι ↪ α` (`Finpartition.injPowerSum` and
general multiplicative weights), kernel-partition characterization of injectivity, Rota Möbius
inversion on the partition lattice expressing injective-tuple sums via block-coincidence
partitions, fast one-step and two-step peeling recurrences avoiding exponential Bell-number
expansions, and permutation-to-embedding orbit multiplicity sums.

## Main declarations

- `Finpartition.ker_eq_bot_iff_injective`: `ker s = ⊥ ↔ Function.Injective s`.
- `Finpartition.sum_prod_of_le_ker_eq_prod_sum_prod`: sum-product factorization of `∏ i, f i (s i)`
  over tuples `s : ι → α` with `κ ≤ ker s`.
- `Finpartition.sum_embedding_prod_eq_sum_mu`,
  `Finpartition.sum_embedding_prod_eq_sum_finpartition`: general Möbius inversion formula
  expressing `∑ s : ι ↪ α, ∏ i, f i (s i)` as a weighted sum over `Finpartition (univ : Finset ι)`.
- `Finpartition.sum_embedding_pow_eq_sum_finpartition`: power-sum specialization
  `∑ s : ι ↪ α, ∏ i, z (s i) ^ e i` in terms of block-summed exponents.
- `Finpartition.embeddingFinSuccEquiv`, `Finpartition.sum_embedding_fin_succ_subtype`,
  `Finpartition.sum_embedding_fin_succ`, `Finpartition.sum_embedding_fin_succ_tail`:
  canonical head-tail decomposition and one-step peeling of `Fin (m + 1) ↪ α` sums.
- `Finpartition.injPowerSum`, `Finpartition.injPowerSum_def`, `Finpartition.injPowerSum_zero`,
  `Finpartition.injPowerSum_one`, `Finpartition.injPowerSum_succ`,
  `Finpartition.injPowerSum_succ_tail`, `Finpartition.injPowerSum_two`,
  `Finpartition.injPowerSum_eq_sum_finpartition`, `Finpartition.injPowerSum_const_zero`,
  `Finpartition.injPowerSum_comp_perm`: injective power sums and their one-step recurrence.
- `Finpartition.sum_sdiff_univ_sq_sub`, `Finpartition.sum_embedding_fin_add_two_emb`,
  `Finpartition.sum_embedding_fin_add_two`, `Finpartition.sum_embedding_fin_add_two_sq_sub`:
  two-step pair peeling and squared-difference complement identity.
- `Finpartition.sum_perm_comp_embedding_of_fintype`, `Finpartition.sum_perm_comp_embedding`,
  `Finpartition.sum_perm_comp_castLE`: permutation-to-embedding orbit sum theorems with fiber
  multiplicity `(n - v)!`.

## References

* Cordian Riener, Boris Shapiro, *Discriminants of derivatives: square graphs and sums of
  squares*, arXiv:2605.25743 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Finpartition

/-! ### 1. Kernel characterization and Möbius inversion for injective-tuple sums -/

section KernelAndMobius

/-- A tuple `s : ι → α` is injective if and only if its kernel partition `ker s` is the discrete
partition `⊥`. -/
theorem ker_eq_bot_iff_injective {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {s : ι → α} : ker s = ⊥ ↔ Function.Injective s := by
  refine ⟨fun h i j hij ↦ ?_, fun hs ↦ ext_of_part fun i hi ↦ ?_⟩
  · have hj : j ∈ (⊥ : Finpartition (univ : Finset ι)).part i := by
      rw [← h]
      exact mem_part_ker_iff.mpr hij
    rw [part_bot (mem_univ i), mem_singleton] at hj
    exact hj.symm
  · rw [part_bot hi]
    ext j
    rw [mem_part_ker_iff, mem_singleton]
    exact ⟨fun hij ↦ hs hij.symm, fun hj ↦ hj ▸ rfl⟩

/-- Factoring a product `∏ i, f i (s i)` summed over all tuples `s : ι → α` whose kernel partition
coarsens `κ` (`κ ≤ ker s`) into a product over the blocks of `κ`. -/
theorem sum_prod_of_le_ker_eq_prod_sum_prod {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [CommSemiring R]
    (κ : Finpartition (univ : Finset ι)) (f : ι → α → R) :
    ∑ s : ι → α with κ ≤ ker s, ∏ i : ι, f i (s i) =
      ∏ B ∈ κ.parts, ∑ a : α, ∏ i ∈ B, f i a := by
  let g : Finset ι → α → R := fun B a ↦ ∏ i ∈ B, f i a
  have hpi : (Fintype.piFinset fun _ : ι ↦ (univ : Finset α)) = univ := by
    ext s
    simp
  have hdisj : (κ.parts : Set (Finset ι)).PairwiseDisjoint id := κ.disjoint
  have hlhs : ∑ s : ι → α with κ ≤ ker s, ∏ i : ι, f i (s i) =
      ∑ s ∈ (Fintype.piFinset fun _ : ι ↦ (univ : Finset α)).filter (fun s ↦ κ ≤ ker s),
        ∏ K ∈ κ.parts.attach, g K.val (s (κ.partRep K.property)) := by
    rw [hpi]
    refine sum_congr rfl fun s hs ↦ ?_
    have hsle : κ ≤ ker s := (mem_filter.mp hs).2
    have hprod : ∏ i : ι, f i (s i) = ∏ B ∈ κ.parts, ∏ i ∈ B, f i (s i) := by
      conv_lhs => rw [← κ.biUnion_parts]
      exact prod_biUnion hdisj
    rw [hprod, ← prod_attach κ.parts (fun B ↦ ∏ i ∈ B, f i (s i))]
    refine prod_congr rfl fun K _ ↦ prod_congr rfl fun i hi ↦ ?_
    rw [apply_eq_apply_partRep_of_le_ker hsle K.property hi]
  rw [hlhs, sum_prod_of_le_ker_eq_prod_sum]
  exact prod_attach κ.parts (fun B ↦ ∑ a : α, g B a)

/-- General Möbius inversion identity expressing an injective-tuple product sum via the partition
lattice Möbius function `IncidenceAlgebra.mu`. -/
theorem sum_embedding_prod_eq_sum_mu {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [CommRing R] (f : ι → α → R) :
    ∑ s : ι ↪ α, ∏ i : ι, f i (s i) =
      ∑ π : Finpartition (univ : Finset ι),
        IncidenceAlgebra.mu R ⊥ π * ∏ B ∈ π.parts, ∑ a : α, ∏ i ∈ B, f i a := by
  classical
  let F : Finpartition (univ : Finset ι) → R :=
    fun κ ↦ ∑ s : ι → α with ker s = κ, ∏ i : ι, f i (s i)
  let G : Finpartition (univ : Finset ι) → R :=
    fun κ ↦ ∑ s : ι → α with κ ≤ ker s, ∏ i : ι, f i (s i)
  have hG : ∀ κ : Finpartition (univ : Finset ι), G κ = ∑ π ∈ Ici κ, F π := by
    intro κ
    dsimp only [G, F]
    rw [sum_fiberwise_ker]
    have hIci : Ici κ = univ.filter (fun π ↦ κ ≤ π) := by
      ext π
      simp
    rw [hIci, sum_filter]
    refine sum_congr rfl fun π _ ↦ ?_
    split_ifs with hκπ
    · refine sum_congr ?_ fun _ _ ↦ rfl
      ext s
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hκπ, h⟩⟩
    · refine sum_eq_zero fun s hs ↦ ?_
      exfalso
      simp only [mem_filter, mem_univ, true_and] at hs
      exact hκπ (hs.2 ▸ hs.1)
  have hinv := IncidenceAlgebra.moebius_inversion_top F G hG ⊥
  have hbot : F ⊥ = ∑ s : ι ↪ α, ∏ i : ι, f i (s i) := by
    symm
    refine sum_bij (fun s _ ↦ (s : ι → α)) (fun s _ ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
      (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · exact mem_filter.mpr ⟨mem_univ _, ker_eq_bot_iff_injective.mpr s.injective⟩
    · exact DFunLike.coe_injective h
    · have hinj : Function.Injective t := ker_eq_bot_iff_injective.mp (mem_filter.mp ht).2
      exact ⟨⟨t, hinj⟩, mem_univ _, rfl⟩
  have hIci_bot : Ici (⊥ : Finpartition (univ : Finset ι)) = univ := by
    ext π
    simp
  rw [← hbot, hinv, hIci_bot]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [show G π = ∏ B ∈ π.parts, ∑ a : α, ∏ i ∈ B, f i a from
    sum_prod_of_le_ker_eq_prod_sum_prod π f]

/-- **Möbius inversion formula for injective-tuple sums**: for any commutative ring `R` and weight
family `f : ι → α → R`, the sum over all embeddings `s : ι ↪ α` of `∏ i, f i (s i)` expands over
finite partitions `π` of `univ : Finset ι` with Rota Möbius weight
`(-1) ^ (|ι| - |π|) * ∏ B ∈ π, (|B| - 1)!`. -/
theorem sum_embedding_prod_eq_sum_finpartition {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [CommRing R] (f : ι → α → R) :
    ∑ s : ι ↪ α, ∏ i : ι, f i (s i) =
      ∑ π : Finpartition (univ : Finset ι),
        (-1 : R) ^ (Fintype.card ι - #π.parts) *
          (∏ B ∈ π.parts, ((#B - 1).factorial : R)) *
          ∏ B ∈ π.parts, ∑ a : α, ∏ i ∈ B, f i a := by
  rw [sum_embedding_prod_eq_sum_mu f]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [IncidenceAlgebra.mu_bot_finpartition π, card_univ]

/-- **Power-sum Möbius inversion formula** for injective tuples: for any `z : α → R` and exponent
tuple `e : ι → ℕ`, `∑ s : ι ↪ α, ∏ i, z (s i) ^ e i` expands over `Finpartition (univ : Finset ι)`
as `∑ π, (∏ B ∈ π, (-1)^(|B|-1) (|B|-1)!) * ∏ B ∈ π, ∑ a, z a ^ (∑ i ∈ B, e i)`. -/
theorem sum_embedding_pow_eq_sum_finpartition {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [CommRing R] (z : α → R) (e : ι → ℕ) :
    ∑ s : ι ↪ α, ∏ i : ι, z (s i) ^ e i =
      ∑ π : Finpartition (univ : Finset ι),
        (∏ B ∈ π.parts, (-1 : R) ^ (#B - 1) * ((#B - 1).factorial : R)) *
          ∏ B ∈ π.parts, ∑ a : α, z a ^ (∑ i ∈ B, e i) := by
  rw [sum_embedding_prod_eq_sum_finpartition (fun i a ↦ z a ^ e i)]
  refine sum_congr rfl fun π _ ↦ ?_
  have hsum : ∑ B ∈ π.parts, (#B - 1) = Fintype.card ι - #π.parts := by
    have hcard : (∑ B ∈ π.parts, (#B - 1)) + #π.parts = Fintype.card ι := by
      rw [card_eq_sum_ones, ← sum_add_distrib]
      calc ∑ B ∈ π.parts, (#B - 1 + 1)
          = ∑ B ∈ π.parts, #B :=
              sum_congr rfl fun B hB ↦ Nat.sub_add_cancel (π.nonempty_of_mem_parts hB).card_pos
        _ = #(univ : Finset ι) := π.sum_card_parts
        _ = Fintype.card ι := card_univ
    omega
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, hsum]
  congr 1
  refine prod_congr rfl fun B _ ↦ sum_congr rfl fun a _ ↦ ?_
  exact prod_pow_eq_pow_sum B e (z a)

end KernelAndMobius

/-! ### 2. One-step peeling recurrences and injective power sums -/

section Peeling

/-- Canonical equivalence decomposing an embedding `Fin (m + 1) ↪ α` into its tail `Fin m ↪ α`
and its head element `s 0` outside the range of its tail. -/
def embeddingFinSuccEquiv (m : ℕ) (α : Type*) :
    (Fin (m + 1) ↪ α) ≃ Σ t : Fin m ↪ α, {a : α // a ∉ Set.range t} where
  toFun s := ⟨Fin.Embedding.tail s,
    ⟨s 0, fun ⟨i, hi⟩ ↦ Fin.succ_ne_zero i (s.injective hi)⟩⟩
  invFun p := Fin.Embedding.cons p.1 p.2.property
  left_inv s := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => rfl
  right_inv p := by
    rcases p with ⟨t, ⟨a, ha⟩⟩
    ext
    · simp [Fin.Embedding.tail_cons]
    · simp

/-- Forward evaluation of `Finpartition.embeddingFinSuccEquiv`. -/
@[simp, grind =]
theorem embeddingFinSuccEquiv_apply {m : ℕ} {α : Type*} (s : Fin (m + 1) ↪ α) :
    embeddingFinSuccEquiv m α s =
      ⟨Fin.Embedding.tail s,
        ⟨s 0, fun ⟨i, hi⟩ ↦ Fin.succ_ne_zero i (s.injective hi)⟩⟩ := by
  rfl

/-- Inverse evaluation of `Finpartition.embeddingFinSuccEquiv`. -/
@[simp, grind =]
theorem embeddingFinSuccEquiv_symm_apply {m : ℕ} {α : Type*}
    (p : Σ t : Fin m ↪ α, {a : α // a ∉ Set.range t}) :
    (embeddingFinSuccEquiv m α).symm p = Fin.Embedding.cons p.1 p.2.property := by
  rfl

/-- One-step peeling identity for sums over `Fin (m + 1) ↪ α` indexed by the subtype of values
outside `Set.range t`. -/
theorem sum_embedding_fin_succ_subtype {m : ℕ} {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (F : (Fin (m + 1) ↪ α) → M) :
    ∑ s : Fin (m + 1) ↪ α, F s =
      ∑ t : Fin m ↪ α, ∑ a : {a : α // a ∉ Set.range t}, F (Fin.Embedding.cons t a.property) := by
  rw [← Fintype.sum_equiv (embeddingFinSuccEquiv m α).symm _ F (fun _ ↦ rfl),
    Fintype.sum_sigma]
  rfl

/-- One-step peeling identity for sums over `Fin (m + 1) ↪ α` over the filtered finset
`(Finset.univ.filter (fun a ↦ a ∉ Set.range t)).attach`. -/
theorem sum_embedding_fin_succ {m : ℕ} {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (F : (Fin (m + 1) ↪ α) → M) :
    ∑ s : Fin (m + 1) ↪ α, F s =
      ∑ t : Fin m ↪ α, ∑ a ∈ (univ.filter (fun a ↦ a ∉ Set.range t)).attach,
        F (Fin.Embedding.cons t (mem_filter.mp a.property).2) := by
  rw [sum_embedding_fin_succ_subtype F]
  refine sum_congr rfl fun t _ ↦ ?_
  let e : {a : α // a ∉ Set.range t} ≃
      (univ.filter (fun a ↦ a ∉ Set.range t) : Finset α) :=
    { toFun := fun a ↦ ⟨a.val, mem_filter.mpr ⟨mem_univ _, a.property⟩⟩
      invFun := fun a ↦ ⟨a.val, (mem_filter.mp a.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine (Fintype.sum_equiv e _ (fun a ↦ F (Fin.Embedding.cons t (mem_filter.mp a.property).2))
    (fun _ ↦ rfl)).trans ?_
  change ∑ a ∈ (univ : Finset (univ.filter fun a ↦ a ∉ Set.range t)),
    F (Fin.Embedding.cons t (mem_filter.mp a.property).2) = _
  rw [Finset.univ_eq_attach]

/-- One-step peeling identity for sums `∑ s : Fin (m + 1) ↪ α, G (Fin.Embedding.tail s) (s 0)`
requiring no subtype or `.attach` wrapper on the RHS. -/
theorem sum_embedding_fin_succ_tail {m : ℕ} {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (G : (Fin m ↪ α) → α → M) :
    ∑ s : Fin (m + 1) ↪ α, G (Fin.Embedding.tail s) (s 0) =
      ∑ t : Fin m ↪ α, ∑ a ∈ univ \ univ.image t, G t a := by
  rw [sum_embedding_fin_succ]
  refine sum_congr rfl fun t _ ↦ ?_
  have hcongr : ∑ a ∈ (univ.filter (fun a ↦ a ∉ Set.range t)).attach,
      G (Fin.Embedding.tail (Fin.Embedding.cons t (mem_filter.mp a.property).2))
        (Fin.Embedding.cons t (mem_filter.mp a.property).2 0) =
      ∑ a ∈ (univ.filter (fun a ↦ a ∉ Set.range t)).attach, G t a.val := by
    refine sum_congr rfl fun a _ ↦ ?_
    simp [Fin.Embedding.tail_cons]
  rw [hcongr, sum_attach (univ.filter (fun a ↦ a ∉ Set.range t)) (fun a ↦ G t a)]
  congr 1
  ext a
  simp [Set.mem_range]

/-- Injective power sum `∑ s : Fin m ↪ α, ∏ i, z (s i) ^ e i` over distinct `m`-tuples in `α`. -/
noncomputable def injPowerSum {m : ℕ} {α R : Type*} [Fintype α] [CommSemiring R]
    (z : α → R) (e : Fin m → ℕ) : R :=
  ∑ s : Fin m ↪ α, ∏ i : Fin m, z (s i) ^ e i

/-- Definitional unfolding of `Finpartition.injPowerSum`. -/
theorem injPowerSum_def {m : ℕ} {α R : Type*} [Fintype α] [CommSemiring R]
    (z : α → R) (e : Fin m → ℕ) :
    injPowerSum z e = ∑ s : Fin m ↪ α, ∏ i : Fin m, z (s i) ^ e i := by
  rfl

/-- An empty injective power sum equals `1`. -/
@[simp]
theorem injPowerSum_zero {α R : Type*} [Fintype α] [CommSemiring R]
    (z : α → R) (e : Fin 0 → ℕ) :
    injPowerSum z e = 1 := by
  simp [injPowerSum_def]

/-- A `Fin 1` injective power sum reduces to a single power sum over `α`. -/
@[simp]
theorem injPowerSum_one {α R : Type*} [Fintype α] [CommSemiring R]
    (z : α → R) (e : Fin 1 → ℕ) :
    injPowerSum z e = ∑ a : α, z a ^ e 0 := by
  rw [injPowerSum_def]
  exact Fintype.sum_equiv Equiv.embeddingUnique _ (fun a ↦ z a ^ e 0)
    (fun s ↦ by simp [Equiv.embeddingUnique])

/-- One-step peeling recurrence for `Finpartition.injPowerSum` on `Fin.cons e₀ e`:
`injPowerSum z (Fin.cons e₀ e)` equals
`p_{e₀} * injPowerSum z e - ∑ j, injPowerSum z (update e j (e j + e₀))`. -/
theorem injPowerSum_succ {m : ℕ} {α R : Type*} [Fintype α] [CommRing R]
    (z : α → R) (e₀ : ℕ) (e : Fin m → ℕ) :
    injPowerSum z (Fin.cons e₀ e) =
      (∑ a : α, z a ^ e₀) * injPowerSum z e -
        ∑ j : Fin m, injPowerSum z (Function.update e j (e j + e₀)) := by
  classical
  rw [injPowerSum_def]
  have hfac : ∀ s : Fin (m + 1) ↪ α,
      (∏ i : Fin (m + 1), z (s i) ^ Fin.cons e₀ e i) =
        (∏ i : Fin m, z ((Fin.Embedding.tail s) i) ^ e i) * z (s 0) ^ e₀ := fun s ↦ by
    rw [Fin.prod_univ_succ, Fin.cons_zero, mul_comm]
    congr 1
  simp_rw [hfac]
  rw [sum_embedding_fin_succ_tail (fun t a ↦ (∏ i : Fin m, z (t i) ^ e i) * z a ^ e₀)]
  have hinner : ∀ t : Fin m ↪ α,
      (∑ a ∈ univ \ univ.image t, (∏ i : Fin m, z (t i) ^ e i) * z a ^ e₀) =
        (∑ a : α, z a ^ e₀) * (∏ i : Fin m, z (t i) ^ e i) -
          ∑ j : Fin m, ∏ i : Fin m, z (t i) ^ Function.update e j (e j + e₀) i := by
    intro t
    rw [← mul_sum, sum_sdiff_eq_sub (subset_univ _), sum_image (fun x _ y _ h ↦ t.injective h),
      mul_sub, mul_comm (∏ i : Fin m, z (t i) ^ e i), mul_sum]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← mul_prod_erase univ (fun i : Fin m ↦ z (t i) ^ e i) (mem_univ j),
      ← mul_prod_erase univ (fun i : Fin m ↦ z (t i) ^ Function.update e j (e j + e₀) i)
        (mem_univ j),
      Function.update_self, pow_add]
    have hrest : ∏ i ∈ univ.erase j, z (t i) ^ Function.update e j (e j + e₀) i =
        ∏ i ∈ univ.erase j, z (t i) ^ e i :=
      prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [hrest]
    ring
  simp_rw [hinner, sum_sub_distrib, ← mul_sum, injPowerSum_def]
  congr 1
  exact sum_comm

/-- One-step peeling recurrence for `Finpartition.injPowerSum` on any exponent tuple
`e : Fin (m + 1) → ℕ` via `e 0` and `Fin.tail e`. -/
theorem injPowerSum_succ_tail {m : ℕ} {α R : Type*} [Fintype α] [CommRing R]
    (z : α → R) (e : Fin (m + 1) → ℕ) :
    injPowerSum z e =
      (∑ a : α, z a ^ e 0) * injPowerSum z (Fin.tail e) -
        ∑ j : Fin m, injPowerSum z (Function.update (Fin.tail e) j (e j.succ + e 0)) := by
  have he : Fin.cons (e 0) (Fin.tail e) = e := Fin.cons_self_tail e
  conv_lhs => rw [← he]
  exact injPowerSum_succ z (e 0) (Fin.tail e)

/-- Exact two-variable formula for `Finpartition.injPowerSum` on `Fin 2`:
`injPowerSum z e = p_{e 0} * p_{e 1} - p_{e 0 + e 1}`. -/
theorem injPowerSum_two {α R : Type*} [Fintype α] [CommRing R]
    (z : α → R) (e : Fin 2 → ℕ) :
    injPowerSum z e =
      (∑ a : α, z a ^ e 0) * (∑ a : α, z a ^ e 1) - ∑ a : α, z a ^ (e 0 + e 1) := by
  rw [injPowerSum_succ_tail, Fin.sum_univ_one]
  simp [Fin.tail, Function.update_self, add_comm]

/-- Möbius-inversion expansion of `Finpartition.injPowerSum` over
`Finpartition (univ : Finset (Fin m))`. -/
theorem injPowerSum_eq_sum_finpartition {m : ℕ} {α R : Type*} [Fintype α] [CommRing R]
    (z : α → R) (e : Fin m → ℕ) :
    injPowerSum z e =
      ∑ π : Finpartition (univ : Finset (Fin m)),
        (∏ B ∈ π.parts, (-1 : R) ^ (#B - 1) * ((#B - 1).factorial : R)) *
          ∏ B ∈ π.parts, ∑ a : α, z a ^ (∑ i ∈ B, e i) :=
  sum_embedding_pow_eq_sum_finpartition z e

/-- With all exponents zero, `Finpartition.injPowerSum` counts embeddings
`(Fintype.card α).descFactorial m`. -/
theorem injPowerSum_const_zero {m : ℕ} {α R : Type*} [Fintype α] [CommSemiring R]
    (z : α → R) :
    injPowerSum z (fun _ : Fin m ↦ 0) = ((Fintype.card α).descFactorial m : R) := by
  simp [injPowerSum_def, Fintype.card_embedding_eq]

/-- Permuting the exponent tuple leaves `Finpartition.injPowerSum` invariant. -/
theorem injPowerSum_comp_perm {m : ℕ} {α R : Type*} [Fintype α] [CommSemiring R]
    (z : α → R) (e : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    injPowerSum z (e ∘ σ) = injPowerSum z e := by
  rw [injPowerSum_def, injPowerSum_def]
  refine Fintype.sum_equiv (Equiv.embeddingCongr σ (Equiv.refl α)) _ _ fun s ↦ ?_
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  simp

/-- Closed algebraic identity for the squared-difference sum over distinct pairs in `univ \ S`:
`∑ a ∈ univ \ S, ∑ b ∈ (univ \ S).erase a, (z a - z b) ^ 2` expressed via `|α| - |S|`, `p₁`,
and `p₂`. -/
theorem sum_sdiff_univ_sq_sub {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (S : Finset α) (z : α → R) :
    ∑ a ∈ univ \ S, ∑ b ∈ (univ \ S).erase a, (z a - z b) ^ 2 =
      2 * ((Fintype.card α : R) - (#S : R)) * (∑ x, z x ^ 2 - ∑ x ∈ S, z x ^ 2) -
        2 * (∑ x, z x - ∑ x ∈ S, z x) ^ 2 := by
  let U : Finset α := univ \ S
  have hdiag : ∀ a ∈ U, ∑ b ∈ U.erase a, (z a - z b) ^ 2 = ∑ b ∈ U, (z a - z b) ^ 2 := by
    intro a ha
    rw [sum_erase_eq_sub ha, sub_self, zero_pow two_ne_zero, sub_zero]
  have hexp : ∑ a ∈ U, ∑ b ∈ U, (z a - z b) ^ 2 =
      2 * (#U : R) * (∑ x ∈ U, z x ^ 2) - 2 * (∑ x ∈ U, z x) ^ 2 := by
    have hterm : ∀ a b : α, (z a - z b) ^ 2 = z a ^ 2 + z b ^ 2 - 2 * (z a * z b) := fun a b ↦ by
      ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← sum_mul]
    ring
  have hUcard : (#U : R) = (Fintype.card α : R) - (#S : R) := by
    change (#(univ \ S) : R) = _
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Nat.cast_sub (card_le_univ S)]
  have hUsum1 : ∑ x ∈ U, z x = ∑ x : α, z x - ∑ x ∈ S, z x := by
    exact sum_sdiff_eq_sub (subset_univ S)
  have hUsum2 : ∑ x ∈ U, z x ^ 2 = ∑ x : α, z x ^ 2 - ∑ x ∈ S, z x ^ 2 := by
    exact sum_sdiff_eq_sub (subset_univ S)
  rw [sum_congr rfl hdiag, hexp, hUcard, hUsum1, hUsum2]

/-- Two-step peeling identity for sums over `Fin (m + 2) ↪ α` depending on
`Fin.Embedding.tail (Fin.Embedding.tail s)`, `s 0`, and `s 1`. -/
theorem sum_embedding_fin_add_two_emb {m : ℕ} {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (G : (Fin m ↪ α) → α → α → M) :
    ∑ s : Fin (m + 2) ↪ α, G (Fin.Embedding.tail (Fin.Embedding.tail s)) (s 0) (s 1) =
      ∑ t : Fin m ↪ α, ∑ a ∈ univ \ univ.image t,
        ∑ b ∈ (univ \ univ.image t).erase a, G t a b := by
  let H : (Fin (m + 1) ↪ α) → α → M :=
    fun u a ↦ G (Fin.Embedding.tail u) a (u 0)
  have hstep1 : ∑ s : Fin (m + 2) ↪ α, G (Fin.Embedding.tail (Fin.Embedding.tail s)) (s 0) (s 1) =
      ∑ u : Fin (m + 1) ↪ α, ∑ a ∈ univ \ univ.image u, G (Fin.Embedding.tail u) a (u 0) :=
    sum_embedding_fin_succ_tail H
  have himg : ∀ u : Fin (m + 1) ↪ α,
      univ \ univ.image u = (univ \ univ.image (Fin.Embedding.tail u)).erase (u 0) := by
    intro u
    ext x
    simp only [mem_sdiff, mem_univ, mem_image, true_and, mem_erase, not_exists, Fin.forall_fin_succ]
    refine ⟨fun ⟨h0, htail⟩ ↦ ⟨Ne.symm h0, fun i ↦ htail i⟩,
      fun ⟨hx0, htail⟩ ↦ ⟨hx0.symm, fun i ↦ htail i⟩⟩
  simp_rw [himg] at hstep1
  let K : (Fin m ↪ α) → α → M :=
    fun t b ↦ ∑ a ∈ (univ \ univ.image t).erase b, G t a b
  rw [hstep1, sum_embedding_fin_succ_tail K]
  refine sum_congr rfl fun t _ ↦ ?_
  dsimp only [K]
  let S : Finset α := univ \ univ.image t
  have herase_l : ∀ b : α, ∑ a ∈ S.erase b, G t a b =
      ∑ a ∈ S, if a ≠ b then G t a b else 0 := fun b ↦ by
    rw [← sum_filter]
    exact sum_congr (by ext a; simp [mem_erase, mem_filter, and_comm]) fun _ _ ↦ rfl
  have herase_r : ∀ a : α, ∑ b ∈ S.erase a, G t a b =
      ∑ b ∈ S, if a ≠ b then G t a b else 0 := fun a ↦ by
    rw [← sum_filter]
    exact sum_congr (by ext b; simp [mem_erase, mem_filter, ne_comm, and_comm]) fun _ _ ↦ rfl
  change ∑ b ∈ S, ∑ a ∈ S.erase b, G t a b = ∑ a ∈ S, ∑ b ∈ S.erase a, G t a b
  simp_rw [herase_l, herase_r]
  exact sum_comm

/-- Two-step peeling identity for sums over `Fin (m + 2) ↪ α` with a function argument
`G : (Fin m → α) → α → α → M` applied to `fun i : Fin m ↦ s i.succ.succ`, `s 0`, and `s 1`. -/
theorem sum_embedding_fin_add_two {m : ℕ} {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (G : (Fin m → α) → α → α → M) :
    ∑ s : Fin (m + 2) ↪ α, G (fun i : Fin m ↦ s i.succ.succ) (s 0) (s 1) =
      ∑ t : Fin m ↪ α, ∑ a ∈ univ \ univ.image t,
        ∑ b ∈ (univ \ univ.image t).erase a, G t a b :=
  sum_embedding_fin_add_two_emb (fun t a b ↦ G t a b)

/-- Combined two-step squared-difference peeling theorem for `F (t) * (z (s 0) - z (s 1)) ^ 2`,
eliminating both the inner double sum and all `Finset.sdiff` terms in one step. -/
theorem sum_embedding_fin_add_two_sq_sub {m : ℕ} {α R : Type*} [Fintype α] [CommRing R]
    (z : α → R) (F : (Fin m ↪ α) → R) :
    ∑ s : Fin (m + 2) ↪ α,
        F (Fin.Embedding.tail (Fin.Embedding.tail s)) * (z (s 0) - z (s 1)) ^ 2 =
      ∑ t : Fin m ↪ α, F t *
        (2 * ((Fintype.card α : R) - (m : R)) * (∑ x, z x ^ 2 - ∑ i : Fin m, z (t i) ^ 2) -
          2 * (∑ x, z x - ∑ i : Fin m, z (t i)) ^ 2) := by
  classical
  rw [sum_embedding_fin_add_two_emb (fun t a b ↦ F t * (z a - z b) ^ 2)]
  refine sum_congr rfl fun t _ ↦ ?_
  simp_rw [← mul_sum]
  rw [sum_sdiff_univ_sq_sub (univ.image t) z, card_image_of_injective _ t.injective, card_univ,
    Fintype.card_fin, sum_image (fun x _ y _ h ↦ t.injective h),
    sum_image (fun x _ y _ h ↦ t.injective h)]

end Peeling

/-! ### 3. Permutation-to-embedding orbit sum theorem -/

section PermOrbits

private noncomputable def stabPermEquivComplPerm {α β : Type*} (e₀ : α ↪ β) :
    {ρ : Equiv.Perm β // e₀.trans ρ.toEmbedding = e₀} ≃
      Equiv.Perm {b : β // b ∉ Set.range e₀} := by
  classical
  let eId : Equiv.Perm {b : β // b ∈ Set.range e₀} := Equiv.refl _
  refine
    { toFun := fun ρ ↦
        { toFun := fun b ↦ ⟨ρ.val b.val, fun ⟨a, ha⟩ ↦ b.property ⟨a, by
            have hfix : ρ.val (e₀ a) = e₀ a := DFunLike.congr_fun ρ.property a
            exact ρ.val.injective (hfix.trans ha)⟩⟩
          invFun := fun b ↦ ⟨ρ.val.symm b.val, fun ⟨a, ha⟩ ↦ b.property ⟨a, by
            have hfix : ρ.val (e₀ a) = e₀ a := DFunLike.congr_fun ρ.property a
            exact hfix.symm.trans ((congrArg ρ.val ha).trans (ρ.val.apply_symm_apply b.val))⟩⟩
          left_inv := fun b ↦ Subtype.ext (ρ.val.symm_apply_apply b.val)
          right_inv := fun b ↦ Subtype.ext (ρ.val.apply_symm_apply b.val) }
      invFun := fun π ↦
        ⟨Equiv.Perm.subtypeCongr eId π,
          DFunLike.ext _ _ fun a ↦ by
            change (Equiv.Perm.subtypeCongr eId π) (e₀ a) = e₀ a
            rw [Equiv.Perm.subtypeCongr.left_apply eId π ⟨a, rfl⟩]
            rfl⟩
      left_inv := fun ρ ↦ by
        ext b
        by_cases hb : b ∈ Set.range e₀
        · obtain ⟨a, rfl⟩ := hb
          have hfix : ρ.val (e₀ a) = e₀ a := DFunLike.congr_fun ρ.property a
          exact (Equiv.Perm.subtypeCongr.left_apply eId _ ⟨a, rfl⟩).trans hfix.symm
        · exact Equiv.Perm.subtypeCongr.right_apply eId _ hb
      right_inv := fun π ↦ by
        ext b
        exact Equiv.Perm.subtypeCongr.right_apply eId π b.property }

/-- Orbit-stabilizer sum identity over arbitrary finite types: pushing a fixed embedding
`e₀ : α ↪ β` forward along all permutations `σ : Equiv.Perm β` covers every embedding
`ι : α ↪ β` exactly `(#β - #α)!` times. -/
theorem sum_perm_comp_embedding_of_fintype {α β M : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [AddCommMonoid M] (e₀ : α ↪ β) (f : (α ↪ β) → M) :
    ∑ σ : Equiv.Perm β, f (e₀.trans σ.toEmbedding) =
      (Fintype.card β - Fintype.card α).factorial • ∑ ι : α ↪ β, f ι := by
  classical
  have hfib : ∑ σ : Equiv.Perm β, f (e₀.trans σ.toEmbedding) =
      ∑ ι : α ↪ β,
        #(univ.filter (fun σ : Equiv.Perm β ↦ e₀.trans σ.toEmbedding = ι)) • f ι := by
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Equiv.Perm β)))
      (t := (univ : Finset (α ↪ β))) (g := fun σ ↦ e₀.trans σ.toEmbedding)
      (fun _ _ ↦ mem_univ _) (fun σ ↦ f (e₀.trans σ.toEmbedding))]
    refine sum_congr rfl fun ι _ ↦ ?_
    rw [sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.mp hσ).2], sum_const]
  have hcard : ∀ ι : α ↪ β,
      #(univ.filter (fun σ : Equiv.Perm β ↦ e₀.trans σ.toEmbedding = ι)) =
        (Fintype.card β - Fintype.card α).factorial := by
    intro ι
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair e₀ ι e₀.injective ι.injective
    let eFib : {σ : Equiv.Perm β // e₀.trans σ.toEmbedding = ι} ≃
        {ρ : Equiv.Perm β // e₀.trans ρ.toEmbedding = e₀} :=
      { toFun := fun σ ↦ ⟨τ⁻¹ * σ.val, DFunLike.ext _ _ fun a ↦ by
          have h1 : σ.val (e₀ a) = ι a := DFunLike.congr_fun σ.property a
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply,
            Equiv.Perm.inv_def]
          rw [h1, ← hτ a, τ.symm_apply_apply]⟩
        invFun := fun ρ ↦ ⟨τ * ρ.val, DFunLike.ext _ _ fun a ↦ by
          have h1 : ρ.val (e₀ a) = e₀ a := DFunLike.congr_fun ρ.property a
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
          rw [h1, hτ a]⟩
        left_inv := fun σ ↦ Subtype.ext (mul_inv_cancel_left τ σ.val)
        right_inv := fun ρ ↦ Subtype.ext (inv_mul_cancel_left τ ρ.val) }
    have hcompl_card : Fintype.card {b : β // b ∉ Set.range e₀} =
        Fintype.card β - Fintype.card α := by
      rw [Fintype.card_subtype_compl, Fintype.card_range]
    let eFilt : {σ : Equiv.Perm β // σ ∈ univ.filter (fun σ ↦ e₀.trans σ.toEmbedding = ι)} ≃
        {σ : Equiv.Perm β // e₀.trans σ.toEmbedding = ι} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    rw [← Fintype.card_coe, Fintype.card_congr eFilt,
      Fintype.card_congr eFib, Fintype.card_congr (stabPermEquivComplPerm e₀),
      Fintype.card_perm, hcompl_card]
  simp_rw [hfib, hcard, ← Finset.smul_sum]

/-- Orbit sum identity on `Fin`: composing any fixed embedding `e₀ : Fin v ↪ Fin n` with all
permutations `σ : Equiv.Perm (Fin n)` hits every `ι : Fin v ↪ Fin n` exactly `(n - v)!` times. -/
theorem sum_perm_comp_embedding {v n : ℕ} {M : Type*} [AddCommMonoid M]
    (e₀ : Fin v ↪ Fin n) (f : (Fin v ↪ Fin n) → M) :
    ∑ σ : Equiv.Perm (Fin n), f (e₀.trans σ.toEmbedding) =
      (n - v).factorial • ∑ ι : Fin v ↪ Fin n, f ι := by
  simpa [Fintype.card_fin] using sum_perm_comp_embedding_of_fintype e₀ f

/-- Orbit sum identity for the canonical inclusion `Fin.castLEEmb h : Fin v ↪ Fin n` (`v ≤ n`). -/
theorem sum_perm_comp_castLE {v n : ℕ} {M : Type*} [AddCommMonoid M]
    (h : v ≤ n) (f : (Fin v ↪ Fin n) → M) :
    ∑ σ : Equiv.Perm (Fin n), f ((Fin.castLEEmb h).trans σ.toEmbedding) =
      (n - v).factorial • ∑ ι : Fin v ↪ Fin n, f ι :=
  sum_perm_comp_embedding (Fin.castLEEmb h) f

end PermOrbits

end Finpartition
