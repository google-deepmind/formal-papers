module

public import PaperLib.Probability.ConditionallyFreeProbability.Boolean.Characterization
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Probability.FreeProbability.Cumulant.Basic

import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Probability.FreeProbability.Cumulant.Multilinear

/-!
# Conditionally Free Cumulants: Recursion, Specializations, and Multilinearity

Following Bożejko, Leinert, and Speicher (1996), the *conditionally free cumulants*
$K_{\varphi, \psi, s}(a)$ and *inner–outer partition cumulants* $K_{\varphi, \psi, \pi}(a)$ of a
word `a : α → A` along a finite subset `s` of a linear order `α` with respect to `φ, ψ : A → R`
are defined by strong recursion on `#s` via the non-crossing moment–cumulant relation
$$
  \varphi\!\left(\prod_{x \in s}^{\to} a_x\right)
  = \sum_{\pi \in \mathrm{NC}(s)}
    \left(\prod_{B \in \mathrm{Outer}(\pi)} K_{\varphi, \psi, B}(a)\right)
    \left(\prod_{B \in \mathrm{Inner}(\pi)} \kappa^\psi_B(a)\right).
$$
This module establishes the recursive definition, the moment–cumulant formula and uniqueness,
first- and second-order formulas, the free (`φ = ψ`) and Boolean (vanishing inner `ψ`-cumulants)
specializations, multilinearity in each entry, unit vanishing, and scalar-shift invariance.

## Main declarations

- `ProbabilityTheory.cFreeCumulant`, `ProbabilityTheory.partitionCFreeCumulant`,
  `ProbabilityTheory.apply_prod_eq_sum_partitionCFreeCumulant`,
  `ProbabilityTheory.apply_prod_ofFn_eq_sum_partitionCFreeCumulant`,
  `ProbabilityTheory.apply_pow_card_eq_sum_partitionCFreeCumulant`,
  `ProbabilityTheory.cFreeCumulant_eq_of_forall_apply_prod_eq_sum`: inner–outer moment–cumulant
  bijection and uniqueness.
- `ProbabilityTheory.cFreeCumulant_empty`, `ProbabilityTheory.cFreeCumulant_singleton`,
  `ProbabilityTheory.cFreeCumulant_pair`, `ProbabilityTheory.cFreeCumulant_const_of_card_eq_two`:
  low-order formulas of orders zero, one, and two.
- `ProbabilityTheory.cFreeCumulant_self`,
  `ProbabilityTheory.cFreeCumulant_eq_booleanCumulant_of_freeCumulant_eq_zero`,
  `ProbabilityTheory.cFreeCumulant_eq_booleanCumulant_of_map_mul`: diagonal free specialization and
  Boolean specializations.
- `ProbabilityTheory.cFreeCumulant_update_add`, `ProbabilityTheory.cFreeCumulant_update_zero`,
  `ProbabilityTheory.cFreeCumulant_eq_zero_of_apply_eq_zero`,
  `ProbabilityTheory.cFreeCumulant_update_smul`, `ProbabilityTheory.cFreeCumulantMultilinear`:
  entrywise additivity, homogeneity, and multilinear bundling.
- `ProbabilityTheory.cFreeCumulant_eq_zero_of_apply_eq_one`,
  `ProbabilityTheory.cFreeCumulant_add_algebraMap`, `ProbabilityTheory.cFreeCumulant_algebraMap`:
  unit vanishing and scalar-shift invariance.
-/

public section

namespace ProbabilityTheory

open Finset Function TauCeti

section Basic

variable {R A α : Type*} [CommRing R] [Monoid A] [LinearOrder α] {s : Finset α}

private lemma card_lt_of_mem_parts_of_ne_top {π : NoncrossingPartition s} (hπ : π ≠ ⊤)
    {B : Finset α} (hB : B ∈ π.val.parts) : #B < #s := by
  refine card_lt_card (ssubset_of_subset_of_ne (π.val.le hB) fun hBs ↦ hπ ?_)
  exact Subtype.ext ((Finpartition.eq_top_of_mem_parts (hBs ▸ hB)).trans
    NoncrossingPartition.coe_top.symm)

/-- The *conditionally free cumulant* $K_{\varphi, \psi, s}(a)$ of `a : α → A` along `s : Finset α`
with respect to `φ, ψ : A → R`, defined recursively via the non-crossing inner–outer relation. -/
def cFreeCumulant (φ ψ : A → R) (a : α → A) (s : Finset α) : R :=
  if s.Nonempty then
    φ (s.sort.map a).prod -
      ∑ π ∈ ((univ : Finset (NoncrossingPartition s)).erase ⊤).attach,
        (∏ B ∈ π.val.val.outerBlocks.attach, cFreeCumulant φ ψ a B.val) *
          (∏ B ∈ π.val.val.innerBlocks, freeCumulant ψ a B)
  else 1
termination_by #s
decreasing_by
  exact card_lt_of_mem_parts_of_ne_top (mem_erase.1 π.property).1
      (π.val.val.outerBlocks_subset_parts B.property)

/-- The *inner–outer partition cumulant* $K_{\varphi, \psi, \pi}(a)$ of `π : Finpartition s`,
multiplying `cFreeCumulant φ ψ` over outer blocks and `freeCumulant ψ` over inner blocks. -/
def partitionCFreeCumulant (φ ψ : A → R) (a : α → A) (π : Finpartition s) : R :=
  (∏ B ∈ π.outerBlocks, cFreeCumulant φ ψ a B) * (∏ B ∈ π.innerBlocks, freeCumulant ψ a B)

/-- Definitional unfolding of `ProbabilityTheory.partitionCFreeCumulant`. -/
theorem partitionCFreeCumulant_def (φ ψ : A → R) (a : α → A) (π : Finpartition s) :
    partitionCFreeCumulant φ ψ a π =
      (∏ B ∈ π.outerBlocks, cFreeCumulant φ ψ a B) * (∏ B ∈ π.innerBlocks, freeCumulant ψ a B) := by
  rw [partitionCFreeCumulant]

/-- Expresses `partitionCFreeCumulant φ ψ a π` as a single product over `π.parts`. -/
theorem partitionCFreeCumulant_eq_prod_parts (φ ψ : A → R) (a : α → A) (π : Finpartition s) :
    partitionCFreeCumulant φ ψ a π =
      ∏ B ∈ π.parts, if π.IsOuterBlock B then cFreeCumulant φ ψ a B else freeCumulant ψ a B := by
  rw [partitionCFreeCumulant_def, ← π.innerBlocks_union_outerBlocks,
    prod_union π.disjoint_innerBlocks_outerBlocks, mul_comm]
  refine congrArg₂ (· * ·) (prod_congr rfl fun B hB ↦ ?_) (prod_congr rfl fun B hB ↦ ?_)
  · exact (ite_eq_right fun h : π.IsOuterBlock B ↦
      h.not_isInnerBlock ((π.mem_innerBlocks_iff B).1 hB)).symm
  · exact (ite_eq_left ((π.mem_outerBlocks_iff B).1 hB)).symm

/-- Recursive unfolding of `cFreeCumulant` in terms of `partitionCFreeCumulant`. -/
theorem cFreeCumulant_def (φ ψ : A → R) (a : α → A) (s : Finset α) :
    cFreeCumulant φ ψ a s =
      if s.Nonempty then
        φ (s.sort.map a).prod -
          ∑ π ∈ (univ : Finset (NoncrossingPartition s)).erase ⊤, partitionCFreeCumulant φ ψ a π.val
      else 1 := by
  conv_lhs => rw [cFreeCumulant]
  split_ifs
  · refine congrArg (φ (s.sort.map a).prod - ·) ?_
    rw [← sum_attach ((univ : Finset (NoncrossingPartition s)).erase ⊤)]
    exact sum_congr rfl fun π _ ↦ by
      rw [partitionCFreeCumulant_def, prod_attach π.val.val.outerBlocks (cFreeCumulant φ ψ a)]
  · rfl

/-- The conditionally free cumulant of the empty set is `1`. -/
@[simp]
theorem cFreeCumulant_empty (φ ψ : A → R) (a : α → A) :
    cFreeCumulant φ ψ a (∅ : Finset α) = 1 := by
  rw [cFreeCumulant_def]; simp

/-- On the indiscrete partition `⊤`, `partitionCFreeCumulant` equals `cFreeCumulant`. -/
@[simp]
theorem partitionCFreeCumulant_top (φ ψ : A → R) (a : α → A) :
    partitionCFreeCumulant φ ψ a (⊤ : Finpartition s) = cFreeCumulant φ ψ a s := by
  have htop := Finpartition.isIntervalPartition_top s
  rw [partitionCFreeCumulant_def, Finpartition.innerBlocks_eq_empty_of_isIntervalPartition htop,
    Finpartition.outerBlocks_eq_parts_of_isIntervalPartition htop, prod_empty, mul_one]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finpartition.parts_eq_empty_iff.2 rfl, prod_empty, cFreeCumulant_empty]
  · rw [Finpartition.parts_top hs.ne_empty, prod_singleton]

/-- The first conditionally free cumulant is the primary expectation `φ (a i)`. -/
@[simp]
theorem cFreeCumulant_singleton (φ ψ : A → R) (a : α → A) (i : α) :
    cFreeCumulant φ ψ a {i} = φ (a i) := by
  rw [cFreeCumulant_def, ite_eq_left (singleton_nonempty i),
    eq_empty_iff_forall_notMem.2 fun π hπ ↦ (mem_erase.1 hπ).1 (Subsingleton.elim π ⊤),
    sum_empty, sub_zero, sort_singleton, List.map_singleton, List.prod_singleton]

/-- On the discrete partition `⊥`, `partitionCFreeCumulant` equals `∏ i ∈ s, φ (a i)`. -/
@[simp]
theorem partitionCFreeCumulant_bot (φ ψ : A → R) (a : α → A) :
    partitionCFreeCumulant φ ψ a (⊥ : Finpartition s) = ∏ i ∈ s, φ (a i) := by
  have hbot := Finpartition.isIntervalPartition_bot s
  rw [partitionCFreeCumulant_def, Finpartition.innerBlocks_eq_empty_of_isIntervalPartition hbot,
    Finpartition.outerBlocks_eq_parts_of_isIntervalPartition hbot, prod_empty, mul_one,
    Finpartition.parts_bot, prod_map]
  exact prod_congr rfl fun i _ ↦ cFreeCumulant_singleton φ ψ a i

/-- `cFreeCumulant φ ψ a s` depends only on the values of `a` on `s`. -/
theorem cFreeCumulant_congr (φ ψ : A → R) {a b : α → A} (h : Set.EqOn a b s) :
    cFreeCumulant φ ψ a s = cFreeCumulant φ ψ b s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [cFreeCumulant_def, cFreeCumulant_def]
  split_ifs with hs
  · refine congrArg₂ (· - ·) (congrArg _ (congrArg List.prod
        (List.map_congr_left fun x hx ↦ h ((mem_sort _).1 hx)))) (sum_congr rfl fun π hπ ↦ ?_)
    rw [partitionCFreeCumulant_def, partitionCFreeCumulant_def]
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun B hB ↦ ih #B
        (hn ▸ card_lt_of_mem_parts_of_ne_top (mem_erase.1 hπ).1 (π.val.outerBlocks_subset_parts hB))
        (h.mono (π.val.le (π.val.outerBlocks_subset_parts hB))) rfl)
      (prod_congr rfl fun B hB ↦
        freeCumulant_congr ψ (h.mono (π.val.le (π.val.innerBlocks_subset_parts hB))))
  · rfl

/-- `partitionCFreeCumulant φ ψ a π` depends only on the values of `a` on `s`. -/
theorem partitionCFreeCumulant_congr (φ ψ : A → R) {a b : α → A} (h : Set.EqOn a b s)
    (π : Finpartition s) :
    partitionCFreeCumulant φ ψ a π = partitionCFreeCumulant φ ψ b π :=
  congrArg₂ (· * ·)
    (prod_congr rfl fun B hB ↦
      cFreeCumulant_congr (s := B) φ ψ (h.mono (π.le (π.outerBlocks_subset_parts hB))))
    (prod_congr rfl fun B hB ↦
      freeCumulant_congr (s := B) ψ (h.mono (π.le (π.innerBlocks_subset_parts hB))))

/-- The *conditionally free moment–cumulant formula* on a nonempty finite set `s`. -/
theorem apply_prod_eq_sum_partitionCFreeCumulant (φ ψ : A → R) (a : α → A) (hs : s.Nonempty) :
    φ (s.sort.map a).prod = ∑ π : NoncrossingPartition s, partitionCFreeCumulant φ ψ a π.val := by
  rw [← sum_erase_add _ _ (mem_univ (⊤ : NoncrossingPartition s)),
    NoncrossingPartition.coe_top, partitionCFreeCumulant_top, cFreeCumulant_def, ite_eq_left hs,
    add_sub_cancel]

/-- The conditionally free moment–cumulant formula for a word `a : Fin n → A` (`n ≠ 0`). -/
theorem apply_prod_ofFn_eq_sum_partitionCFreeCumulant (φ ψ : A → R) {n : ℕ} (hn : n ≠ 0)
    (a : Fin n → A) :
    φ (List.ofFn a).prod =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)), partitionCFreeCumulant φ ψ a π.val := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [← apply_prod_eq_sum_partitionCFreeCumulant φ ψ a univ_nonempty, Fin.sort_univ,
    List.ofFn_eq_map]

/-- The conditionally free moment–cumulant formula for powers of `x : A`. -/
theorem apply_pow_card_eq_sum_partitionCFreeCumulant (φ ψ : A → R) (x : A) (hs : s.Nonempty) :
    φ (x ^ #s) = ∑ π : NoncrossingPartition s, partitionCFreeCumulant φ ψ (fun _ ↦ x) π.val := by
  simpa [List.map_const', List.prod_replicate] using
    apply_prod_eq_sum_partitionCFreeCumulant φ ψ (fun _ ↦ x) hs

/-- *Uniqueness of conditionally free cumulants* from the non-crossing moment–cumulant formula. -/
theorem cFreeCumulant_eq_of_forall_apply_prod_eq_sum (φ ψ : A → R) (a : α → A)
    (f : Finset α → R)
    (hf : ∀ X ⊆ s, X.Nonempty →
      φ (X.sort.map a).prod =
        ∑ π : NoncrossingPartition X,
          (∏ B ∈ π.val.outerBlocks, f B) * (∏ B ∈ π.val.innerBlocks, freeCumulant ψ a B))
    (hs : s.Nonempty) :
    cFreeCumulant φ ψ a s = f s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with | _ n ih =>
  have h1 := apply_prod_eq_sum_partitionCFreeCumulant φ ψ a hs
  have h2 := hf s Subset.rfl hs
  rw [← sum_erase_add _ _ (mem_univ (⊤ : NoncrossingPartition s))] at h1 h2
  have heq : (∑ π ∈ (univ : Finset (NoncrossingPartition s)).erase ⊤,
      partitionCFreeCumulant φ ψ a π.val) =
    ∑ π ∈ (univ : Finset (NoncrossingPartition s)).erase ⊤,
      (∏ B ∈ π.val.outerBlocks, f B) * (∏ B ∈ π.val.innerBlocks, freeCumulant ψ a B) :=
    sum_congr rfl fun π hπ ↦ congrArg (· * _) (prod_congr rfl fun B hB ↦ by
      have hBp := π.val.outerBlocks_subset_parts hB
      exact ih #B (hn ▸ card_lt_of_mem_parts_of_ne_top (mem_erase.1 hπ).1 hBp)
        (fun X hXB ↦ hf X (hXB.trans (π.val.le hBp))) (π.val.nonempty_of_mem_parts hBp) rfl)
  rw [heq, NoncrossingPartition.coe_top, partitionCFreeCumulant_top] at h1
  have htop := Finpartition.isIntervalPartition_top s
  rw [NoncrossingPartition.coe_top, Finpartition.innerBlocks_eq_empty_of_isIntervalPartition htop,
    Finpartition.outerBlocks_eq_parts_of_isIntervalPartition htop,
    Finpartition.parts_top hs.ne_empty, prod_singleton, prod_empty, mul_one] at h2
  exact add_left_cancel (h1.symm.trans h2)

/-- The second conditionally free cumulant of `i < j` is `φ (a i * a j) - φ (a i) * φ (a j)`. -/
theorem cFreeCumulant_pair (φ ψ : A → R) (a : α → A) {i j : α} (hij : i < j) :
    cFreeCumulant φ ψ a {i, j} = φ (a i * a j) - φ (a i) * φ (a j) := by
  have h := apply_prod_eq_sum_partitionCFreeCumulant φ ψ a (insert_nonempty i {j})
  rw [NoncrossingPartition.univ_eq_bot_top_of_card_le_two card_le_two,
    sum_pair (NoncrossingPartition.bot_ne_top_of_one_lt_card (by rw [card_pair hij.ne]; omega)),
    NoncrossingPartition.coe_bot, NoncrossingPartition.coe_top, partitionCFreeCumulant_bot,
    partitionCFreeCumulant_top, prod_pair hij.ne, sort_pair _ hij.le hij.ne] at h
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [h, add_sub_cancel_left]

/-- The second conditionally free cumulant of a constant word `(x, x)` is `φ (x ^ 2) - φ x ^ 2`. -/
theorem cFreeCumulant_const_of_card_eq_two (φ ψ : A → R) (x : A) {B : Finset α} (hB : #B = 2) :
    cFreeCumulant φ ψ (fun _ ↦ x) B = φ (x ^ 2) - φ x ^ 2 := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hB
  rcases hij.lt_or_gt with h | h <;> [rw [cFreeCumulant_pair _ _ _ h, sq, sq];
    rw [pair_comm, cFreeCumulant_pair _ _ _ h, sq, sq]]

/-- *Diagonal free specialization*: when `φ = ψ`, `cFreeCumulant` equals `TauCeti.freeCumulant`. -/
@[simp]
theorem cFreeCumulant_self (ψ : A → R) (a : α → A) (s : Finset α) :
    cFreeCumulant ψ ψ a s = freeCumulant ψ a s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · refine cFreeCumulant_eq_of_forall_apply_prod_eq_sum ψ ψ a (freeCumulant ψ a)
      (fun X _ hX ↦ ?_) hs
    rw [apply_prod_eq_sum_prod_freeCumulant ψ a hX]
    exact sum_congr rfl fun π _ ↦ by
      rw [← prod_union π.val.disjoint_innerBlocks_outerBlocks.symm,
        union_comm, π.val.innerBlocks_union_outerBlocks]

/-- *Boolean specialization*: if every nonempty inner `ψ`-cumulant along `s` vanishes, then
`cFreeCumulant φ ψ a s` coincides with `booleanCumulant φ a s`. -/
theorem cFreeCumulant_eq_booleanCumulant_of_freeCumulant_eq_zero (φ ψ : A → R) (a : α → A)
    (hψ : ∀ B ⊆ s, B.Nonempty → freeCumulant ψ a B = 0) :
    cFreeCumulant φ ψ a s = booleanCumulant φ a s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · refine cFreeCumulant_eq_of_forall_apply_prod_eq_sum φ ψ a (booleanCumulant φ a)
      (fun X hXs hX ↦ ?_) hs
    rw [apply_prod_eq_sum_prod_booleanCumulant φ a hX]; symm
    rw [← sum_filter_add_sum_filter_not (univ : Finset (NoncrossingPartition X))
      (fun π : NoncrossingPartition X ↦ π.val.IsIntervalPartition)]
    have hzero : (∑ π : NoncrossingPartition X with ¬ π.val.IsIntervalPartition,
        (∏ B ∈ π.val.outerBlocks, booleanCumulant φ a B) *
          (∏ B ∈ π.val.innerBlocks, freeCumulant ψ a B)) = 0 :=
      sum_eq_zero fun π hπ ↦ by
        obtain ⟨B, hB⟩ := ne_empty_iff_nonempty.1
          (mt π.property.innerBlocks_eq_empty_iff_isIntervalPartition.1 (mem_filter.1 hπ).2)
        have hBp := π.val.innerBlocks_subset_parts hB
        rw [prod_eq_zero hB (hψ B ((π.val.le hBp).trans hXs) (π.val.nonempty_of_mem_parts hBp)),
          mul_zero]
    rw [hzero, add_zero, sum_congr rfl fun π hπ ↦ by
      have hint := (mem_filter.1 hπ).2
      rw [Finpartition.innerBlocks_eq_empty_of_isIntervalPartition hint,
        Finpartition.outerBlocks_eq_parts_of_isIntervalPartition hint, prod_empty, mul_one]]
    exact sum_nbij (fun π : NoncrossingPartition X ↦ π.val)
      (fun π hπ ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hπ).2⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun P hP ↦ ⟨⟨P, (mem_filter.1 hP).2.isNoncrossing⟩,
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hP).2⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- *Boolean specialization for multiplicative `ψ`* vanishing on the entries of `a` along `s`. -/
theorem cFreeCumulant_eq_booleanCumulant_of_map_mul (φ ψ : A → R) (hψ1 : ψ 1 = 1)
    (hψmul : ∀ x y, ψ (x * y) = ψ x * ψ y) (a : α → A) (h0 : ∀ x ∈ s, ψ (a x) = 0) :
    cFreeCumulant φ ψ a s = booleanCumulant φ a s :=
  cFreeCumulant_eq_booleanCumulant_of_freeCumulant_eq_zero φ ψ a
    fun _ hBs hB ↦ freeCumulant_eq_zero_of_map_mul_of_apply_eq_zero hψ1 hψmul h0 hBs hB

private lemma partitionCFreeCumulant_update_eq_mul (φ ψ : A → R) (a : α → A)
    (π : Finpartition s) {i : α} (hi : i ∈ s) (z : A) :
    partitionCFreeCumulant φ ψ (update a i z) π =
      (if π.IsOuterBlock (π.part i) then cFreeCumulant φ ψ (update a i z) (π.part i)
        else freeCumulant ψ (update a i z) (π.part i)) *
      ∏ B ∈ π.parts.erase (π.part i),
        if π.IsOuterBlock B then cFreeCumulant φ ψ a B else freeCumulant ψ a B := by
  rw [partitionCFreeCumulant_eq_prod_parts, ← mul_prod_erase _ _ (π.part_mem.2 hi)]
  refine congrArg _ (prod_congr rfl fun B hB ↦ ?_)
  have heqOn : Set.EqOn (update a i z) a B := fun u hu ↦ update_of_ne
    (fun hui : u = i ↦ (mem_erase.1 hB).1 (π.part_eq_of_mem (mem_erase.1 hB).2
      (hui ▸ mem_coe.1 hu)).symm) z a
  split_ifs <;> [exact cFreeCumulant_congr φ ψ heqOn; exact freeCumulant_congr ψ heqOn]

end Basic

section Multilinearity

variable {R A α : Type*} [CommRing R] [LinearOrder α] {s : Finset α}

section Additive

variable [Semiring A] {F G : Type*} [FunLike F A R] [AddHomClass F A R]
  [FunLike G A R] [AddHomClass G A R] (φ : F) (ψ : G) (a : α → A)

/-- `cFreeCumulant φ ψ a s` is additive in each entry `a i` with `i ∈ s`. -/
@[simp]
theorem cFreeCumulant_update_add {i : α} (hi : i ∈ s) (x y : A) :
    cFreeCumulant φ ψ (update a i (x + y)) s =
      cFreeCumulant φ ψ (update a i x) s + cFreeCumulant φ ψ (update a i y) s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with | _ n ih =>
  have hs : s.Nonempty := ⟨i, hi⟩
  have hmom : φ (s.sort.map (update a i (x + y))).prod =
      φ (s.sort.map (update a i x)).prod + φ (s.sort.map (update a i y)).prod := by
    simpa only [partitionMoment_top _ _ hs] using
      partitionMoment_update_add φ a (⊤ : Finpartition s) hi x y
  have hpart : ∀ π ∈ (univ : Finset (NoncrossingPartition s)).erase ⊤,
      partitionCFreeCumulant φ ψ (update a i (x + y)) π.val =
        partitionCFreeCumulant φ ψ (update a i x) π.val +
          partitionCFreeCumulant φ ψ (update a i y) π.val := fun π hπ ↦ by
    simp only [partitionCFreeCumulant_update_eq_mul _ _ a π.val hi, ← add_mul]
    congr 1; split_ifs
    · exact ih #(π.val.part i)
        (hn ▸ card_lt_of_mem_parts_of_ne_top (mem_erase.1 hπ).1 (π.val.part_mem.2 hi))
        (π.val.mem_part hi) rfl
    · exact freeCumulant_update_add ψ a (π.val.mem_part hi) x y
  simp only [cFreeCumulant_def, ite_eq_left hs, hmom]
  rw [sum_congr rfl hpart, sum_add_distrib]; ring

/-- `partitionCFreeCumulant φ ψ a π` is additive in each entry `a i` with `i ∈ s`. -/
@[simp]
theorem partitionCFreeCumulant_update_add (π : Finpartition s) {i : α} (hi : i ∈ s) (x y : A) :
    partitionCFreeCumulant φ ψ (update a i (x + y)) π =
      partitionCFreeCumulant φ ψ (update a i x) π +
        partitionCFreeCumulant φ ψ (update a i y) π := by
  simp only [partitionCFreeCumulant_update_eq_mul _ _ a π hi, ← add_mul]
  congr 1; split_ifs <;> [exact cFreeCumulant_update_add φ ψ a (π.mem_part hi) x y;
    exact freeCumulant_update_add ψ a (π.mem_part hi) x y]

/-- Updating an entry in `s` to `0` makes `cFreeCumulant φ ψ` vanish. -/
@[simp]
theorem cFreeCumulant_update_zero {i : α} (hi : i ∈ s) :
    cFreeCumulant φ ψ (update a i 0) s = 0 := by
  have h := cFreeCumulant_update_add φ ψ a hi 0 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

/-- For additive `φ, ψ`, `cFreeCumulant φ ψ a s` vanishes whenever an entry in `s` is zero. -/
theorem cFreeCumulant_eq_zero_of_apply_eq_zero {i : α} (hai : a i = 0) (hi : i ∈ s) :
    cFreeCumulant φ ψ a s = 0 := by
  rw [← cFreeCumulant_update_zero φ ψ a hi]
  exact cFreeCumulant_congr _ _ fun x _ ↦ by
    rcases eq_or_ne x i with rfl | hx <;> [simp [hai]; simp [hx]]

end Additive

section Homogeneous

variable [Semiring A] [Algebra R A] (φ ψ : A →ₗ[R] R) (a : α → A)

/-- `cFreeCumulant φ ψ a s` is homogeneous in each entry `a i` with `i ∈ s`. -/
@[simp]
theorem cFreeCumulant_update_smul {i : α} (hi : i ∈ s) (c : R) (x : A) :
    cFreeCumulant φ ψ (update a i (c • x)) s = c * cFreeCumulant φ ψ (update a i x) s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with | _ n ih =>
  have hs : s.Nonempty := ⟨i, hi⟩
  have hmom : φ (s.sort.map (update a i (c • x))).prod =
      c * φ (s.sort.map (update a i x)).prod := by
    simpa only [partitionMoment_top _ _ hs] using
      partitionMoment_update_smul φ a (⊤ : Finpartition s) hi c x
  have hpart : ∀ π ∈ (univ : Finset (NoncrossingPartition s)).erase ⊤,
      partitionCFreeCumulant φ ψ (update a i (c • x)) π.val =
        c * partitionCFreeCumulant φ ψ (update a i x) π.val := fun π hπ ↦ by
    simp only [partitionCFreeCumulant_update_eq_mul _ _ a π.val hi, ← mul_assoc]
    congr 1; split_ifs
    · exact ih #(π.val.part i)
        (hn ▸ card_lt_of_mem_parts_of_ne_top (mem_erase.1 hπ).1 (π.val.part_mem.2 hi))
        (π.val.mem_part hi) rfl
    · exact freeCumulant_update_smul ψ a (π.val.mem_part hi) c x
  simp only [cFreeCumulant_def, ite_eq_left hs, hmom]
  rw [sum_congr rfl hpart, ← mul_sum, mul_sub]

/-- `partitionCFreeCumulant φ ψ a π` is homogeneous in each entry `a i` with `i ∈ s`. -/
@[simp]
theorem partitionCFreeCumulant_update_smul (π : Finpartition s) {i : α} (hi : i ∈ s) (c : R)
    (x : A) :
    partitionCFreeCumulant φ ψ (update a i (c • x)) π =
      c * partitionCFreeCumulant φ ψ (update a i x) π := by
  simp only [partitionCFreeCumulant_update_eq_mul _ _ a π hi, ← mul_assoc]
  congr 1; split_ifs <;> [exact cFreeCumulant_update_smul φ ψ a (π.mem_part hi) c x;
    exact freeCumulant_update_smul ψ a (π.mem_part hi) c x]

/-- `a ↦ cFreeCumulant φ ψ a univ` bundled as an `R`-multilinear map on a finite linear order. -/
def cFreeCumulantMultilinear [Fintype α] : MultilinearMap (RingHom.id R) (fun _ : α ↦ A) R :=
  MultilinearMap.mk' (fun a ↦ cFreeCumulant φ ψ a univ)
    (fun a _ x y ↦ cFreeCumulant_update_add φ ψ a (mem_univ _) x y)
    (fun a _ c x ↦ cFreeCumulant_update_smul φ ψ a (mem_univ _) c x)

/-- Evaluating `cFreeCumulantMultilinear` at `a` yields `cFreeCumulant φ ψ a univ`. -/
@[simp]
theorem cFreeCumulantMultilinear_apply [Fintype α] (a : α → A) :
    cFreeCumulantMultilinear φ ψ a = cFreeCumulant φ ψ a univ := by
  rw [cFreeCumulantMultilinear]; rfl

end Homogeneous

end Multilinearity

section UnitVanishing

variable {R A α : Type*} [CommRing R] [LinearOrder α] {s : Finset α}

private lemma isInnerBlock_singletonPartEquiv_iff {i : α} (hi : i ∈ s)
    (π : {π : NoncrossingPartition s // {i} ∈ π.val.parts}) {B : Finset α}
    (hB : B ∈ (NoncrossingPartition.singletonPartEquiv hi π).val.parts) :
    (NoncrossingPartition.singletonPartEquiv hi π).val.IsInnerBlock B ↔
        π.val.val.IsInnerBlock B := by
  set τ := NoncrossingPartition.singletonPartEquiv hi π
  have hτparts := NoncrossingPartition.parts_singletonPartEquiv_apply hi π
  rw [τ.property.isInnerBlock_iff_forall, π.val.property.isInnerBlock_iff_forall]
  refine ⟨fun ⟨_, A, hA, hAB, u, hu, v, hv, hfor⟩ ↦
      ⟨(mem_erase.1 (hτparts ▸ hB)).2, A, (mem_erase.1 (hτparts ▸ hA)).2, hAB, u, hu, v, hv, hfor⟩,
    fun ⟨_, A, hA, hAB, u, hu, v, hv, hfor⟩ ↦ ⟨hB, A, ?_, hAB, u, hu, v, hv, hfor⟩⟩
  rw [hτparts, mem_erase]
  refine ⟨fun hAi ↦ ?_, hA⟩
  obtain ⟨j, hj⟩ := τ.val.nonempty_of_mem_parts hB
  obtain ⟨huj, hjv⟩ := hfor j hj
  exact lt_irrefl i ((mem_singleton.1 (hAi ▸ hu) ▸ huj).trans (mem_singleton.1 (hAi ▸ hv) ▸ hjv))

private lemma partitionCFreeCumulant_singletonPartEquiv [Monoid A] (φ ψ : A → R)
    (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) (a : α → A) {i : α} (hai : a i = 1) (hi : i ∈ s)
    (π : {π : NoncrossingPartition s // {i} ∈ π.val.parts}) :
    partitionCFreeCumulant φ ψ a π.val.val =
      partitionCFreeCumulant φ ψ a (NoncrossingPartition.singletonPartEquiv hi π).val := by
  have hτparts := NoncrossingPartition.parts_singletonPartEquiv_apply hi π
  rw [partitionCFreeCumulant_eq_prod_parts, partitionCFreeCumulant_eq_prod_parts,
    ← mul_prod_erase _ _ π.property, ← hτparts,
    show (if π.val.val.IsOuterBlock {i} then cFreeCumulant φ ψ a {i} else freeCumulant ψ a {i}) =
        1 by
      split_ifs <;> simp [hai, hφ1, hψ1], one_mul]
  refine prod_congr rfl fun B hB ↦ if_congr ?_ rfl rfl
  simp only [Finpartition.isOuterBlock_iff, hB, (mem_erase.1 (hτparts ▸ hB)).2, true_and]
  exact not_congr (isInnerBlock_singletonPartEquiv_iff hi π hB).symm

/-- *Unit vanishing*: for normalized `φ, ψ`, a conditionally free cumulant of order at least two
vanishes whenever one of its entries in `s` equals `1`. -/
theorem cFreeCumulant_eq_zero_of_apply_eq_one [Monoid A] (φ ψ : A → R) (a : α → A)
    (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) {i : α} (hai : a i = 1) (hi : i ∈ s) (hs : 1 < #s) :
    cFreeCumulant φ ψ a s = 0 := by
  induction hn : #s using Nat.strong_induction_on generalizing s with | _ n ih =>
  have hs' : (s.erase i).Nonempty := card_pos.1 (by rw [card_erase_of_mem hi]; omega)
  have hmom : φ ((s.erase i).sort.map a).prod = φ (s.sort.map a).prod := by
    rw [sort_erase, List.prod_map_erase_of_eq_one _ _ hai]
  have hsing :
      (∑ π : NoncrossingPartition s with {i} ∈ π.val.parts, partitionCFreeCumulant φ ψ a π.val) =
        ∑ τ : NoncrossingPartition (s.erase i), partitionCFreeCumulant φ ψ a τ.val := by
    rw [sum_subtype _ fun π ↦ by rw [mem_filter, and_iff_right (mem_univ π)]]
    exact Fintype.sum_equiv (NoncrossingPartition.singletonPartEquiv hi) _ _ fun π ↦
      partitionCFreeCumulant_singletonPartEquiv φ ψ hφ1 hψ1 a hai hi π
  have hnot :
      (∑ π : NoncrossingPartition s with {i} ∉ π.val.parts, partitionCFreeCumulant φ ψ a π.val) =
        cFreeCumulant φ ψ a s := by
    refine (sum_eq_single_of_mem ⊤ (mem_filter.2 ⟨mem_univ _, fun h ↦ ?_⟩)
      fun π hπ hπtop ↦ ?_).trans (by rw [NoncrossingPartition.coe_top, partitionCFreeCumulant_top])
    · rw [NoncrossingPartition.coe_top,
        Finpartition.parts_top (card_pos.1 (by omega)).ne_empty, mem_singleton] at h
      exact lt_irrefl 1 (h ▸ hs)
    · have hpart := π.val.part_mem.2 hi
      have hipart := π.val.mem_part hi
      have hcard : 1 < #(π.val.part i) := one_lt_card_iff_nontrivial.2
        ((nontrivial_iff_ne_singleton hipart).2 fun he ↦ (mem_filter.1 hπ).2 (he ▸ hpart))
      rw [partitionCFreeCumulant_eq_prod_parts]
      refine prod_eq_zero hpart ?_
      split_ifs
      · exact ih #(π.val.part i) (hn ▸ card_lt_of_mem_parts_of_ne_top hπtop hpart) hipart hcard rfl
      · exact freeCumulant_eq_zero_of_apply_eq_one ψ a hψ1 hai hipart hcard
  rw [apply_prod_eq_sum_partitionCFreeCumulant φ ψ a hs',
    apply_prod_eq_sum_partitionCFreeCumulant φ ψ a (hs'.mono (erase_subset i s)),
    ← sum_filter_add_sum_filter_not (univ : Finset (NoncrossingPartition s))
      (fun π : NoncrossingPartition s ↦ {i} ∈ π.val.parts), hsing, hnot] at hmom
  exact add_eq_left.1 hmom.symm

/-- *Scalar-shift invariance*: for normalized `φ, ψ : A →ₗ[R] R` and `1 < #s`, shifting entries by
scalars `algebraMap R A (c x)` leaves `cFreeCumulant φ ψ a s` unchanged. -/
theorem cFreeCumulant_add_algebraMap [Semiring A] [Algebra R A] (φ ψ : A →ₗ[R] R) (a : α → A)
    (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) (c : α → R) (hs : 1 < #s) :
    cFreeCumulant φ ψ (fun x ↦ a x + algebraMap R A (c x)) s = cFreeCumulant φ ψ a s := by
  suffices h : ∀ t ⊆ s, cFreeCumulant φ ψ
      (fun x ↦ if x ∈ t then a x + algebraMap R A (c x) else a x) s = cFreeCumulant φ ψ a s by
    exact (cFreeCumulant_congr φ ψ fun x hx ↦ by simp [mem_coe.1 hx]).trans (h s Subset.rfl)
  intro t; induction t using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    intro hts
    have hi := hts (mem_insert_self i t)
    have hupd : (fun x ↦ if x ∈ insert i t then a x + algebraMap R A (c x) else a x) =
        update (fun x ↦ if x ∈ t then a x + algebraMap R A (c x) else a x) i (a i + c i • 1) := by
      ext x; rcases eq_or_ne x i with rfl | hx
      · simp [Algebra.algebraMap_eq_smul_one]
      · rw [update_of_ne hx, if_congr (by rw [mem_insert, or_iff_right hx]) rfl rfl]
    rw [hupd, cFreeCumulant_update_add φ ψ _ hi, cFreeCumulant_update_smul φ ψ _ hi,
      cFreeCumulant_eq_zero_of_apply_eq_one φ ψ _ hφ1 hψ1 (update_self _ _ _) hi hs,
      mul_zero, add_zero, update_eq_self_iff.2 (by simp [hit])]
    exact ih ((subset_insert i t).trans hts)

/-- Scalar words have vanishing conditionally free cumulants of order at least two. -/
@[simp]
theorem cFreeCumulant_algebraMap [Semiring A] [Algebra R A] (φ ψ : A →ₗ[R] R)
    (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) (c : α → R) (hs : 1 < #s) :
    cFreeCumulant φ ψ (fun i ↦ algebraMap R A (c i)) s = 0 := by
  obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #s)
  simpa using (cFreeCumulant_add_algebraMap φ ψ (fun _ : α ↦ (0 : A)) hφ1 hψ1 c hs).trans
    (cFreeCumulant_eq_zero_of_apply_eq_zero φ ψ (fun _ : α ↦ (0 : A)) rfl hi)

end UnitVanishing

end ProbabilityTheory
